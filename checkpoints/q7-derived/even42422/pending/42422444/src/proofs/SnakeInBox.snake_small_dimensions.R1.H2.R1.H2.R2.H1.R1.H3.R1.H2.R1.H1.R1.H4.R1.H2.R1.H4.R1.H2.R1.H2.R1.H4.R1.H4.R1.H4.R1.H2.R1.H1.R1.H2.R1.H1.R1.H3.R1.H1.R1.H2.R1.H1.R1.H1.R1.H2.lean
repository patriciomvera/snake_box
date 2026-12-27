import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955024183312) (lf 945840589646381082) (lf 57349)) (node (lf 810740302977712260) (lf 7527046288075924013086) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 120410416455883) (lf 141296639721484) (lf 120410416455883) (lf 120410416455883)) (node (lf 134706416484532) (lf 78074720927756) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 13624254603) (lf 900814494413422636) (lf 945866977925742630) (lf 13624254603)) (node (lf 7583703087) (lf 9371873825534146887724) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 17249026170) (lf 14027399313) (lf 14027399313)) (node (lf 69827243729007) (lf 9076897039547911536652) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7674638256168252833928) (lf 1144027565989544014) (lf 9076897078030818508882) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 8855392017465150701620) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 8657944626) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 9076707889463073259534) (lf 3490077) (lf 3490077))) (node (node (lf 120407194820755) (lf 9372080980121890029592) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325167) (lf 9371927887421373104206) (lf 17114325167) (lf 17114325167)) (node (lf 16107765928) (lf 7231763262812585050120) (lf 16107765928) (lf 16107765928)) (node (lf 3227987) (lf 137452107808836) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630618117) (lf 837759151089598488) (lf 9224317877447106904090) (lf 4630618117)) (node (lf 12416524453) (lf 9297996769550045495326) (lf 12416524453) (lf 12416524453)) (node (lf 59929625469003) (lf 1157507577135939598) (lf 59929625469003) (lf 59929625469003)) (node (lf 139654554599638) (lf 9395650572) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 112711552835723) (lf 981880387217866798) (lf 137447141654566) (lf 112711552835723)) (node (lf 32439284441139) (lf 9371765740242601426990) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970819895442) (lf 88521021210650) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2105599) (lf 675618012786769934) (lf 2105599) (lf 2105599))) (node (node (lf 10256777044238889312262) (lf 8043483056850111528976) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 138001528610971) (lf 9298140897932261146678) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407855771) (lf 1126007669787672644) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162411) (lf 115458787917846) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280076) (lf 8043537106642709839900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 1080983765390327898) (lf 1515697) (lf 1515697)) (node (lf 139104127639757) (lf 9127706632) (lf 139104127639757) (lf 139104127639757)) (node (lf 3514795) (lf 16509747310) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271621) (lf 837759151358033948) (lf 909817289648783396) (lf 13745036271621)) (node (lf 4094009357) (lf 981871588239163422) (lf 4094009357) (lf 4094009357)) (node (lf 1062963875027697860) (lf 1098956383061966862) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140204713140467) (lf 9224065668171392303116) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 25840603750407) (lf 918834390481076278) (lf 1062964968028782642) (lf 25840603750407)) (node (lf 134153036538020) (lf 8855364992568851546158) (lf 134153036538020) (lf 134153036538020)) (node (lf 48934106587159) (lf 1157554857613033508) (lf 48934106587159) (lf 48934106587159)) (node (lf 3482023) (lf 7231862345302922264590) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 7896044212248988041232) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 9298113878533520130106) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1126015366369067090) (lf 8389369885) (lf 8389369885)) (node (lf 3522871) (lf 11006263332) (lf 3522871) (lf 3522871))) (node (node (lf 86441664369572614550798350) (lf 8855247889082935050268) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857246212) (lf 10805641224) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 69826572574767) (lf 9076536749378697986056) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277173) (lf 882787994900414486) (lf 3277173) (lf 3277173)))) (node (node (node (lf 900803498022609028) (lf 1080953531370700830) (lf 1107975676206366756) (lf 900803498022609028)) (node (lf 3154436111) (lf 7822230229749414133804) (lf 3154436111) (lf 3154436111)) (node (lf 5436465225) (lf 13557309514) (lf 5436465225) (lf 5436465225)) (node (lf 9372076526007534436538) (lf 945832893065084940) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1187857) (lf 102265521111098) (lf 1107993268392411204) (lf 1187857)) (node (lf 135252279746710) (lf 1135002771931463726) (lf 135252279746710) (lf 135252279746710)) (node (lf 1777753) (lf 141303082745894) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 909805195020877838) (lf 3277079) (lf 3277079))) (node (node (lf 50029859659787) (lf 7822131139562495524888) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341791) (lf 7896161338824648720460) (lf 4228341791) (lf 4228341791)) (node (lf 2105561) (lf 1157562559697469558) (lf 2105561) (lf 2105561)) (node (lf 3342661) (lf 16509747238) (lf 3342661) (lf 3342661))) (node (node (lf 1319069) (lf 8855355975473992138780) (lf 1319069) (lf 1319069)) (node (lf 1646789) (lf 141296371875848) (lf 1646789) (lf 1646789)) (node (lf 16443662547) (lf 1125974681821003784) (lf 16443662547) (lf 16443662547)) (node (lf 3416479) (lf 945838392502534166) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 900809545336029200) (lf 1125984577425555482) (lf 1138821)) (node (lf 3691323431) (lf 8043564129339985739806) (lf 3691323431) (lf 3691323431)) (node (lf 120410282221707) (lf 1157532865769537548) (lf 120410282221707) (lf 120410282221707)) (node (lf 8523817079) (lf 639588116256112652) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 1080958479508570156) (lf 1107996566926999590) (lf 1155085)) (node (lf 7583703081) (lf 9372026947921477763116) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 141297310908438) (lf 185823505580115) (lf 185823505580115)) (node (lf 115457138711704186097745982) (lf 9529868302) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 115459056910483) (lf 1144030864524427348) (lf 1108019656671527022) (lf 115459056910483)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 67626206978075) (lf 141303753916466) (lf 67626206978075) (lf 67626206978075)) (node (lf 3473695) (lf 9076743918260092289038) (lf 3473695) (lf 3473695))) (node (node (lf 120409073868947) (lf 6641539521041959993372) (lf 120409073868947) (lf 120409073868947)) (node (lf 499761) (lf 1144027563506466894) (lf 499761) (lf 499761)) (node (lf 15906726091) (lf 639585921259388936) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 134153975529546) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 954852741401444376) (lf 1125984577426145306) (lf 13221568645)) (node (lf 828759099802157192) (lf 7822338308443889827870) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 59928551661581) (lf 738678859104550926) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144050111280234678) (lf 129751768203276) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 112711552835717) (lf 819754099167117364) (lf 909834881834975282) (lf 112711552835717)) (node (lf 1482805) (lf 8043618181331607306286) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 1157536165243994138) (lf 51132995625029) (lf 51132995625029)) (node (lf 3187075) (lf 675618016813301774) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879251) (lf 8043492064049366286352) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004373065261210) (lf 1144014369366933558) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 137453652033690) (lf 141300801060938) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326251) (lf 135249997512726) (lf 3326251) (lf 3326251))) (node (node (lf 103364831715482) (lf 8855211860285916020764) (lf 103364831715482) (lf 103364831715482)) (node (lf 2105521) (lf 1135039055815180400) (lf 2105521) (lf 2105521)) (node (lf 139104396091565) (lf 675614713446580232) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178861) (lf 137455463252086) (lf 3178861) (lf 3178861)))) (node (node (node (lf 40134926082057) (lf 981874339434151964) (lf 7453367401470543560740) (lf 40134926082057)) (node (lf 130304007577741) (lf 9372026940224896368670) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 17248206870) (lf 1695823) (lf 1695823)) (node (lf 139105067229403) (lf 7748371178268217606156) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 81605370723245044522893318) (lf 981884785264377910) (lf 129749754937394) (lf 81605370723245044522893318)) (node (lf 31339772796951) (lf 8043735274921919152174) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 1157560355171254308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 9076536752677232869390) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252200188107210760) (lf 9371864802941729341456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 9298140900131284402234) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 1157560360003092588) (lf 6376087583) (lf 6376087583)) (node (lf 3375425) (lf 129753378816036) (lf 3375425) (lf 3375425))) (node (node (lf 105014032031887) (lf 9371765730346996776988) (lf 105014032031887) (lf 105014032031887)) (node (lf 116561924391109) (lf 725164211529007112) (lf 116561924391109) (lf 116561924391109)) (node (lf 7449731119) (lf 909801896485896200) (lf 7449731119) (lf 7449731119)) (node (lf 3449251) (lf 82470754369558) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006739467) (lf 783718705078321192) (lf 111055640870950) (lf 1006739467)) (node (lf 61026049777679) (lf 9371765739143089799212) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 15839010924) (lf 5436448785) (lf 5436448785)) (node (lf 68727329366109) (lf 1125976880844259340) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44531361882121) (lf 954873083104755784) (lf 945866979804856394) (lf 44531361882121)) (node (lf 3825655861) (lf 7822239241346715402292) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 141303619682342) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 1098956382189010958) (lf 3408153) (lf 3408153))) (node (node (lf 10404369013426501156891) (lf 6862999526919656341528) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341879) (lf 963882478497087564) (lf 8523341879) (lf 8523341879)) (node (lf 140751985574048) (lf 630578717172793352) (lf 140751985574048) (lf 140751985574048)) (node (lf 3195211) (lf 14093533234) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 8043735265026314502172) (lf 1351717) (lf 1351717)) (node (lf 1777865) (lf 1125988426656464904) (lf 1777865) (lf 1777865)) (node (lf 1126035163149394130) (lf 9076680864566774104072) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3359103) (lf 9076861016248450646038) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335435) (lf 89619862323216) (lf 84669777723418) (lf 1335435)) (node (lf 3154436103) (lf 9371765731446508404766) (lf 3154436103) (lf 3154436103)) (node (lf 1053962173263995018) (lf 1157554856002420748) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 66528440148023) (lf 8707502790911056789516) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 42334217707533) (lf 810743601377476654) (lf 1108000964973576230) (lf 42334217707533)) (node (lf 11879702673) (lf 7822230230848925761582) (lf 11879702673) (lf 11879702673)) (node (lf 120410819158163) (lf 1157540563022135318) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153061709118619838) (lf 129751902421006) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 47830836387863) (lf 1144046257687216240) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576115739) (lf 7527172402059630149686) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626341195803) (lf 945863684692525124) (lf 67626341195803) (lf 67626341195803)) (node (lf 3227941) (lf 1107963581578461198) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539944263818) (lf 7822131141761518780444) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564857) (lf 9372026969911710318676) (lf 1564857) (lf 1564857)) (node (lf 68727060930605) (lf 84671522357256) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391835) (lf 14093762642) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006706695) (lf 1134996726496591896) (lf 909817289648685092) (lf 1006706695)) (node (lf 163830319906826) (lf 9298077834343338311710) (lf 163830319906826) (lf 163830319906826)) (node (lf 114912724082885) (lf 88520215904270) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056315) (lf 137448349712396) (lf 2056315) (lf 2056315))) (node (node (lf 7527046280383705464964) (lf 927840490224205876) (lf 1107993268392067122) (lf 7527046280383705464964)) (node (lf 64324987412517) (lf 9371783754641110941742) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 1157560354500165658) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 693632411296284686) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 7600833256674315042832) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124085) (lf 8855355991966666555450) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 1126010968322555978) (lf 6241869901) (lf 6241869901)) (node (lf 3162419) (lf 107762474844186) (lf 3162419) (lf 3162419))) (node (node (lf 17044242358287) (lf 7600842270470639566876) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412161093) (lf 88520082333708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135039063399415980) (lf 693629111956094984) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3285391) (lf 693636813369327638) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110510650499205) (lf 783715955963707422) (lf 7748542328248197529636) (lf 110510650499205)) (node (lf 1062952877965025444) (lf 9372026945722454507560) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12322920488879407095822) (lf 17248321572) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 140204578660539) (lf 882782497342275596) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 96217938911371) (lf 1144014371850010678) (lf 1108019656671526962) (lf 96217938911371)) (node (lf 65424633258023) (lf 9371909855430677545006) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577667287) (lf 17247387686) (lf 16577667287) (lf 16577667287)) (node (lf 3244303) (lf 909805195020779534) (lf 3244303) (lf 3244303))) (node (node (lf 972878685320454280) (lf 1080943083460100112) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091061) (lf 1135009369001230394) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 135250735710318) (lf 6375989279) (lf 6375989279)) (node (lf 3506497) (lf 137449960325156) (lf 3506497) (lf 3506497))) (node (node (lf 855771900802187406) (lf 8043618171436002656284) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14430101705) (lf 882794046778015752) (lf 14430101705) (lf 14430101705)) (node (lf 111225898279995991998988336) (lf 1098953083654029320) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3187075) (lf 82470754467862) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1812062219) (lf 900812295390167080) (lf 134148203626534) (lf 1812062219)) (node (lf 11812593806) (lf 7600977387255553949740) (lf 11812593806) (lf 11812593806)) (node (lf 14027448525) (lf 2105454) (lf 14027448525) (lf 14027448525)) (node (lf 114852675792886373586534460) (lf 9076680866765797359628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 79724190736521) (lf 927853684363739212) (lf 1107996566927294538) (lf 79724190736521)) (node (lf 3825639465) (lf 7896044232040197341236) (lf 3825639465) (lf 3825639465)) (node (lf 8120901657) (lf 107762944606258) (lf 8120901657) (lf 8120901657)) (node (lf 3244315) (lf 8707745986390446866446) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 7896044216647034552344) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 9371927886321861476428) (lf 12819325111) (lf 12819325111)) (node (lf 16242262178) (lf 8707493781512778776584) (lf 16242262178) (lf 16242262178)) (node (lf 3342667) (lf 16509747250) (lf 3342667) (lf 3342667))) (node (node (lf 1315079681179164676) (lf 981870488727535644) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14564270277) (lf 17248124940) (lf 14564270277) (lf 14564270277)) (node (lf 66528305913909) (lf 8707809033486695284744) (lf 66528305913909) (lf 66528305913909)) (node (lf 3473791) (lf 738675004639838234) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 872488965) (lf 774708756306296856) (lf 9076680874462378754074) (lf 872488965)) (node (lf 26940786663461) (lf 7896044219945569435678) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162635) (lf 1125988426924900364) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986667575) (lf 82472767504396) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017446539126980612) (lf 918829992434565166) (lf 1108015258624950310) (lf 81000834017446539126980612)) (node (lf 16174686381) (lf 7896026214343152943150) (lf 16174686381) (lf 16174686381)) (node (lf 133605361344659) (lf 1157560354231730198) (lf 133605361344659) (lf 133605361344659)) (node (lf 1056895) (lf 137448483930126) (lf 1056895) (lf 1056895))) (node (node (lf 47832447049751) (lf 5829873768000938803216) (lf 47832447049751) (lf 47832447049751)) (node (lf 67623924949019) (lf 8855355989767643299894) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072629275) (lf 1098986072023400516) (lf 67626072629275) (lf 67626072629275)) (node (lf 3211559) (lf 10066640918) (lf 3211559) (lf 3211559))) (node (node (lf 33537051025421) (lf 711654511084814364) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548473) (lf 1080981566367072342) (lf 1548473) (lf 1548473)) (node (lf 1639371844329504812) (lf 107761266884616) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3408225) (lf 15838593132) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617368583) (lf 774708756574732316) (lf 1098968476816818212) (lf 2617368583)) (node (lf 3288703013) (lf 9371873817837565493278) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 945844441963970574) (lf 112713566560397) (lf 112713566560397)) (node (lf 69827243499579) (lf 693631311784656908) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1171471) (lf 1135006073083625524) (lf 111058056986674) (lf 1171471)) (node (lf 103366442524836) (lf 9298077843139431333934) (lf 103366442524836) (lf 103366442524836)) (node (lf 134154915848402) (lf 90170758316068) (lf 134154915848402) (lf 134154915848402)) (node (lf 3326211) (lf 693632415322816526) (lf 3326211) (lf 3326211))) (node (node (lf 819742003801809042) (lf 8855220860888101011472) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094074925) (lf 8855364999165921312826) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 141301337931858) (lf 8389369941) (lf 8389369941)) (node (lf 3326259) (lf 10335666202) (lf 3326259) (lf 3326259))) (node (node (lf 52231030431771) (lf 6862999529118679597084) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 725156514947497992) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523751535) (lf 738665109035188232) (lf 8523751535) (lf 8523751535)) (node (lf 3457393) (lf 7453223278585886048278) (lf 3457393) (lf 3457393)))) (node (node (node (lf 110511187435657) (lf 927831144039825438) (lf 945846089083928612) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 9297942734051098345516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197967) (lf 2105394) (lf 13893197967) (lf 13893197967)) (node (lf 9372081034555501134010) (lf 1098955282677284876) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 927828394321764490) (lf 954865386523361338) (lf 9002956971651933814852) (lf 927828394321764490)) (node (lf 135802505322647) (lf 9371927869829187059758) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134423) (lf 141300800765990) (lf 14430134423) (lf 14430134423)) (node (lf 3457297) (lf 1098956382188912654) (lf 3457297) (lf 3457297))) (node (node (lf 50029859676187) (lf 5829873772398985314328) (lf 50029859676187) (lf 50029859676187)) (node (lf 9298010295745849426076) (lf 8855365009061525962828) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 761937) (lf 1157560360539963508) (lf 761937) (lf 761937)) (node (lf 3195205) (lf 14093533222) (lf 3195205) (lf 3195205))) (node (node (lf 270365) (lf 9371783744745506291740) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 1157540562082611208) (lf 1646665) (lf 1646665)) (node (lf 16174948529) (lf 909801896485994504) (lf 16174948529) (lf 16174948529)) (node (lf 3309947) (lf 7748542320551616135190) (lf 3309947) (lf 3309947)))) (node (node (node (lf 5033385995) (lf 783720904101576748) (lf 945863679390810150) (lf 5033385995)) (node (lf 1450033) (lf 918828890037256236) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 17248977012) (lf 14027432137) (lf 14027432137)) (node (lf 1153060609606975676) (lf 9076743917160580661260) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 114908697043081) (lf 954876381639639118) (lf 1062964968163213394) (lf 114908697043081)) (node (lf 8120639529) (lf 8855355988668131672116) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 115459526115378) (lf 14564384921) (lf 14564384921)) (node (lf 3375389) (lf 7748542316153569624078) (lf 3375389) (lf 3375389))) (node (node (lf 102814874558603) (lf 1080947481506611224) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292335) (lf 1135019264605880396) (lf 12819292335) (lf 12819292335)) (node (lf 196820501119014) (lf 5534662808028219293704) (lf 196820501119014) (lf 196820501119014)) (node (lf 3359055) (lf 129755526299716) (lf 3359055) (lf 3359055))) (node (node (lf 99517145063557) (lf 9372080982320913285148) (lf 99517145063557) (lf 99517145063557)) (node (lf 1486237360290627659) (lf 1157509776025010188) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104664576181) (lf 9076861008551869251592) (lf 139104664576181) (lf 139104664576181)) (node (lf 734172510832263184) (lf 9224110711864247484442) (lf 734172510832263184) (lf 734172510832263184)))))) (node (node (node (node (node (lf 90117) (lf 810737552788455440) (lf 1062934181702844442) (lf 90117)) (node (lf 810742502000967812) (lf 8043555122140730982430) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206509478091) (lf 88520081686540) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135041812513849524) (lf 5682236762817187397644) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10403045515) (lf 918828892922937388) (lf 1062960569982205990) (lf 10403045515)) (node (lf 3288702993) (lf 8855419034664868462636) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 88520752676886) (lf 16174948497) (lf 16174948497)) (node (lf 69827243663455) (lf 82472901722126) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10403111059) (lf 981901277938794580) (lf 9224480037820018114642) (lf 10403111059)) (node (lf 12416622761) (lf 9372026952319524274228) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278219) (lf 17247879218) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359007) (lf 9224281842053018107918) (lf 3359007) (lf 3359007))) (node (node (lf 102815008776331) (lf 6198817663272125448220) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325151) (lf 1080977168320561230) (lf 17114325151) (lf 17114325151)) (node (lf 1638568) (lf 7453124191697502322696) (lf 1638568) (lf 1638568)) (node (lf 3277139) (lf 115462277578826) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 900809545872900120) (lf 1062934181837635610) (lf 4630814725)) (node (lf 11342749833) (lf 9371783745845017919518) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710733) (lf 725164211931660302) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654554599606) (lf 107761535320076) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 95118293082253) (lf 1080959579020197934) (lf 1108019656671526950) (lf 95118293082253)) (node (lf 168228903354419) (lf 7600896323561772761134) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089990970954113170) (lf 141297579343898) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2105597) (lf 7231799294908138962958) (lf 2105597) (lf 2105597))) (node (node (lf 10256777044239291965446) (lf 6346391609265000529936) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104466222637210) (lf 1080963974181027894) (lf 104466222637210) (lf 104466222637210)) (node (lf 138003407790235) (lf 1157562556342026308) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244331) (lf 129752439291926) (lf 3244331) (lf 3244331))) (node (node (lf 10478164998020239958028) (lf 6862963500321660567580) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515681) (lf 9298239996915272777818) (lf 1515681) (lf 1515681)) (node (lf 139104127639725) (lf 134149546344456) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539297) (lf 16778215534) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541666230281) (lf 900809546141335580) (lf 945846087204618276) (lf 22541666230281)) (node (lf 7315234829) (lf 9298140884738121613342) (lf 7315234829) (lf 7315234829)) (node (lf 936861435992506508) (lf 1125988427059118094) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140204713140459) (lf 738667307253137420) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 43433863667727) (lf 927841589735833654) (lf 115456103563314) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 927837188803641390) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470487) (lf 90170758905892) (lf 52232641470487) (lf 52232641470487)) (node (lf 3514795) (lf 7748371179367729233934) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 8043618164838932889616) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107741) (lf 9371900854828492554298) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 1157562557281550418) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 107763145932836) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614550765582) (lf 7527091322972686172188) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 9127862280) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856700463) (lf 9224110701968642834440) (lf 62129856700463) (lf 62129856700463)) (node (lf 3252619) (lf 909809593067290646) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294115631236) (lf 89620801847326) (lf 1125990074984284196) (lf 900812294115631236)) (node (lf 7449468967) (lf 8855247897879028072492) (lf 7449468967) (lf 7449468967)) (node (lf 7583965263) (lf 14093533217) (lf 7583965263) (lf 7583965263)) (node (lf 2072701) (lf 1062926485121548300) (lf 2072701) (lf 2072701))) (node (node (lf 9346855575561) (lf 1135009371618508858) (lf 1126007667170328644) (lf 9346855575561)) (node (lf 1107989974287310998) (lf 1144009971320422446) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401673) (lf 10805428262) (lf 5973401673) (lf 5973401673)) (node (lf 3293463) (lf 945833992576712718) (lf 3293463) (lf 3293463))) (node (node (lf 50031738740763) (lf 8043492068447412797464) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 954875279242330188) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 5239505895649074839560) (lf 1777825) (lf 1777825)) (node (lf 3457353) (lf 16778215462) (lf 3457353) (lf 3457353))) (node (node (lf 1319065) (lf 9298077833243826683932) (lf 1319065) (lf 1319065)) (node (lf 13490495625) (lf 1098966828892192776) (lf 13490495625) (lf 13490495625)) (node (lf 16846348531) (lf 7748515291257270468616) (lf 16846348531) (lf 16846348531)) (node (lf 3441021) (lf 9224317875248083648534) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 918823943845543952) (lf 882790193923768346) (lf 1204357)) (node (lf 2751782919) (lf 8855220868584682405918) (lf 2751782919) (lf 2751782919)) (node (lf 129207314800843) (lf 909815644810723340) (lf 129207314800843) (lf 129207314800843)) (node (lf 69827109511255) (lf 7231763265011608305676) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15944059559941) (lf 94568939716652) (lf 1126010965704917030) (lf 15944059559941)) (node (lf 7583703057) (lf 1135001672419835948) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 1157532866440626198) (lf 185823505596499) (lf 185823505596499)) (node (lf 115457138711701987074490430) (lf 107761669537806) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1237015) (lf 117658683899990) (lf 1126034055449444462) (lf 1237015)) (node (lf 33539064487963) (lf 8855274924974350483510) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909905995) (lf 137449758998578) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490079) (lf 9224317870850037137422) (lf 3490079) (lf 3490079))) (node (node (lf 6862900449933387776138) (lf 6862900449926877265948) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 466993) (lf 9372081009808703979598) (lf 466993) (lf 466993)) (node (lf 16846250187) (lf 9002650693891923230728) (lf 16846250187) (lf 16846250187)) (node (lf 3424597) (lf 135253487173706) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 981874339165716504) (lf 9224480007033692536858) (lf 11074117765)) (node (lf 3959808045) (lf 8043699237328807100446) (lf 3959808045) (lf 3959808045)) (node (lf 100344237589254090412032012) (lf 738668412871671822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 113643749955258445950812216) (lf 9396142092) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 112711552966797) (lf 837768497676632116) (lf 945863679390810162) (lf 112711552966797)) (node (lf 31339638579237) (lf 8855274920576303972398) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 1157540563290570778) (lf 64327135158341) (lf 64327135158341)) (node (lf 3195139) (lf 9076473702282449567758) (lf 3195139) (lf 3195139))) (node (node (lf 100615985504407) (lf 6420241635954756255760) (lf 100615985504407) (lf 100615985504407)) (node (lf 137451571470490) (lf 9372080996614564446262) (lf 137451571470490) (lf 137451571470490)) (node (lf 137453651968154) (lf 1098989370558283850) (lf 137453651968154) (lf 137453651968154)) (node (lf 3391789) (lf 90170288537626) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413228684) (lf 9297933718055750565916) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105505) (lf 1144046255204139120) (lf 2105505) (lf 2105505)) (node (lf 132507057627309) (lf 675614714251886600) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195245) (lf 693636808537489430) (lf 3195245) (lf 3195245)))) (node (node (node (lf 79791760605864921497911300) (lf 89620667629596) (lf 7748515306650433257508) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 1134993975838441502) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556239) (lf 10805788698) (lf 61028197556239) (lf 61028197556239)) (node (lf 139105067032763) (lf 8707601870102859120652) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 96217938927759) (lf 1080963977066709046) (lf 134148204118066) (lf 96217938927759)) (node (lf 34638307680295) (lf 8855392014166615818286) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384979) (lf 1125990077601628196) (lf 14564384979) (lf 14564384979)) (node (lf 3244301) (lf 9224110705267177717774) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028833030774792) (lf 8855364976076177129488) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091067) (lf 9371927876426256826426) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 1126029660020228204) (lf 8523604055) (lf 8523604055)) (node (lf 3408193) (lf 11006754852) (lf 3408193) (lf 3408193))) (node (node (lf 105014031999119) (lf 7379535384781250838556) (lf 105014031999119) (lf 105014031999119)) (node (lf 112163609419908) (lf 738678858701897736) (lf 112163609419908) (lf 112163609419908)) (node (lf 69826438094895) (lf 945830694041731080) (lf 69826438094895) (lf 69826438094895)) (node (lf 3473785) (lf 1107967979624382486) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1812045835) (lf 810740302842593320) (lf 115454224252966) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 7527109346167288709164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965257) (lf 17248911468) (lf 7583965257) (lf 7583965257)) (node (lf 68727329366077) (lf 7453367388276404027404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 82209907429036952849072140) (lf 981894680869027912) (lf 1062960570116702282) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 8855256909476329340980) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 135250735710246) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 1107963581577969678) (lf 3424537) (lf 3424537))) (node (node (lf 10404369013426366930954) (lf 9371765728147973521432) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228243487) (lf 9298122895628379537484) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 630578717978099720) (lf 1990891) (lf 1990891)) (node (lf 3244363) (lf 15838576690) (lf 3244363) (lf 3244363))) (node (node (lf 29140078370853) (lf 9298113862040845713436) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270217) (lf 725157614727577612) (lf 14564270217) (lf 14564270217)) (node (lf 2007157) (lf 8707773004689676255240) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 1107967979624972310) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335443) (lf 734172511369134104) (lf 1107970178647736346) (lf 1335443)) (node (lf 3691307015) (lf 7379535385880762466334) (lf 3691307015) (lf 3691307015)) (node (lf 1053962173398212746) (lf 88520082178060) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8523800663) (lf 639588120282644492) (lf 8523800663) (lf 8523800663))) (node (node (lf 24740957888517) (lf 819750800632234030) (lf 1126015363751493670) (lf 24740957888517)) (node (lf 16174686383) (lf 9371756733043346669614) (lf 16174686383) (lf 16174686383)) (node (lf 133605361377491) (lf 141297311399958) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754603163838) (lf 9530359822) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 47832447000599) (lf 138549404860536) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341787) (lf 9371846809433940754486) (lf 4228341787) (lf 4228341787)) (node (lf 67626072694859) (lf 1157540566109143108) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260709) (lf 1125977980356378638) (lf 3260709) (lf 3260709))) (node (node (lf 8043618171440365453450) (lf 7895918118056491204636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564849) (lf 1135023662652391508) (lf 1564849) (lf 1564849)) (node (lf 62129722466349) (lf 90169080578056) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490139) (lf 134154512400466) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543577607) (lf 1144003925751349272) (lf 945846087204519972) (lf 1543577607)) (node (lf 163831125213194) (lf 9371864810638310735902) (lf 163831125213194) (lf 163831125213194)) (node (lf 130306155323595) (lf 78073983025166) (lf 130306155323595) (lf 130306155323595)) (node (lf 69827377979483) (lf 675616913275142156) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7527046286980976582794) (lf 954862087988478004) (lf 1126007667169984562) (lf 7527046286980976582794)) (node (lf 64325524299813) (lf 7600977388355065577518) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470319301) (lf 1125988427864424474) (lf 134704470319301) (lf 134704470319301)) (node (lf 3285391) (lf 7231817309306648477710) (lf 3285391) (lf 3285391))) (node (node (lf 118208171532435) (lf 6715398548333900709904) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 9298077849736501100602) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 1157562556744679498) (lf 8389369947) (lf 8389369947)) (node (lf 3227955) (lf 111061009776666) (lf 3227955) (lf 3227955))) (node (node (lf 34636696870935) (lf 7822203199355556839452) (lf 34636696870935) (lf 34636696870935)) (node (lf 42336097181701) (lf 141303753916449) (lf 42336097181701) (lf 42336097181701)) (node (lf 1080994218401956012) (lf 7453178234893030866952) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3375473) (lf 9076491721079005593622) (lf 3375473) (lf 3375473)))) (node (node (node (lf 92919001325701) (lf 810737553727979550) (lf 909817292064899108) (lf 92919001325701)) (node (lf 1062946280693858444) (lf 7527055302971760164908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 1318950) (lf 14027448523) (lf 14027448523)) (node (lf 138005018534075) (lf 945832893064986636) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 113810124955787) (lf 900822190994817082) (lf 7748542345840383574084) (lf 113810124955787)) (node (lf 65424633258007) (lf 8855419035764380090414) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384919) (lf 107762944606246) (lf 14564384919) (lf 14564384919)) (node (lf 3293455) (lf 945833992576614414) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 9372026932528314974224) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1144016568390189114) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 141303753916526) (lf 8523603999) (lf 8523603999)) (node (lf 3522881) (lf 409638) (lf 3522881) (lf 3522881))) (node (node (lf 855771900802154638) (lf 8855274910680699322396) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1687752) (lf 1157532865501102088) (lf 1687752) (lf 1687752)) (node (lf 13577380161132323012656) (lf 1107960283042988040) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3219847) (lf 1107967979624480790) (lf 3219847) (lf 3219847)))) (node (node (node (lf 122891) (lf 918826693899681832) (lf 135247849472038) (lf 122891)) (node (lf 104465417232526) (lf 7896125292435443646508) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448521) (lf 16375513121) (lf 14027448521) (lf 14027448521)) (node (lf 139105067245805) (lf 909804097925365772) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 97316511015053) (lf 954875282128011340) (lf 1126010965705211978) (lf 97316511015053)) (node (lf 3825639449) (lf 8043618184630142189620) (lf 3825639449) (lf 3825639449)) (node (lf 103972048106303450790821912) (lf 141300398063666) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3277083) (lf 882783599672721422) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 8043618169236979400728) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1080976068808933452) (lf 12819325103) (lf 12819325103)) (node (lf 974959) (lf 630578722004631560) (lf 974959) (lf 974959)) (node (lf 3391821) (lf 16778215474) (lf 3391821) (lf 3391821))) (node (node (lf 1315079681447600132) (lf 9298140883638609985564) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13490495625) (lf 725162012774154252) (lf 13490495625) (lf 13490495625)) (node (lf 68727329169461) (lf 945830695921139720) (lf 68727329169461) (lf 68727329169461)) (node (lf 3506559) (lf 7453223280784909303834) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 2483101701) (lf 783715955561054232) (lf 9224254827052323602458) (lf 2483101701)) (node (lf 22542605918217) (lf 8043618172535514284062) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688581) (lf 1157562552583929868) (lf 51132458688581) (lf 51132458688581)) (node (lf 140204310421719) (lf 84671790792716) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 81000834017453136196747268) (lf 927837191689322542) (lf 1126029657402867750) (lf 81000834017453136196747268)) (node (lf 11879653521) (lf 8855256906177794457646) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970954121427) (lf 1157562553255018518) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1056893) (lf 5682272792713718054926) (lf 1056893) (lf 1056893))) (node (node (lf 47832446984199) (lf 6420169578360718196752) (lf 47832446984199) (lf 47832446984199)) (node (lf 8254873627) (lf 9298077847537477845046) (lf 8254873627) (lf 8254873627)) (node (lf 104576584825608357357895706) (lf 1157559257807093828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309863) (lf 10066739222) (lf 3309863) (lf 3309863))) (node (node (lf 51129237069837) (lf 9297870667660967264284) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548465) (lf 9372026971011221946454) (lf 1548465) (lf 1548465)) (node (lf 1639378441399271468) (lf 111059801817096) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3440993) (lf 134156257230956) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617434119) (lf 783715955829489692) (lf 1107975676205776932) (lf 2617434119)) (node (lf 3288702989) (lf 8043735266125826129950) (lf 3288702989) (lf 3288702989)) (node (lf 130305886871693) (lf 1157554856136638478) (lf 130305886871693) (lf 130305886871693)) (node (lf 13946306041455445753914) (lf 7231817308207136849932) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 25840603766799) (lf 1144013272338382900) (lf 1098989367538040882) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 9371864819434403758126) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134154714497220) (lf 90168610832420) (lf 134154714497220) (lf 134154714497220)) (node (lf 3350935) (lf 9224065669270903930894) (lf 3350935) (lf 3350935))) (node (node (lf 963857191877664914) (lf 7822230214356251344912) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094074909) (lf 9298086856935755857978) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1157559258746617938) (lf 6241820701) (lf 6241820701)) (node (lf 3391797) (lf 134150754304026) (lf 3391797) (lf 3391797))) (node (node (lf 34636696838159) (lf 7527082315773431414812) (lf 34636696838159) (lf 34636696838159)) (node (lf 11953868503918762827780) (lf 630578723279699976) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7584211023) (lf 7231862342004387381256) (lf 7584211023) (lf 7584211023)) (node (lf 3482023) (lf 7748371183765775745046) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261177481) (lf 954852741804097566) (lf 9076743930354720194596) (lf 110512261177481)) (node (lf 1433647) (lf 9371729710346070769708) (lf 1433647) (lf 1433647)) (node (lf 114363102478478) (lf 13153894433) (lf 114363102478478) (lf 114363102478478)) (node (lf 9372081034555501002938) (lf 1107962482066243596) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 927837190414786698) (lf 963872585778118714) (lf 9224317900536851087428) (lf 927837190414786698)) (node (lf 104465954168982) (lf 1080959576134516782) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804116164759) (lf 115459526115366) (lf 135804116164759) (lf 135804116164759)) (node (lf 3490065) (lf 1107963581577871374) (lf 3490065) (lf 3490065))) (node (node (lf 32437539397643) (lf 6862891440528599253016) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564735) (lf 927853681478058060) (lf 1564735) (lf 1564735)) (node (lf 1056849) (lf 1126034055449444385) (lf 1056849) (lf 1056849)) (node (lf 3227973) (lf 15838576678) (lf 3227973) (lf 3227973))) (node (node (lf 270361) (lf 8043681221830785957916) (lf 270361) (lf 270361)) (node (lf 1477229061658451976) (lf 1157554855733985288) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1153054011597390000) (lf 945830694041829384) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3342715) (lf 8707773012386257649686) (lf 3342715) (lf 3342715)))) (node (node (node (lf 614411) (lf 810742501865848876) (lf 107759522054182) (lf 614411)) (node (lf 3288719405) (lf 9298077842039919706156) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 16510099574) (lf 16174948557) (lf 16174948557)) (node (lf 1153060609606910140) (lf 9224317869750525509644) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7674566190327676371080) (lf 981897979403911246) (lf 9224435001823744327762) (lf 7674566190327676371080)) (node (lf 8120639513) (lf 9298077846437966217268) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 141301337702450) (lf 14564368585) (lf 14564368585)) (node (lf 3391773) (lf 8707773007988211138574) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603019) (lf 9372026936926361485336) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292319) (lf 1144026463994839116) (lf 12819292319) (lf 12819292319)) (node (lf 16174882985) (lf 6051171642093026263048) (lf 16174882985) (lf 16174882985)) (node (lf 3457359) (lf 13154238532) (lf 3457359) (lf 3457359))) (node (node (lf 99517413499013) (lf 6862945487022662680606) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486230763086635018) (lf 738678858970333196) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139104664330421) (lf 1107960283043577864) (lf 139104664330421) (lf 139104664330421)) (node (lf 734173610343907344) (lf 84665751093274) (lf 734173610343907344) (lf 734173610343907344)))))) (node (node (node (node (node (lf 90119) (lf 819744752043212816) (lf 84669777625114) (lf 90119)) (node (lf 30239724216359) (lf 6715398556030482104350) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455051) (lf 141296639819788) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554908508340) (lf 6051171644292049518604) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 13624270987) (lf 927836092177694764) (lf 111058056986662) (lf 13624270987)) (node (lf 7583703085) (lf 9298140892434703007788) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 141297310810134) (lf 1728595) (lf 1728595)) (node (lf 69827243663423) (lf 90169483231246) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 14161207443) (lf 116559172272212) (lf 1099008059236008044) (lf 14161207443)) (node (lf 12416622745) (lf 9372080995515052818484) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 141303619682354) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408159) (lf 8707809036785230168078) (lf 3408159) (lf 3408159))) (node (node (lf 120407194820747) (lf 6346391615862070296604) (lf 120407194820747) (lf 120407194820747)) (node (lf 9371806279240076607646) (lf 9298239990318203011150) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16107765928) (lf 7748272096877392019464) (lf 16107765928) (lf 16107765928)) (node (lf 3293523) (lf 129755928952906) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9463472261) (lf 918823944382414872) (lf 1098962979259269146) (lf 9463472261)) (node (lf 11879653513) (lf 8043681222930297585694) (lf 11879653513) (lf 11879653513)) (node (lf 44535388872717) (lf 693632416597884942) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805928128694) (lf 111060070252556) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 112710479126669) (lf 95668451344430) (lf 1126034055449444390) (lf 112710479126669)) (node (lf 168229171789875) (lf 7822257252446690033710) (lf 168229171789875) (lf 168229171789875)) (node (lf 1744981) (lf 882794047985975322) (lf 1744981) (lf 1744981)) (node (lf 2105585) (lf 7453160223793056235534) (lf 2105585) (lf 2105585))) (node (node (lf 87421443301523) (lf 6862900443329807499280) (lf 87421443301523) (lf 87421443301523)) (node (lf 137451705696443) (lf 9372026953419035902006) (lf 137451705696443) (lf 137451705696443)) (node (lf 137453652033738) (lf 945866983227408458) (lf 137453652033738) (lf 137453652033738)) (node (lf 3260715) (lf 10067230742) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186381) (lf 7527046286976412385308) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105529) (lf 9372026973210245202010) (lf 2105529) (lf 2105529)) (node (lf 130307900154029) (lf 135249057988616) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359079) (lf 135256305746036) (lf 3359079) (lf 3359079)))) (node (node (node (lf 40133852274697) (lf 918823944650850332) (lf 90167335862308) (lf 40133852274697)) (node (lf 59926403915789) (lf 9371927861033094037534) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697804) (lf 1157562552718147598) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140204713140443) (lf 7231862344203410636812) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 81605370651179753903570950) (lf 954863187500105782) (lf 1108000964973576242) (lf 81605370651179753903570950)) (node (lf 1499191) (lf 9298086850338686091310) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 141298250924068) (lf 65426781003799) (lf 65426781003799)) (node (lf 3547567) (lf 8707601871202370748430) (lf 3547567) (lf 3547567))) (node (node (lf 10330573015638421454856) (lf 7600977371862391160848) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12685107381) (lf 8855419042361449857082) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 141303082762348) (lf 6376087631) (lf 6376087631)) (node (lf 3391803) (lf 111061680865316) (lf 3391803) (lf 3391803))) (node (node (lf 87421577519247) (lf 7896026204447548293148) (lf 87421577519247) (lf 87421577519247)) (node (lf 112713432342661) (lf 17248092168) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523735119) (lf 74770146443272) (lf 8523735119) (lf 8523735119)) (node (lf 3408249) (lf 945838390623125526) (lf 3408249) (lf 3408249)))) (node (node (node (lf 900812294652502148) (lf 1134996726899245086) (lf 9224480012531250675748) (lf 900812294652502148)) (node (lf 4228243471) (lf 9297969755648862617644) (lf 4228243471) (lf 4228243471)) (node (lf 5436465169) (lf 14094180434) (lf 5436465169) (lf 5436465169)) (node (lf 68727732084845) (lf 76973196328972) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26939175854093) (lf 1144016570873266234) (lf 9224480030123436720196) (lf 26939175854093)) (node (lf 135252682399894) (lf 9372080992216517935150) (lf 135252682399894) (lf 135252682399894)) (node (lf 8120901719) (lf 8657944614) (lf 8120901719) (lf 8120901719)) (node (lf 3326231) (lf 1062927584633176078) (lf 3326231) (lf 3326231))) (node (node (lf 50031738707979) (lf 7527046284777389129752) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309039) (lf 9298113888429124780108) (lf 4228309039) (lf 4228309039)) (node (lf 2105553) (lf 76974940848136) (lf 2105553) (lf 2105553)) (node (lf 3539273) (lf 13153894450) (lf 3539273) (lf 3539273))) (node (node (lf 1319057) (lf 9371864809538799108124) (lf 1319057) (lf 1319057)) (node (lf 1712329) (lf 1157559253780561928) (lf 1712329) (lf 1712329)) (node (lf 16577880275) (lf 882780301137838088) (lf 16577880275) (lf 16577880275)) (node (lf 3506557) (lf 1062931982814380054) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 927831143100301328) (lf 909811792090644506) (lf 1335429)) (node (lf 30239724199943) (lf 6862999530218191224862) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982156300426) (lf 945844441829752844) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69827109511223) (lf 7453124193896525578252) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 24740957921293) (lf 1135001675037114412) (lf 1062964968028782630) (lf 24740957921293)) (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 909815645481811990) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204578889919) (lf 111060204470286) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 17044108140551) (lf 1144031964036055126) (lf 1126035154961088622) (lf 17044108140551)) (node (lf 4094124059) (lf 9297996782744185028662) (lf 4094124059) (lf 4094124059)) (node (lf 52232909905947) (lf 141304022384690) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522847) (lf 1062927584767868942) (lf 3522847) (lf 3522847))) (node (node (lf 8043492070650799079562) (lf 7526983236581629083676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96718788214909369626001440) (lf 9298140914424935563348) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1941613) (lf 9076437670186895654920) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 137452510462026) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 1080953530968047640) (lf 90163309232164) (lf 13221601413)) (node (lf 3959791627) (lf 8855355976573503766558) (lf 3959791627) (lf 3959791627)) (node (lf 100344827939109294114947084) (lf 88520215805966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13872528070710259286072) (lf 134149814779916) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 6346382602072256233604) (lf 900818892459933748) (lf 1062957271447273522) (lf 6346382602072256233604)) (node (lf 64325255864371) (lf 837765196256067630) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262711230546) (lf 141297579835418) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3227907) (lf 6051225688587089690638) (lf 3227907) (lf 3227907))) (node (node (lf 118208171548823) (lf 6862963493724590800912) (lf 118208171548823) (lf 118208171548823)) (node (lf 137451705688218) (lf 8043681238323460374586) (lf 137451705688218) (lf 137451705688218)) (node (lf 1126020317460381850) (lf 1107996569813041226) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3506477) (lf 10335076378) (lf 3506477) (lf 3506477))) (node (node (lf 103364831715468) (lf 6862972507520915324956) (lf 103364831715468) (lf 103364831715468)) (node (lf 9445588753034933305504) (lf 9372081028500401651824) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104127393965) (lf 7748308125674411048968) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244397) (lf 7453178242589612261398) (lf 3244397) (lf 3244397)))) (node (node (node (lf 79791760605869319544422404) (lf 1134996726765027356) (lf 882795694300626980) (lf 79791760605869319544422404)) (node (lf 130304812884109) (lf 9371765736944066543656) (lf 130304812884109) (lf 130304812884109)) (node (lf 61029271330831) (lf 17248239642) (lf 61029271330831) (lf 61029271330831)) (node (lf 140204578857179) (lf 738667312084975628) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 113810124972175) (lf 100066497855542) (lf 135247849963570) (lf 113810124972175)) (node (lf 34638307680279) (lf 9371900848231422787630) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415315) (lf 1157562554194542628) (lf 135804250415315) (lf 135804250415315)) (node (lf 3293453) (lf 78068681326606) (lf 3293453) (lf 3293453))) (node (node (lf 972878685320454294) (lf 9298140877041540218896) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058221) (lf 9298239979323086733370) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1157562559026380908) (lf 6376054815) (lf 6376054815)) (node (lf 3440961) (lf 134151425392676) (lf 3440961) (lf 3440961))) (node (node (lf 720663361889681550) (lf 7527109337371195686940) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 116561655931012) (lf 88519813152776) (lf 116561655931012) (lf 116561655931012)) (node (lf 1974385) (lf 1062924286098194440) (lf 1974385) (lf 1974385)) (node (lf 3506553) (lf 1125982378402299926) (lf 3506553) (lf 3506553)))) (node (node (node (lf 106507) (lf 819747502097350696) (lf 129749620244518) (lf 106507)) (node (lf 104465417232526) (lf 8043618180232095678508) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436416017) (lf 1319022) (lf 5436416017) (lf 5436416017)) (node (lf 114852675792889672658288700) (lf 882782500161093644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 82209907429036952849072136) (lf 109962102505544) (lf 9076861044835752968266) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 9297978767246163886132) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 141303753916454) (lf 8120901705) (lf 8120901705)) (node (lf 3490073) (lf 7453367389375915655182) (lf 3490073) (lf 3490073))) (node (node (lf 10404369013426501148682) (lf 7527109335172172431384) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341871) (lf 8855419052257054507084) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 7231754255613330292744) (lf 1925283) (lf 1925283)) (node (lf 3260747) (lf 901170) (lf 3260747) (lf 3260747))) (node (node (lf 1315079681447624741) (lf 8043744272225569259548) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646729) (lf 1157503178955145228) (lf 1646729) (lf 1646729)) (node (lf 68727597867093) (lf 909801898902110216) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408255) (lf 1125982378402889750) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 89070240874628) (lf 734173610880778264) (lf 7748515301152875118618) (lf 89070240874628)) (node (lf 10846928735012546469894) (lf 7527109338470707314718) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1679437) (lf 141296640311308) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 9002650696090946486284) (lf 8523800631) (lf 8523800631))) (node (node (lf 42334217805837) (lf 837765199141748782) (lf 129749754937382) (lf 42334217805837)) (node (lf 11879686313) (lf 6863008546213539004462) (lf 11879686313) (lf 11879686313)) (node (lf 120410953375891) (lf 1157559254720086038) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754603131070) (lf 134149948997646) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 30238650327047) (lf 139648916504696) (lf 30238650327047) (lf 30238650327047)) (node (lf 3959840795) (lf 7822338321638029361206) (lf 3959840795) (lf 3959840795)) (node (lf 50033349713947) (lf 1157554859760517188) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309861) (lf 84672461881366) (lf 3309861) (lf 3309861))) (node (node (lf 8043618172539877081226) (lf 8043492070646436053020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564833) (lf 9372081013107238862932) (lf 1564833) (lf 1564833)) (node (lf 68726792233005) (lf 9127116808) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 135254024044626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 734173611149213724) (lf 1062939679260983332) (lf 2617319431)) (node (lf 163831125229578) (lf 8043708244528061857822) (lf 163831125229578) (lf 163831125229578)) (node (lf 114912724082829) (lf 882794047180668942) (lf 114912724082829) (lf 114912724082829)) (node (lf 69827377979451) (lf 675616917301673996) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7527046286980775231620) (lf 963869287243235380) (lf 945866977925742642) (lf 7527046286980775231620)) (node (lf 11363716799950966136868) (lf 8043699246124900122670) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1098997070630109380) (lf 1157562553523453978) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293443) (lf 7453178238191565750286) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 7527055287578597376016) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 9371864826031473524794) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 1062964971585765458) (lf 6241869853) (lf 6241869853)) (node (lf 3277107) (lf 115459056353306) (lf 3277107) (lf 3277107))) (node (node (lf 52228882915351) (lf 8043564128240474112028) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734143692805) (lf 141304022384673) (lf 46734143692805) (lf 46734143692805)) (node (lf 1135037413930401964) (lf 9076491713382424199176) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3408241) (lf 9224065673668950442006) (lf 3408241) (lf 3408241)))) (node (node (node (lf 110511187370117) (lf 819744752982736926) (lf 9076707901557701165092) (lf 110511187370117)) (node (lf 1062952877965025420) (lf 7600842279266732589100) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912858300559) (lf 2105382) (lf 114912858300559) (lf 114912858300559)) (node (lf 138004481663163) (lf 1062926485121449996) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 113811198828687) (lf 918836589504331834) (lf 909834884250943556) (lf 113811198828687)) (node (lf 65424633159703) (lf 981880384332185646) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 141300398063654) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408145) (lf 1062927584633077774) (lf 3408145) (lf 3408145))) (node (node (lf 17044376608779) (lf 1134986279257047056) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091053) (lf 9372026963314640552008) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 137449758998638) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 13153894438) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 837755300651417628) (lf 1318945) (lf 1318945)) (node (lf 1753288) (lf 909815644542287880) (lf 1753288) (lf 1753288)) (node (lf 13577380161132188794928) (lf 1125974681820905480) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3244411) (lf 8707745990788493377558) (lf 3244411) (lf 3244411)))) (node (node (node (lf 5033287691) (lf 92369916461096) (lf 137447141163046) (lf 5033287691)) (node (lf 104465417232526) (lf 8043699245025388494892) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948559) (lf 16375881844) (lf 16174948559) (lf 16174948559)) (node (lf 139105067245757) (lf 8707809035685718540300) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 97316511015049) (lf 1080976071694614604) (lf 9076897073632771997770) (lf 97316511015049)) (node (lf 8120639541) (lf 9297996781644673400884) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 111061479538738) (lf 14564384981) (lf 14564384981)) (node (lf 3293467) (lf 9076680867865308987406) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 918817894920978456) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 9298239989218691383372) (lf 12819325087) (lf 12819325087)) (node (lf 909351) (lf 9076428662987640897544) (lf 909351) (lf 909351)) (node (lf 3457357) (lf 111063828348996) (lf 3457357) (lf 3457357))) (node (node (lf 99517413531813) (lf 9371927859933582409756) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 1157507577001721868) (lf 1663051) (lf 1663051)) (node (lf 1675405039931916340) (lf 9224317867551502254088) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3539327) (lf 7748371185964799000602) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 4630585349) (lf 810737553325326360) (lf 9224281848650087874586) (lf 4630585349)) (node (lf 10920724719606218145800) (lf 8855274911780210950174) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59928551710789) (lf 10805690382) (lf 59928551710789) (lf 59928551710789)) (node (lf 135805995245751) (lf 90169349013516) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 95117487743115) (lf 954858789453594670) (lf 134148204118054) (lf 95117487743115)) (node (lf 16174686377) (lf 819750797746552878) (lf 16174686377) (lf 16174686377)) (node (lf 981902380739747986) (lf 738678859909857306) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1056889) (lf 6051207674188580175886) (lf 1056889) (lf 1056889))) (node (node (lf 10256632915856673923078) (lf 6862891436130552741904) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 94905178124558541550665754) (lf 9371864823832450269238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 1107993271278157892) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424553) (lf 107762206408726) (lf 3424553) (lf 3424553))) (node (node (lf 10478164982626875817996) (lf 9371657643955939688476) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1548449) (lf 1135024762164019286) (lf 1548449) (lf 1548449)) (node (lf 132507057873101) (lf 115457848393736) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473761) (lf 137454792163436) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 810737553593761820) (lf 1125990074983694372) (lf 1122313)) (node (lf 3020201997) (lf 8043744273325080887326) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323533) (lf 88520216395790) (lf 130306155323533) (lf 130306155323533)) (node (lf 1702428837122097210) (lf 7748326142271943819276) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 43432789811215) (lf 837769597188259894) (lf 1107996566926999602) (lf 43432789811215)) (node (lf 134153036562613) (lf 7822347324439237607470) (lf 134153036562613) (lf 134153036562613)) (node (lf 134154915848388) (lf 882795697723179044) (lf 134154915848388) (lf 134154915848388)) (node (lf 3416479) (lf 738668406764765198) (lf 3416479) (lf 3416479))) (node (node (lf 963870386017198226) (lf 9371765723749927010320) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107765) (lf 9371873833230728282170) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1108000967859552338) (lf 8389369933) (lf 8389369933)) (node (lf 3424565) (lf 137449289236506) (lf 3424565) (lf 3424565))) (node (node (lf 86440483642843358226989070) (lf 7822230220953321111580) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1459208065542299652) (lf 1157502079175065608) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 7584210991) (lf 7453223270889304653832) (lf 7584210991) (lf 7584210991)) (node (lf 3506545) (lf 738672809643114518) (lf 3506545) (lf 3506545)))) (node (node (node (lf 110512261243017) (lf 963859941058854942) (lf 1062939679395774500) (lf 110512261243017)) (node (lf 3288719399) (lf 6862999537914772619308) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 13154656324) (lf 1712209) (lf 1712209)) (node (lf 9372081034554964132026) (lf 1125976880844161036) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 927837191354318991) (lf 981886984287633466) (lf 1062957271581818948) (lf 927837191354318991)) (node (lf 135252682408119) (lf 9298239972726016966702) (lf 135252682408119) (lf 135252682408119)) (node (lf 16577650839) (lf 141301337702438) (lf 16577650839) (lf 16577650839)) (node (lf 3522833) (lf 1125977980355788814) (lf 3522833) (lf 3522833))) (node (node (lf 50031738724379) (lf 8043483061248158040088) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 9298086866831360507980) (lf 4228341815) (lf 4228341815)) (node (lf 106390194915959185433296928) (lf 1126034055919255668) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260741) (lf 901158) (lf 3260741) (lf 3260741))) (node (node (lf 270353) (lf 7822338307344378200092) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 88519813742600) (lf 14027399365) (lf 14027399365)) (node (lf 16577896691) (lf 74774173073416) (lf 16577896691) (lf 16577896691)) (node (lf 3375485) (lf 909809595483504662) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597722763) (lf 819749701120606252) (lf 1107993268392067110) (lf 9597722763)) (node (lf 3288719401) (lf 9371864818334892130348) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 17248993398) (lf 14027432081) (lf 14027432081)) (node (lf 1153060609204256956) (lf 1062926485256241164) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 7674638256168252850316) (lf 1080977171206242382) (lf 1108000964973805650) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 9371864822732938641460) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 141303082745906) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 909805197436993550) (lf 3440925) (lf 3440925))) (node (node (lf 120409073885339) (lf 1134990677303558168) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 9372081008709192351820) (lf 17114325175) (lf 17114325175)) (node (lf 1966280) (lf 639585916427550728) (lf 1966280) (lf 1966280)) (node (lf 3162451) (lf 134153572876356) (lf 3162451) (lf 3162451))) (node (node (lf 810742502202319010) (lf 8043537107742221467678) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1486237360156401674) (lf 1157515273583230988) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 138554908754132) (lf 9224470989938833129480) (lf 138554908754132) (lf 138554908754132)) (node (lf 756694357259911184) (lf 882790193923670042) (lf 756694357259911184) (lf 756694357259911184)))))) (node (node (node (node (node (lf 141837671120900) (lf 837759150552727568) (lf 1107970178647638042) (lf 141837671120900)) (node (lf 3154452519) (lf 7600842271570151194654) (lf 3154452519) (lf 3154452519)) (node (lf 129207314784459) (lf 882794047046451212) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023543) (lf 639588115450806284) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 954857689941966892) (lf 1098989367538040870) (lf 13624369291)) (node (lf 3288670225) (lf 1080958476622889004) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 88520752775190) (lf 185823237144659) (lf 185823237144659)) (node (lf 115457138711704186634616894) (lf 9529769998) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14161240211) (lf 1135023665269669972) (lf 1108015258624966764) (lf 14161240211)) (node (lf 12416524441) (lf 7822257256844736544822) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978123) (lf 135250735710258) (lf 67626206978123) (lf 67626206978123)) (node (lf 3440927) (lf 945833994456023054) (lf 3440927) (lf 3440927))) (node (node (lf 120409073901723) (lf 6420178592157042720796) (lf 120409073901723) (lf 120409073901723)) (node (lf 516145) (lf 9372026966613175435342) (lf 516145) (lf 516145)) (node (lf 16846266603) (lf 8707502788712033533960) (lf 16846266603) (lf 16846266603)) (node (lf 3342675) (lf 13556891722) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074084997) (lf 927831143637172248) (lf 1107970178648227866) (lf 11074084997)) (node (lf 12416524425) (lf 7600977379558972555294) (lf 12416524425) (lf 12416524425)) (node (lf 51132458639373) (lf 1157509776159227918) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654554370230) (lf 115458116829196) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 112711552868493) (lf 1144009973803499566) (lf 1126035154961088550) (lf 112711552868493)) (node (lf 168229171806259) (lf 7896044228741662457902) (lf 168229171806259) (lf 168229171806259)) (node (lf 48933972369477) (lf 909815645750247450) (lf 48933972369477) (lf 48933972369477)) (node (lf 3162371) (lf 7748308128972945932302) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834835) (lf 7526983229984559317008) (lf 100615582834835) (lf 100615582834835)) (node (lf 1126004373065261210) (lf 1135007169977974838) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 120410617757850) (lf 1157540566511796298) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309867) (lf 134150485868566) (lf 3309867) (lf 3309867))) (node (node (lf 87971467575436) (lf 8043555121041219354652) (lf 87971467575436) (lf 87971467575436)) (node (lf 1450145) (lf 1144034160576233562) (lf 1450145) (lf 1450145)) (node (lf 139104396091597) (lf 137448081276936) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424615) (lf 137455329034356) (lf 3424615) (lf 3424615)))) (node (node (node (lf 40134926016521) (lf 954852741669879836) (lf 1125990074983792676) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 1080950780041494558) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027648652) (lf 10805755926) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140204713140411) (lf 7453223273088327909388) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 81605370723237347941498886) (lf 963870386754863158) (lf 1126015363751493682) (lf 81605370723237347941498886)) (node (lf 31339772796967) (lf 9371873826633658515502) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907479) (lf 1098968479837356068) (lf 65427317907479) (lf 65427317907479)) (node (lf 3383707) (lf 738668411596603406) (lf 3383707) (lf 3383707))) (node (node (lf 10330573028833030774806) (lf 7896125277042280857616) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107373) (lf 981886981401952314) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 1157559260491448428) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 115459727441956) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031895) (lf 8043600157037493141532) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111478853765) (lf 725162012505718792) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523735087) (lf 882780298319020040) (lf 8523735087) (lf 8523735087)) (node (lf 3424633) (lf 1062931982679588886) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138699) (lf 774711505823563816) (lf 107756703334438) (lf 1138699)) (node (lf 7449468943) (lf 7527091331768779194412) (lf 7449468943) (lf 7449468943)) (node (lf 5436448841) (lf 17248698450) (lf 5436448841) (lf 5436448841)) (node (lf 68727732084797) (lf 1098955282677383180) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 26939175854089) (lf 927851485340483656) (lf 8707809069770579001418) (lf 26939175854089)) (node (lf 1515577) (lf 7527091336166825705524) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 17247879206) (lf 5973385289) (lf 5973385289)) (node (lf 3375385) (lf 78072707956750) (lf 3375385) (lf 3375385))) (node (node (lf 10404224882845128286218) (lf 7600842268271616311320) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228309023) (lf 8855401037858544992332) (lf 4228309023) (lf 4228309023)) (node (lf 1712289) (lf 6051162634893771505672) (lf 1712289) (lf 1712289)) (node (lf 3162443) (lf 13556596786) (lf 3162443) (lf 3162443))) (node (node (lf 1351843) (lf 8043708243428550230044) (lf 1351843) (lf 1351843)) (node (lf 14027399305) (lf 1107974028146950152) (lf 14027399305) (lf 14027399305)) (node (lf 16846315731) (lf 9002893888271801679880) (lf 16846315731) (lf 16846315731)) (node (lf 3539325) (lf 9003074039953478221846) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 1080953530431176720) (lf 945840589646479386) (lf 1204363)) (node (lf 3691372583) (lf 6863008537417445982238) (lf 3691372583) (lf 3691372583)) (node (lf 1053955576194228362) (lf 1157540562351046668) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8121147447) (lf 7748272099076415275020) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143965709) (lf 1144008874291871788) (lf 115456103563302) (lf 42333143965709)) (node (lf 11879702697) (lf 6862999539014284247086) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 945844442500841494) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754603163894) (lf 115458251046926) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 30238650343447) (lf 131952335061104) (lf 9224480056511715786868) (lf 30238650343447)) (node (lf 4228341811) (lf 9371783759039157452854) (lf 4228341811) (lf 4228341811)) (node (lf 52232909840411) (lf 909834887673495620) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 1098956382189502478) (lf 3178789) (lf 3178789))) (node (node (lf 8043618172539944263826) (lf 7600770212876601507868) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564861) (lf 9371927890719907987540) (lf 1564861) (lf 1564861)) (node (lf 68727060930637) (lf 82472499068936) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178841) (lf 129756465823826) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221798021) (lf 89620399194136) (lf 882795691481808932) (lf 13221798021)) (node (lf 1342104577880981514) (lf 918821193455861790) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 100344827939109294114897932) (lf 141296773939214) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13872528070710125068344) (lf 135249326424076) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7526974222789667537028) (lf 918833290969448500) (lf 107759522054194) (lf 7526974222789667537028)) (node (lf 33538661834789) (lf 9297996778346138517550) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230532) (lf 1157559254988521498) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3252619) (lf 693632410490978318) (lf 3252619) (lf 3252619))) (node (node (lf 118209782161559) (lf 7527046280379342618640) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 8043699252721969889338) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 1157560357721391178) (lf 6241869909) (lf 6241869909)) (node (lf 3457327) (lf 10335174682) (lf 3457327) (lf 3457327))) (node (node (lf 1302559) (lf 7527055294175667142684) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1144052852273938552) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416012) (lf 9076473698983914684424) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3309933) (lf 7748326147769501958166) (lf 3309933) (lf 3309933)))) (node (node (node (lf 92918464454789) (lf 774708756708950046) (lf 9076680879959936892964) (lf 92918464454789)) (node (lf 846773498580074636) (lf 8043618178033072422952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322848423588720623630) (lf 11007172644) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 140204578791643) (lf 76969169698828) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 113811198713999) (lf 1135007172595253302) (lf 137447141654578) (lf 113811198713999)) (node (lf 30239992635415) (lf 963865985822670894) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 10804936742) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 882783596853903374) (lf 3211535) (lf 3211535))) (node (node (lf 7969822190145161576584) (lf 9371927853336512643088) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058205) (lf 9372026955618059157562) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 141303619682414) (lf 8523604047) (lf 8523604047)) (node (lf 3473729) (lf 135250937036836) (lf 3473729) (lf 3473729))) (node (node (lf 855771900802187414) (lf 7822257242551085383708) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 116561924366468) (lf 88519813251080) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129856946257) (lf 74774172975112) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539321) (lf 909809593067388950) (lf 3539321) (lf 3539321)))) (node (node (node (lf 5033271307) (lf 837761900606865448) (lf 7382384678) (lf 5033271307)) (node (lf 12752126127) (lf 9297996777246626889772) (lf 12752126127) (lf 12752126127)) (node (lf 7583965201) (lf 1056878) (lf 7583965201) (lf 7583965201)) (node (lf 114852675792889672121417788) (lf 9002893890470824935436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907429036952849055752) (lf 1135017068199903304) (lf 1098989367538335818) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9371765743541136310324) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 141304022384678) (lf 5973286937) (lf 5973286937)) (node (lf 3522841) (lf 7748515294555805351950) (lf 3522841) (lf 3522841))) (node (node (lf 87421711769747) (lf 7822257240352062128152) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341855) (lf 9298140910026889052236) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 7453115184498247565320) (lf 1990819) (lf 1990819)) (node (lf 3293515) (lf 16375513138) (lf 3293515) (lf 3293515))) (node (node (lf 1315075283132653572) (lf 8855419025868775440412) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 14027399365) (lf 10805673996) (lf 14027399365) (lf 14027399365)) (node (lf 68727597867061) (lf 9002920909869565952008) (lf 68727597867061) (lf 68727597867061)) (node (lf 3441023) (lf 738675003834531866) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1089541) (lf 756694357796782104) (lf 882790196742488090) (lf 1089541)) (node (lf 1384489) (lf 7822257243650597011486) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 1157560353560641548) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826975031351) (lf 9076437672385918910476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 80999653353768227677749252) (lf 900815593925050414) (lf 1099008059235991590) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 7600878309163263246382) (lf 11879686289) (lf 11879686289)) (node (lf 133605092909203) (lf 1107974029086474262) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105473) (lf 135249460641806) (lf 2105473) (lf 2105473))) (node (node (lf 47830836371463) (lf 1144052854756982908) (lf 47830836371463) (lf 47830836371463)) (node (lf 8254873651) (lf 7896125297933001785398) (lf 8254873651) (lf 8254873651)) (node (lf 67626072694811) (lf 141300398407748) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326245) (lf 90170020102166) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 8855148809891132719132) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 9298140915524447191126) (lf 2105535) (lf 2105535)) (node (lf 1639378441600868428) (lf 9127215112) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3375457) (lf 137453047332946) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543626759) (lf 756694358065217564) (lf 90167335764004) (lf 1543626759)) (node (lf 1417261) (lf 8855364983772758523934) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 909815644944941070) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727731871803) (lf 693631310979350540) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7527046286980976582788) (lf 98966986227764) (lf 1062960569982206002) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 8855355985369596788782) (lf 134702591025317) (lf 134702591025317)) (node (lf 118761551708356) (lf 90162503909409) (lf 118761551708356) (lf 118761551708356)) (node (lf 3318163) (lf 7748326143371455447054) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 7822203192758487072784) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107771) (lf 8043708259921224646714) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 1157554860700041298) (lf 6241820749) (lf 6241820749)) (node (lf 3309875) (lf 129752707727386) (lf 3309875) (lf 3309875))) (node (node (lf 52228882915343) (lf 9371729701549977747484) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412128261) (lf 137449759055994) (lf 46734412128261) (lf 46734412128261)) (node (lf 1135039063399170220) (lf 738665108229881864) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3441009) (lf 738672804811276310) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92919001391241) (lf 837759151492251678) (lf 8707809048879858073636) (lf 92919001391241)) (node (lf 1062952877763625100) (lf 8855220876281263800364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448463) (lf 1318962) (lf 14027448463) (lf 14027448463)) (node (lf 9372081034555501134042) (lf 76973196230668) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 783713206245908618) (lf 927843788759089210) (lf 945863681269973060) (lf 783713206245908618)) (node (lf 93696104730989123407757334) (lf 9298140893534214635566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650899) (lf 111061479538726) (lf 16577650899) (lf 16577650899)) (node (lf 3440913) (lf 78072707858446) (lf 3440913) (lf 3440913))) (node (node (lf 32437673631771) (lf 9372080975723843518480) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 9372081006510169096264) (lf 16980091037) (lf 16980091037)) (node (lf 778329) (lf 141304022384750) (lf 778329) (lf 778329)) (node (lf 3178821) (lf 13556596774) (lf 3178821) (lf 3178821))) (node (node (lf 270367) (lf 9297996768450533867548) (lf 270367) (lf 270367)) (node (lf 1753294) (lf 945844441561317384) (lf 1753294) (lf 1753294)) (node (lf 16175177937) (lf 882780298319118344) (lf 16175177937) (lf 16175177937)) (node (lf 3277179) (lf 9076680872263355498518) (lf 3277179) (lf 3277179)))) (node (node (node (lf 221195) (lf 1134999476013858856) (lf 909834881834975270) (lf 221195)) (node (lf 12752117902) (lf 8855355984270085161004) (lf 12752117902) (lf 12752117902)) (node (lf 14027448465) (lf 16375619700) (lf 14027448465) (lf 14027448465)) (node (lf 139105067180221) (lf 945832894944395276) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 114908697059465) (lf 112161125761100) (lf 9224480033421971603530) (lf 114908697059465)) (node (lf 3825541145) (lf 7822338320538517733428) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 141300800766002) (lf 14564384969) (lf 14564384969)) (node (lf 3326235) (lf 9224254820455253835790) (lf 3326235) (lf 3326235))) (node (node (lf 120407060603027) (lf 9371864807339775852568) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325179) (lf 9372026965513663807564) (lf 17114325179) (lf 17114325179)) (node (lf 974887) (lf 78074452492296) (lf 974887) (lf 974887)) (node (lf 3490125) (lf 115461874925636) (lf 3490125) (lf 3490125))) (node (node (lf 95119098552453) (lf 9372026939125384740892) (lf 95119098552453) (lf 95119098552453)) (node (lf 50033081294923) (lf 725164211797442572) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104664576213) (lf 1062924286232985608) (lf 139104664576213) (lf 139104664576213)) (node (lf 734170311808974864) (lf 738675008666370074) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 2483134469) (lf 819744752580083736) (lf 945840591525789722) (lf 2483134469)) (node (lf 11879653541) (lf 837756400163045406) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 725162012908371982) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204310192311) (lf 9395552268) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112709673787531) (lf 963865988708352046) (lf 135247849963558) (lf 112709673787531)) (node (lf 16174686353) (lf 9297978763947629002798) (lf 16174686353) (lf 16174686353)) (node (lf 1089988771796639890) (lf 88521021112346) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1056881) (lf 675618011981463566) (lf 1056881) (lf 1056881))) (node (node (lf 10256777031044749778950) (lf 7600761199080276983824) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 138001394393243) (lf 9371900852629469298742) (lf 138001394393243) (lf 138001394393243)) (node (lf 120410684874907) (lf 1157560357318737988) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 111060741341206) (lf 3522857) (lf 3522857))) (node (node (lf 10478164998020239958042) (lf 6862945485923151052828) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105533) (lf 9372081014206750490710) (lf 2105533) (lf 2105533)) (node (lf 132507057873069) (lf 129751499767816) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490145) (lf 16375513198) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13745036271623) (lf 819744752848519196) (lf 882795691481907236) (lf 13745036271623)) (node (lf 7315234853) (lf 8855419026968287068190) (lf 7315234853) (lf 7315234853)) (node (lf 130305886822541) (lf 141296774529038) (lf 130305886822541) (lf 130305886822541)) (node (lf 1702429936633724986) (lf 693631315811188748) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 43433863553039) (lf 900819991971561526) (lf 1126010965704917042) (lf 43433863553039)) (node (lf 134152768102564) (lf 8043708253324154880046) (lf 134152768102564) (lf 134152768102564)) (node (lf 1761367) (lf 909817295487451172) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 738668407570071566) (lf 3449251) (lf 3449251))) (node (node (lf 963870386419851410) (lf 7527109330774125920272) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094009373) (lf 8043735281518988918842) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1157560358258262098) (lf 6241755165) (lf 6241755165)) (node (lf 3506487) (lf 11006165028) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614550798358) (lf 8043591149838238384156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463588810756) (lf 725157614459142152) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 69826572574799) (lf 738665113061720072) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539313) (lf 82466727837718) (lf 3539313) (lf 3539313)))) (node (node (node (lf 756688309946753156) (lf 981874339568369694) (lf 1098968476817408036) (lf 756688309946753156)) (node (lf 3288719375) (lf 7527082324569524437036) (lf 3288719375) (lf 3288719375)) (node (lf 5436465229) (lf 17248583748) (lf 5436465229) (lf 5436465229)) (node (lf 9298289549712696230074) (lf 882782497342373900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 927837191354310794) (lf 1080966176089964602) (lf 1098986069003452484) (lf 927837191354310794)) (node (lf 1107989974287310998) (lf 9372026949020989390894) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1108004270019068054) (lf 129753177489446) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211543) (lf 882783596854001678) (lf 3211543) (lf 3211543))) (node (node (lf 32437673615371) (lf 6862900447727854010392) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341807) (lf 9371873843126332932172) (lf 4228341807) (lf 4228341807)) (node (lf 1777873) (lf 1157562559563251828) (lf 1777873) (lf 1777873)) (node (lf 3293509) (lf 16375513126) (lf 3293509) (lf 3293509))) (node (node (lf 1319071) (lf 8043699236229295472668) (lf 1319071) (lf 1319071)) (node (lf 14564270277) (lf 74775448633352) (lf 14564270277) (lf 14564270277)) (node (lf 16846332147) (lf 1107960283043086344) (lf 16846332147) (lf 16846332147)) (node (lf 3391869) (lf 9224281846451064619030) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10403029131) (lf 837764099630121004) (lf 1126007667169984550) (lf 10403029131)) (node (lf 3288719377) (lf 8855364991469339918380) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 16778535034) (lf 16174948553) (lf 16174948553)) (node (lf 2089087) (lf 1107962482066833420) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252850312) (lf 1135020366734786638) (lf 1126015363751723090) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 7822347327737772490804) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 7382384673) (lf 14564270233) (lf 14564270233)) (node (lf 3473693) (lf 9002920913168100835342) (lf 3473693) (lf 3473693))) (node (node (lf 102815008776339) (lf 1143997876692516888) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819226783) (lf 9298140911126400680014) (lf 12819226783) (lf 12819226783)) (node (lf 1966248) (lf 639585917232857096) (lf 1966248) (lf 1966248)) (node (lf 3195219) (lf 135253084520516) (lf 3195219) (lf 3195219))) (node (node (lf 774711505958748292) (lf 6862963501421172195358) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1486237360290619402) (lf 88520081588236) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 138554908754100) (lf 9224479997138087886856) (lf 138554908754100) (lf 138554908754100)) (node (lf 774708755769425936) (lf 909811792090546202) (lf 774708755769425936) (lf 774708755769425936)))))))
set_option maxRecDepth 524288 in
private def p31457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c58f85ed09d214e431787c50d7a1e242574aef810e0052144c7b50d421a9459286a3165615945ed85910b1e29a458e8a4d05122c4c2238089014e02ac49e89c903ba0a2c2a0834315de1b5435e86fb034529363508b290ac20eac1d282fb149a25ae0a8896a85131a845948b1f09d21a8c59585ed0d4a2c945ed858f163a164453487b50d2e0ea41cf862f0f8e1afc36b828924562f9449e828b0c0a2bbc90f825885131a845948b1f09d21a8c59585ed0d2e18bc3e386bf0dae1a945928bdb0b1e2c742c88a690f6a15941448aef07e6111a577c089014e24f40ee8aee97b71ed41f68bda949b0be417d8a4d00ba25aa91cc5eb09790a26144828b149a016c49e4b138f6a1a843528b250d462cac1e18b1d0b1e0fcc5ed4b0f85162bbe23780ee8f6b2c3c3508b290d4a1a8c2b085af15de1ed427484ed163e2c4c1e184b6a46f14646935235851611bc2ea5233867a19c23dacaef0d4a1a8c58785af0b621a841d5839f24661ed44e480ab03591ed62c686a116521a9459286a316561a5c2b083ab074a15041a1867124621f7c1c582f905f61af4526896b0f6a05442ea805d08d62c4a919c6a116521a8c59585610bd617b425c8b1ea4630d0c2a0862f0ce248be3e2922d8fc21f7a915c56507560ea405381008f3f17b427485390c5e12b43cf87c495df2bbc91452278046489c1e052298d4a15fa913c7610e2e07ca912c7150ebf1e543af4aef8d4a1a8c58785b10d422ca459588d1074a48948d88aeea44b17842b852238d8a1bba587c5870d420e7c1cb8c81064a316418b8b0ea4430a242ea521f83ea15fa90ec6a50af9486e0ae8637196948666af83171a092bbe57792178bde31e290acd590ae6353a660cc11047a3302909c3ab073e06b2908c39f072e44f419352038bce480a907c07507f5483618b9160a417020c0ca520989161e0e00387830f621ac2903d1210f01481618b8b3ea4071a8c35086570a4244f2900c4d907ad47fe0838083002947f6289848883070dd40c181d0a3f70a540fa8228935747ec19b8333135547ee4d1834113ad47e634e84e50a8615728fbd1cd0e99472e8e581a2a3eb0e5c0e851f383c206a28f8c07f01611fa62ae87e90f3547262ae91c9095d47be2ae8687238a1e5a8f6c34f02ef07840bb81a8a3d70e343a687e98d7e1f1c31647dd8fd21fac3ee51e987420e4413651e780fe00520c8c4fb0971063e0c8800f031d30266038c09075947961e1844298a3314462783aca3c71d2c1c651e188e60f7c2b451df83ce08a28eec5dd0c45476e70f85771c5d47662bb8f7ea3af0b3c7b051d580fe02b28e9c5e30c4125fe34c869d12fd474618b82a6a39f1b143d151cd8d7e1f1a8e5c55d0df61f843cc51c98f321e7e3f087888eef1b0c3cf855c885f0d0429e8595048e10bc39687a10eed471e1748617071a465c3a491c58fd61fa28e1c4010a4d1b7e3e986dea38312248dfc16d0f021bc63e186f0a37b161c2da47698ed21b7a8ddc5870b6546e65fe8bfb075946de14a834d03ea093a666cccb199a0eb28dac1e3029e15841d6473d83460ad437e87c90e7946ce2f18570a36307d41a682baa35f161c2b84c5598a631541d651ad84ce41ba8d5c37106451dfe245877f0dbd46a637991a78f621c928a1c3fb228608ca0a7c1e3029d1da63e98768a34b005c00a51a387fa46863b58780a33f1e543ec519d8aea38aa8cdc7c30da11a2e34c854b0d151d0e3f58742a3331a942d5847b0532176a8cbc6990d1546563f086faa3271a7c2e99191871a1ee43dd874e8d67000c0b686f30d661db41ff518f8f021f563e187d4a31b1ecc3bcc7eb0ef11ea63e887a88dc31ec4370518b87560e5c0c08529020a073a8c4c3a9072e09ba8c3c3a9073e00bc0168258a30b15941d583a9014e03f289bc5e5226d460e8a783fe8d5b1ab4003518180f60ffc8a18234a2ff01cc1308234a2fb4534378472980fa2baa35dc6bb0e511ade39386b5800e1adc35a517b87fe450c89246cf8fa61b3a8bcc4d9027d45de01480148eff1f4c3bf476b8f861daa8b3c02303e51c8e01186af8e4607bc35787108e2f1aec38b513da27a459c35186a1073e0e5c1918658a2c71a943519162a2eb00b421c83cea2e71c3c3905171a2721df2895c007225607ca8b7c5ef0bda45b6152916ba2be12223c2c7950f0945a63d88782a2cf178c88c516587c215f28b1c4370b5d458624582a722bf1e143ca873695db35642558d1e95d700b400a4ae78d4a1a8c5738aeb0b1e2bb28aec561005e12f28adc2cf1931456616882a68e631cc4387c7d10e1d455e35183a5073e0ae42ff515585620a928a9c7b10e6945461fe914f800e1dac8a6c7c30d59452e03e80daa293185c571514780f60ff2899c02303dd296635286a3226629628a2d13b0779450e39391418f2a1dba89fc41d07f944f635186a10ad6162c893865b0a4e44dc88c513b8ece44e63e88756a26f1a8426b8620a26b0f0c22051338d4a1a8c2c9859515b9296652c858f14ad44c635286a115a62b642df83fea25f07c4896c00722571c3c3e886a6a25301f400a5127873e0e5c191512580ee08d2891c0770e4e08d2890c7c30e45447e6568d290a2a34e288ec56b2237136425151198aee15d46a951178b2616545d147198fa61c6288ac2631925444e03b82630469444669c826319b9) (ReplayFast.packedGroup 6 0x1a8c35086a5175a2eac1d2839f057a4942247d2530d421a940df897b12220e941cf9115249a493c00a9257057a1a9435186a10ac20e941cb873b05b617f414481131736123c53484dea4af1a9435186a11606495c35186a10d4a2eb490b8baaa4af17fc39dc6a50d4215841d283970bba178417184df0e7549561d2839f0585494e35283a9074a00ac01282290afd494690b8b02a49f1a8c35086a5175a0e7c1cb807d00fe0204617913d065214ac6228b4f0c6e2e92926d1150d421a940df897b07560e941cb80b903a6292408782db0511445664286a50d42462488a8adea4971a9435083a9072e02e4130826d15bd47de8fb838c8e83076c0a580ef0dd61f2436b473b9736044c14447038a322e920dfd249037e042c35286a10d462eb45d58697024a492c0948127020a040c52489f717360a2431384e50c220bbc1b38cb11a7e34240ac815722de2d3c31592110f9e0b5c3628740837f4934924810b01121a94350891107560e7c1cb801500fa01fc040873b23ea27dc524924f24a60a240978b9b0a9a49440df46c784ce339a0dfc6a30d421a945d683430a82076434b839f072e068437c87010d8e1b0c38187e5037e19b41b0863106522d3a929c6a30d421a945d683430a82076434b836724a6068437c87010d8e1b0c38187e5037e19b42a486310a562e92929c6a10d4a0e7c1cb925182ae0c8c5a7524f8d421a943518bad17560e941cf85eb0bde0af4581524d8ac20eac1d2802502a1492e1d5839f2492040c0d4473b87560e7c39d524987560e942b0814c984f1a94350856507560ea41cf8443081202140438405174a03f40d591f5170e254c4fb8a49017a056461352478f9a49163d086eca487021400a52418686068a919c5ef246548fe2ae80eb0d821e7291ec55d0db31bac3e4879a8d831b0436c523b8fd61c0a0c2c185002948e60a58b5f0345464e35186a10bba188431185ff097e0b14154848722be0a8a5bdc6a116f5456e03f91f496fb1a841d2839705b60b742ee8b7b89ba188253ec6a30ade17fa395c6a50d461a843958a7d17592dde289920c96e333f46a483a5072e2dc258ec10112a508060f3820095fb347c20e8d2e95771a8c3508baf0c222e7a53ec59315191cae35286a10e5528ce352858493cb34248ad8cec8e57163c2ca8a88837706ec55d86a10d4a2ddc3518b7d0e5616445928a7c92ef0e941cf82b892930fcc1e5472b957631aa36ec6c50db9183e1d481bb0d422aec3518b7d0d4a2ddc1cf825914fa164466041bba4521a940dd857c856b1a8c2b085ff0c0a178425b41bb8c1e02240f486a10d462df43528b77056a00f402d894903ba0a2c23780ef0daa1af439581bb15fa07d453e85910682091a0ddc6a1056a01744bb805b12922dec3518b7d0bde06ea15ac6a116f61a8c5be83a5073e0ad42f585ef057a2bf215ac60f005602240f486a116f61a8c5be856507560ea415a894901fe01f451989e5016a15041a181f515fa0bd439ec1d90e7928ce3078abb0d421a8c5be86a516ee028c53e859118d50ad6307802b07560e7c07082b503ea02dc058873b80fe06a215ac6a10ac20eac1d28afd163a06ee3508b7b09e20bd43518b7d067a1a945bb846f05160774307808903d21a5c1d58397056a1cec35e86d50dd21d2c0758147071a02e408581bb03a628ca5edc56507560ea402d81008c1f1a8435283ab073e06b44f2860f0afd2c760a889768c1f1a843078afd15761a8c5be86a516ee15941d583a903ea07e41118a7d02022c744a44b7196e23382307c6a116f60bd43518b7d067a0aa43528b770aca0eac1d483a5072e2f6c2ff85dd0afe088c08082dd12920a240ee828b08de183c6848ced0aea0b2c8c94bdb8d421a8c5be921716f52dc616e8b3585a20a2255dcabb166a1a8c35285b7243e2f6a55dc6a30d422dec5be8afd16e217bc6a786a107520e5c1378ce904c62aea5edc6a30d4a2f6c2db5225877a48940f74b718d4a1a8c2ff856b0b5d2d7e37d87e10dd12cd63508b7b0d462df459a85ef24722bf259ac6a30d4a16dc044858d0d422ddc34b856507520e5c2d785870b122cd44f280a312920774145846f0baa1ef436186db01d602e4139845b157602fc5af4b358d421a8c5be8697073e0e5c0ec8541068619c43f286c30e0206840a983290a562cd40ae8b708f731b043dc52398d460e9435285b704960e7c5f2c5eb05852f6e1d4839f049d2ca61d4839f165207ec012825896530ea41cf8015164a07d4031809d04a92c961d4839f04a12c760cb82370b22023405b8c1096271a942bf805d0af929a63508622949b041c00a47638f961eec3b1471f8d8a1c7a144c6a5051215f2508c6a3074a0e7c30283cf005e0ae23dac1f505850a2635086a5164a1a8c5958289163a163c3da8c6a9393040c00a496b803a0ef2144c7b5051231aa49ec08100290a26144803d0f6a1a843528b250d462cac2b285610b222934534922b127a2c4c2238089015627245ed8b1f12d648e4508496b851200f43508b290ac20eac1d284f112d5284635186a116560d0c2a086a5164a11bc14581dd16521a5c1d58a1097b71a8c3508b2b068615043528b2508de0a2c0ee8b290d2e0eac2f684e9142318bc3e287c70d7a1afc37d86d70f360684075855d02a606dc05c91f514212c4e35086a3165629345948697075e)) (q (ReplayFast.packedGroup 6 0x17408591b512f60bec27886a3175a1a5c2f6911501c9039e35086a500b2021c4888015094a1a8435283a9072e0e7c1d2805d021646d44bd8565075604cc080895300b203445d2851f002e11845aa8045177a2f6404784890c1e1df407386a917a61d5c1e044618ac20f1c25b40d18d4a1a84068805d021615145c3839707561524524845903a50d9612785b081a301640a9805d021604cc35286a10ac20eac1d2814d01a22fc202cc05d021604cc35286a107560e5c0e78a4900b22e940ac854917f20be4068c97b0d421a945d582fb09e21a8c5d683430a82076409986970aca0eac1d4819f0df61af437487990296157401e80e91639016662686a10d4a0e5c02e810b0756073c524839f036a055c5a780d117220164318832885f30174085924881a31a84352839700ba042c1d581cf1492055c5a780d10ac20e940c1c183030b05344bd41838d421a941cb805d02160eac0e78a4912221584088810f17360a2424684df0c3a15c2094c3430a8219b4917862a80b31a8c35086a5175a0d0c2a081d902662eac34b856507560ea42f684e90cda1f7c3f187e50d7a1afc36186e90f321e2c380855d095e4904212860f08022e1c232846112a62d540808bdb00b200f4528897b05f2052a073c6a50d4200a41e280e681a30e7c1cb858b0651017635186a10d4a2eb41a1854117561a5c1d2839f00ba1af43ef80d102521634919867117ca2c0a094c0d102661a9435083a9074a0e7c1cb8259151204a40c1823f2371060e09486a10d4a04cc1cf83a901a209641218a8882531a8435280d100ba1af43ef86a3175a0d0c2a08bab0d2e48cc3388b030bd64952068c05d0d7a1f7c35186a10d4a2eb41a1854117561a5c1d2839f01a216349198671160617ac15e40d181a2017435e87890d461a843528bad0a8204cc5d585650252111c1d783c3172217b427484ae825306ec09481bb02660ea41cf8c1104aa1caa094c1330d4a1a841d4839f012a095454441278dda1b0c3e6862e824b020c4e440d181a2088c51940d180ba1af437d86a30d421a945d6854103b204cc5d5856507560ea40808953024a17bc5819241011a2a240fa8a330d421a9402e86bd01ca03445c841258d4a1a8402e86bd01ca2e443ef86fb0d462eb41a185410d2e19c42c686a10d4a15941d483ab026604044a986a3175a15040ec9241011e183c22383c301cf2d5435086a50aca0ea41d581330202254c2b083a502a22f14022897a81cb1a84352856507520eac099810112a61f7c3c486fb0d462eb41a1854103b22eac34b85ed09d219c42c69241095e023c1d784470c1d034635086a50aca0ea41d581330202254c02e86bd0ee61bec3518bad068615040ec80d1075e0f0c0dd808f08d20684600842b02a644f41fa8c1b0a561c0a068c6a10d4a15941d483ab026604044a9805d0d7a1f7c3518bad0a822eac34b857f01a202340478a890c1e07d42238b030b1a48ca068c56107560e945fa8151096e12f408284d916fa04f202ec6a10d4a07645d586e900ba25ec27882fb028d01762b083ab074a053409986a10d4a15941d583a900ba254c080805700b2161202ec6a10d4a2eac0738b9b01ca2c0c09480d105f2017452840d18d421a940728b0301ce2e6c3a581d90d461a843528bad06861a5c3e28bab09ca04a41c687990ac20eac1d2839f02a201740688027058617ac31740d187560e942b0815101c21a843528bab09ca244434b839f00c6034400a8127057a17ac31540d18d421a945d584e50d462eb42a081d902661a5c0688a490a9a1574234860f07c6309a068c6a50d420eac095828906ba0d945a78adf01a2060a02ec3ab074a15840a8803d0d421a945d584e50f321b543518bad0a820764488869700ba014c5aa846d0aba47e4076854d174a02e45248125030a47d2073c6a10d4a1d2c3518bad068607645d58697025a04bc524828905de0d9c1c686a10d4a0394581856107560e940a880e70252254c02b8584825304cc35286a1050e0a0c52891b71511039e35286a100b201744a9828714a103963a587050dd21a8c35086a5175a0d0c0ec813317561a5c2b283ab07520bd491c897b0252155c27284ed17362d54924812d025e29241448367071a070c05c80fd12a6039c35286a10ac20e941c3828701ca29440e1805d149204b40a740e78d421a945d5812909da2d542728b9b0aae1ba491c897b05ea1d2c38286a3175a0d0c0ec81330d2e2fd4096812f14920a241b3838d03860a1c0738a5100ba2ef2094c6a10d4a2eac17a86a3175a17bc3e286970c5d049e35086a5175604a40938b9b0c220a2291cc2f503b213c40a3521183b6150492051dd83b648e28adc6a123b912ce35184b30bc217f2670c10323cd1cee1c681490e9a1bae3e486ea891f0ae415a41bf8e9a0e320d4c3ab00fa456a099c6a50d4224445d59253091e338400a810303522924098813305122e6c3138611196233b4684913d2422358418c8b4e83531a8435281bf12f61cec2f58bab05f613c434b81a9222b1af43e2862e83531a8c35086a5175a0e7c24792531222338400a8103075606a44fb83430a8206fc4bd873b0bd604140ed80890d2e1bec3ef81a10cda056431885291749338635286a30d420eac1d4839700fa01fc927826d23ea2b7c52480bb12a6027c04e81bb0b6e1cac9258ce08e77) (ReplayFast.packedGroup 6 0x27dc144861115a129c63518289161218cc5864a578c7218dc0274a5594722e0431a8b7e94731a8c3508b37167a18cc59d4a0b80f6450a49cc5bf127202f45054a3794ae16fc52a492d94d6268c047892c928b1a84540856507ea11143528a7114fe29542e08a7c8aaf0ea405c839704e60fd41cf83290a56155c4a28aa3166e099c51c494587ea14ac1d580b923ea112c51c8a1b01862aa22abc3f50a560eac05c91f50d461a844a28267089628dc5638ac5157e18d42ab4a89982a090c6a24a7d982a108c6a24a5194da18d45424a4d9836108c6a64a498b96170c02c4a39995a14646ab4945995a0c6c6ab4935926a25140618926946f1a943508a39146e1704503494b96de2db42c88a74813f06a435286a3158228dc5c280bb1296027c04e8b590b2a29fa377c1b1006e1b460648007229a1b422c2c14b07b616143774a33808a0a0c04687408bef17dc2b84a118d3e48824fcc29701f927de54e9149159d27d6241829f01fd276623c85688ba71a7c2e949c983c604b40e949b7890203f24cec2810ba126062fd8678835b07840d6497b868619ba4abd23b0dcd254e09783010f6d252627b84730ad1245e0ee808f0a7e068a3efc1d9067e02340d147c78d3614e42f9867082cf001c8be81668db30bec278855d0db2051a3dbc4f902991d5e2f18658809f1a8c350804f0ac21e2c25e8b95175e0e941cf875718f1131e263805c8f171a948b24789849e110c2db476587da15f23abc5f1057a2c1236dc4390daf020405745858eaa1d92142c53b23b901563de80538f421b6a028c28b08de03aa027c5eb0d461a845d786a50d2e0eac1cf8285009e487402881ad13f2014c4c082fb09e218bc3e387c90dae1edc02a8bdb0afd01560ec803d00b21a8c350869707520e7c4ab805f051611bc91a82230eae03ba029cb130509014614286a30d420144589898080a30224142803d0bd61a8c3508baf00b21a5c0ed82fb09e218bc3e387c90dae0144587895680a30a1490e86a500b615fa027c285007a17ac35186a1175e245c02c86a50d2e0eac1cf800b0052009415a81ad13f207640288b570b0a11ac2768053009e26044ab82fb051618bc3e387c90dae1edc0779235011a16345948a8c80a31a8c350839f075600940d689f903b2009c01e85eb175e016434b83a900aa01444c0895705f613c4145846f0c5e1f1c3e486d70f6e03bc91a8757811a163412c8a8c850b17ac35186a1175e1a5c1d58561074a05444c082850216049a307c3c5078e2842142d21d0d461a845d785eb07560e942b0815113020bec34b84f10c5e1f1c3e487b707c248a430783d11716016423182b50d461a8434b83a5073e0ae40fa8a8d050a174c2e1918915c9183e35086a307560e942b081511302183c3a5c5dd0c41183e35186a1074a0e5c16f860e8e5701fc526470d8bc2455a307c60f16551c0e2ee85708e03150492086bf0ce11bee26c813a8ddb0e941cf81e7057229f236ac0291291183e35186a11576183c5cf46c58bba464c25285fc824f076c17d84f1024e051a361c541068619c40cf86bf8fca1af63d087008d5307ec01782b48c1f044c64c42f985f227d44ec816313390be617c8a2302b22d2a256c4ad06360c54686455782c632d202ec6a30d420172263c6a30d4214ac29385870bce1962257c6c50e1912b665a8317194511868c885d485f305740ab8a44830b0c648b0413383ea0ad2072c6a101ca26da074c31b0465039635186a115ca2b6490d8ab080b31a9435083ab073e04cc02c81ad13ed03461f1806080bb161c32e405982661a84352856507560ea4068810112a601640dd808f17e1016635086a517560ea41cb839f074a017408580d1236a25ec2b283ab026604044a980590d462eb407280e90bda17bc5c88b0323ca2d545198045177a02343da8a8881d315940998059088a163435086a517560ea41cb839f074a017408580d1236a25ec17d84f10d462eb434b923081cb15940998059088611142c686a10d4a2eac1d48397073e0e9402e810b01a246d44bd82fb09e20eac08089530d462eb41a1854103b21a5c2b085eb096619c43ef86bd0f321f14315860709be2e6c26284c7181e2f64074855c81a31a84352803d01a22e4417c897b0d462eb42a0834301ca2eac2788460830732a42118bf881cf076407340e580b2017408586a50d4215841d583a5072e054c0e78a4902ae05645a78ba50a5619540c140d180b2017408586a30d421a945d683430a822eac34b83ab072e17b427480d102a6073c5248159174a14ac2938631090a19b43f186bf0f1612b2068c6a10d4a2eac3518bad00ba042c1a185410ac20eac1d2818480b3017408586a30d421a945d683430a822eac2b083ab074a01640a980e5007a03445c88185830a13a4230c1d905f6039e0a58b5f033d034607280590d4a1a840688ba50a3e021c02e856101ce12dc35286a1122245da073c51f0a46042c35286a1122215841d583a5072e002c8c5814d096e29244bd810f02220a245cd82df0c3a15c41f184070795039602c86a50d4203445d28523010e01740858133122215941d583a9074a0e7c1cb8101236a254c4bd80e523162924087811105122e6c16f861d0ae21624205840704aa2e1c06c81bb0e5602f461d40e58d4a1a8407280e71721039635086a517560ea41cb839f074a))) (q (q (ReplayFast.packedGroup 6 0x8dc1518735046149a614c85daa4cf4734317519f898a467a613c02b04460fb461342b78ed60ff2110c221056e0802932c02b22510ee61dc83d907aa473e25f91cea4c7088c1f68580a4c3121c92fc3d924bb12fc1ea525b88e2116a8bdd17b0ee1455e00e8db687e70fcc8ab523189b248041ea84732461496600e80330d59495e20e83c0a4ab096c11a5231a4620f52929c03324a31ab48e5876b1715493e153924da2a61ac205bc0b7001202ca925c5e7093e132c2b4524986f209ca920c6610cae0d2c33e523987ca0f4a91bc2d3054d48d6119873505490b961f183d485c30b941c882e0a2b30c548ac523387ca48c61f48568a4430f841e54c85990a0f0290ec7270ebe450490dc3bd17172e2c1fd4dab85a236aa8fdc02d079547e62f384a2a3eb03cc05651e5a2720ef28e7c4870f021df43b5913907f62e2c1dc4b95972a122a8e5cc850779471e15482a2a37311d42ed51b787fe46d68d08488a36306340f08568973f14545cf46d38da61c9a644c2d31911469e2528488a33f0b5401d8122a32315dc8c5c5731eb945f61eb83d508920f648a283faa2f71aec118517787ba0f4a32ec3e107a5196e32e856b0cb52ef610d8bbca2c715cc7e4515780520f328a6c4450791452600d8b90a28712fc651511d85a22d3a88ac70b071932a68e687ee99470f841ea4c9ba2e608c264cc0230036371a644c2b10545321689c800686030b74180813a987709841184c2781e2018a600c1210dc21ac25f2c6b50e6e0a8a190c31f06420eb2320c6410ae12f661ab81ac978b0c2411947c58f8a48b4336496b883a25aa04cc0e301312ef600d81ee975f0ffc5d6c4bf175711241eb4ba58a2a0f4c1ea8449097e2e7e1ff91a10fa52e6e28a87d3172b46848a34b9180661ad25c5c3d908920f4a5c4c03101c6006435686cb01312e1e1588b8585461cc639881f2927301ec49c4b83862a1d4a5c0c75b0f36166a59ec01f03dd2bae03f8aea96570c54152823305521cbe11b82028b2f198c2e6859684d709ac39786a68fc3079c3f04a33890e45c41e0499d83ce25ee2ef85709273145418a83ff054e1fae39c87708fc300ac67047d38a2a122a3e8d14107fd1f263dc87968f870da48e3458589de16123e0c1d923951eee2368a328f63172c49c41298d3604a236cc1db0db11c060ec87008e7b0cec39e47ad8d3648c2142c4eb05091b0e0ec86c28f3f1a6c3cf47a7810e2caa3d2c69f1339049e34e81268f471a6c4bd47a18d3a48ca3cac1d924811e4e17f82da8c5f1a74317462d8d3a18b20d0c1d90341067e0ec819e833b07640ce41a383b2068a343c6990d0d1a2634c86888c571a7431540ef83ba03ba075c1dd01d5175634f85d48297076c0a5414583b605120a3c1db028d05260ed81488cdb1a6c33646718d3619c2337c69b0cdd174634f85d08e8f1e843c9470b8f421c2a35cc7470d711ce63a387388def1d1c37b46e58e8e1b9237ac7950de91b8e3ca86e28d9b1e54366477b8f761dea3bac7bb0ee91cbe3dd872e8f331f243cc478d8f921e323c8c7e10f211dce3f087728e8b1f843a245798fd615e23cec7b10f811bce3d886f28f371f0c3d646cb8f861b2a364c7d30d9113ce3e884f28af31e942bc47998f4e15e22aec7a30ab91e5e3ce855c8f1f1e6c2ae47518f3215723a7c7970ab913ce3c784f2871b1d441c646a78e9e0e32003c6a7000d1ae635c80068d571aac00341c183ae07020dec1d7037903b60ee80ec8387075c0e14a118b162cf2235c46b14212606351898093f307944fc49b783ca26da36dc02d0db51ede0f187b68f8f0cf43e3405183ba01425bfc69f24692dbe18191fa96bf11e48f24b59860646c2080c1e5020103ee0f280fa81ff079407f40fd83ca03f20d3c1e1034d06ae0f081aa83a7077c0e941cf83be073a2edc6a50bb505460f18150829b078c0a64b578b12458a33ec6a30cf91a56350869483ff079c0ff49f5820a44720fec1e703f9080e0f38202839b077c0e641d183be0742349c6a10d251a4635086908d1f1a84347467b8d4619ea33cc6a30cf1254e0f289f48e9b078c4a9471d843a0e343a687c90e391d4e153873504651d261c6855d239e1d4a3a1c38d063a1d0c3a44b558e920e323aac38d0eaa1d4a5a7c2a7046a1cd68d3873484ef01f407880b084e309c41c982768ddf01c43774a559696339a3b7c63f233e1dba358c6b1000d1d5e35186a10ead28e651c8a5714a92ce602c86a50d462ce252ac6a30d42295259ccb390c6a2e125a5cd0305a2354a59ec6a30d42148c2f186568da71e543694ac78d461a845518ac7158a2a5c31a8ad195a233ba1d5c3ab0aca0ea407f802501f92cee25f82c50c4d2cae28f8412965317b456647d78f621f5a54ec4ad15392c761d5839703a2040c0e94b138d4a1a8c560859115891b1e13086c6961f2c3c91b8caa961f145c2898ca8960b14ac083852494e329c452b86a3051229c431a8b2096071a943518059174618d45a24ae580f214641ff4adf99ce340c1678c9295a334341678c9a95872e2456185c117052b3e25b85fc953301ec8bd49e5953232144f282d319a12afe31f918f09152aee52486a50d422ce42e08b3c953b1a943508aa315622ab45558a950c1a16fc6a94a9993ca0b4416a8c88951b2aac31a8adc93ef1a844fb8a8d0c1a182c54c4a8d8d42) (ReplayFast.packedGroup 6 0x149416284bf0eca33dc693920d0c6602ac2dc8adc929b24dc684831701561a942dc8aaa8fa31f4439349378d4224dc684831701562ac249bc05d074a0e5c5348b7b05b51d9602e8a690d42188425f82c5226e1a94351807b0eca34e467d8317169e1d4c1538a49046e1cdc2db9141082a0a223b2c07b0a264834681848b0f021dac1ff8a4922610fe654086a50d422b0a144c07b07f50176144805d0157171c2de805880bb017435085610156013c57183f9226e17743c5893687f301741fc80ab00ba1e2c3b249379a3612d4594476599aa0e941cb82dd166a33ca055c0ab0bc60a24313c575078b15cc67641258aea33b2055c05d05120e941cb80ab16fa2b5416e82db226e0f5c1ea80e5024a15d466a41258d461a942b585af0ade15941cf8397086e0f1422d8525024a0c9c5878aa9026718d456b40e58aea33ba055c05d0d4602ac31384dd09b204cc54f80e50f16348a313c05d0d4227dc31383f98f16347a099c05d05121a8c352856b0b5e137426c813102661a040728d1f086e34bc292851315ad04ce6778d6105a23432072c28900ba1a8c352856b0b5e1a043198d1f086e14942dc8ad28157017414486a30d4a15ac2d786a1015644dc2ee862701ca0fe456885b915ba2b6c319813315a633cc21b85248e8f100429243f99a0a32541678ce8826718cc8b78c91059e3372072c6a5153616fc94b8a9681571a944f283f880bb04cc1d786a50d4615ac2d885af0b1a1a842b0839f072e02ac1fa843b129a039431885e7096a017420084590cb646141918153035a13a45668acb13662b2449b853516ce151c3a3851a89d331e424bc4ab18cd017607285e7129a02ac09982890ad60e7c1cb805d0646194c043841280bb0ebc2b084b50eca0174291849709d22a8a24bc497095633ec18a8caa8ecb1a943508acd159616fc55e44979a0a0c5465740e595b2253435186a50ad616bc055843b02660ebc14485b10ade1a842b0839f072e0c949148b590eca07dc24b8607226e12d407283d70c3a13745638a8109d248642e2804f0bde2a4a274c6a50d42253c55840e5873e0e5c19286a30802101400a9213163a063c07284ad15522a3c5528aaf155a26b417a85f109d218cc09444978ade15ac2f48a7107aa0f4c24b87a494e30e7c1cb8325074a0b7454e8401080a0f4400a89f7020a35844f28a70953b0e7c1cb83250f4e2a7256cc39f0d461a942b585af015610ec2d883a9049d0266034809895ab187494d84d90bd1253605586a30d4a15ac2d7843b24521d944a64abb8ae634fa4a6cab705111d96042845901b62f6c1e944c780d22e22247c6a507520e943b28228826334fc3408d4281570ebc35186a50ad616bc2b284430b62029c05480a1129a15bc00a80ab05120e7c1cb84c70bc614941928131091e116c0e983d7031e18742568abb158e03944a7c5bf1555123e2b7801502621a948a592970d420e941cb82db0c4d04c6350856509ba189c1eb8131091d131e1d786a30d4a15ac2d78565088616c405380a9014225342b7801502660e7c1cb85e9129e040c19184c6929f1a8c352856b0b5e159422185b1014e02a4050894d0ac2137c94983d4929b15bc00a8565072e1cac24b8105039e0f5c247c0d708b504ce1d78133074a0e7c24747f1845248a2099c6a30d4a15ac09985b08f6732043408c7c8f4b101400a4133875e04ca1fcc5b9153504ce099922885131a8c352856b0b5e0a246948b571a2e10ec60a802107f2339c68184150f4a15dc6a947a5a26e178c2ee8d391aae353c25583c10ec21d7439c9169054e295c244428985120fe667382c50d422d2c56f84dd0c4d0a261fa858d0d4a4a6430391370bc6177469c8d570a4a340c6a7851315aa0a241fc836d0f4a18d48b791611742152c23787f1232d1e961b686070d4a1a8c5908ba30c3a11bc5cb87a50a961ecc8e2919687f31a840278ba70bde17b4172d16b05450a2694c91371a72178c6ab851307ea149435286a30ad616c42d786a10aca0fe44a782e505110fe635186a50ad616bc2d883f5253244dc69c85e31aae144c4a68d03082a18d4153873722824a5422483f8929b44dc2f185250d4615944a68b2105cb48ac053861d05ca110a56ac6a30d422b6456a8ad722df18d48b7529b874a0e5c16f52999aa615dc673529787a215f294ac3d325271a94351856b0b6216bc2b283a9074a48a43c583ed0886092c1144b3d847a1c3c59e4ab784ce098c61745578aae311251bc6a50d4228da3f8c7a50f721fc21b2c6a50d460ea41cf81e70ada0d92540ca490d4a1a8456d85bf15c529fe2c3899c94b716fc55b47898d4a1a8c2b283a9073e1e2251bca7f146e296a53fca490d4a1a8453f85c115014a462c480810876103a947c06d04612d9e145846f0bab1ef42ea494781121a945b386a316d615942db8a73011a16444a3810104463302946c02f07954a2e518815713c54a262f38521020e1282943c3d90b01447618a911ca50b48b48f15283a2424962940c41d07820ff42528501094149fe35b8232a4fb026c36586aca4f7088c1f6926303fe0f4c14c91b8a4f31ca422d5277820a3f4293ac375064549ce290810723f149c62249200981b303c60683aca4df1adc118526d85a20a8a8e7c4ab1ebd0ee61dc875b0ed60fec22491cf07ad49ae003913924ad080610081ff0552)) (q (ReplayFast.packedGroup 6 0x74c092816f039e020c0fc800d0ef20e941cf8685094a17b494484e91a3600bc16186f88d0b485c342477980ba1594222872908811a160998ba10d4a0e941cf8685058627042c789ba8d0b00ac017915d166a27722a7c125190105be0858397039e0e941cf816f020e05fc6a18d0d0d0a1b1415e854e8d0b34346a1810b0ac20e941cb82df09be358416984c51389153e2b084b91abe17b42f789bc83f304cc35286a1074a0e5c00a87cb0ade0b6c31189e510fa164446540b38a82042c1cb81cf02a6049405985ed0ef102ce0858397039e074c059805d0aca11145d085610a9e07e4342802f056a2cd425e8a5fa42e2bda342c1e700ba15942228083024a2e8400a91ff02fe293434285611abe12e44a3c5ef15ed07e62a7810b072e073c0e98083016601742b284450d4a251c90f81f8928f079c09286a5183605fc0c0801483f31a940c08ba10266108c0f3810b072e073c0e98083024a15841d483a5073e00548ff81ff02fe350c15e8d0d0d8a137c6b084c5128d06060fc857e82ff1a8c350818102fe196a2a7c10b072e073c059805d0aca11142a08153026604941d4839f04b2153c3bcc66d033f1f9435e819e8df331e4342c78b0569153e35283a5073e17ac2f782c30a9e298c2ca8af88a9f163c2c88a5e816715040cb810b072e073c0a98507024a02240d086f90dfe1af43bc86c10fca19b42f585ed0bde042c1cb81cf03a6020c099805d0d4a15941d2839f0d0a02cc220802d015a03341e983c3057a2d5c58040b381721a942b083a5073e02d4059802d0056033425e82c315fe2c042a784630b7e1142342c10b072e073c0e98083026604943528561074a0e7c3428a750f9600b401584bd05862bdc2c78b008f9701743e5801494eb042c1cb81cf14631a8c350818102fe24ee32d8c808d0b022405c86a50ac20e941cf80a71276041c34282bd09720144580493b8aca017422087290f97079c59246858ac20e941cf8107057a12e449d4683834201442e7c6c10dfd141e2b2805d026606ec13ac78b088104ce02e8c6a824b017409287cb026635243408b708267049402e91371a6e2e343628cfc824b1f2c2b2805d0f1611041d4863117420e5c0dd8681024a2bf489b852517fa144c1378789026504963e5856500ba1e2c22081bb0d0218c413a8a750a4a44dc09242758f96159402e878b088206ec34286830d4a15f45d086a30d2e0ea41cb85070a3218cc5ba8b790b82173c2df8ab916ba09d406a83d1017228c45b581d70382139454d4a7583761a941d4839716da17041378ab483772b640dd496b8d4a1a8c4a58a75150a163c541494b846e1a94351911712951f2e5d0878b0d4a15f41f6857f042e0f642b2805d08822b7c58c86a50d46353c68b8be119ce199420e801d006a25ac5ba8b790eb21b24026804b0aee0bec278846f051618b42e987b90f952c665be915b2531299e59a8b19163616445334b8d9742017469b85130c6214943c58d150d461a842b08d47096a12ac5c78b8d0c6a1e2459f4c09805e07fa362c6a30d892ff602e8d37083a344a5edc31b04692b1616782a295831a943518ac50fe2163c5604add80ba2b725d3c05d1a92090c60b4ba589ba0b725d0cba119b12e8e5a4815713e52e862ba8d28972f146418d8a98953f017454f8d4c971329e45b94b578b2229824a5c6a50d46252a5a5c2430fe12cd61d483a5073e0e5c59a84231812107459ac05d1a2a107c6084b338aca0ea41cb845b04e628da13bc02504ed2ca638781f0964306ec35285b914ed29e63518b790b2229e258ec51509112c4e3b58b0f80f20ffa581c02307792b8e8a982a295bf01746a24add9a9208fc66441858a2e061256dc25b01bd2b6602c858f009d2b5e043851f08212b5636980c895a72864507811312bd288e3198a2295a3020421c840e959b164c2c88b328d8f15941d4839704e6116c3638acb81562c4a363c4150d8e1fc24a2c05d07520e7c12a89451626090c1338c1495930ea41cf805d04aa112c544892f017e294a563cd53226e34e2561c07917492af620a86d5153d2ade02e83a9074a0e7c1cb8d4d047e3332556ccc1047e090c5fe4aab873e01f404181aa954b06b40c54aa38d461a841cf85272356196a54fcd33083a348a54ec6811a9d2a6e257855c9527008c1e04a8f80464892546d171090d2a062748d1b092f125c62f4a7188b60f4a3f8c07b0fe12846011914493671ce48aa47f1a2f60fea3c4c39f072e0c923b2c3bd22760a223abc39f072e1d5c5088322878b1adc11a43658362032202ed18900b9039622c827280bb03942c4805d0d4a1a8c2b885af08760d920c4c7d70c7d03961d483a501ca1fc435086a300ba1d942c386590cae0f1429381870f1603943c4807f13661a942b28025031216bc2d880a701ae116c55b889b14d3229c2df88a2878b1d942c389b3226e480c1e241898312479a3b2c765190103964d9876500ba079c2b8858701c926ce3b2878b00ba1a8c3508d291aae345c2c38659061226cc66289f783ce15c24d9c07b136627dc11b87238e4608ca4fbc6a50d4616c24d9c21724511d963b28c70929f1a943518a8c82671a8c58185c102662aa21d5c565075203f41d591e6929b48b43a8493796fe015402841338b8204ca3b2c631073e0e5c192805d0d4a1a8c3508573126e253489b8a690c42) (q (ReplayFast.packedGroup 6 0x141c24b460f8b7e17043f8450780f62e8224bc09f0d4a2dcc09981bb092e16e468b44978266027c3528b73092206ec2dc857d02661a945b986a316f216441ec8497003a0fb45f0449797421a8c350921d077a1d6c3b583fd0a022f1432d4491813e04cc092805d0d4a15943c5844103762dcc2dc8d56865301742b282750651123e2b29278878f004400981748653027c099805d0d4a0ea41cf8b7304a229e20fcc05d07520e7c6a981f9005609545d38b2083f301741d4839f04a22b7459040b3a3222bf204fc09f0a0e042c092805d0aca15841d2839703f202cc1e38441091e17742ef84df05be358454f8328891f1a8c2b08ace878f1a8c2b083a5073e00bc30782b907aa17fc2ee84de81670f1c04f81f9091e0034005800901661a842f186230ae22a8c2488685031a19540c5449182662e840b781f918f2158425a856500ba110435183a5073e0af424b894716c9123e092805d0d4615942b083a5073e357c6a1878b088212d46918a9f09562d942f782bd15ed0f1e3c58397074a042c16f81f90166141c099805d0aca11041e3860915f90f1e2b084b50216137c1948d3f15da28a45b0811916290ca6305860d162d07e61cb83a5021644dc16f809f02662e8402e86a50d4615944f281f909661c34220802b0d52299a0fcc10b226e27941cb83a505be027c0998ba100ba15941cf82bd03f200ac017915d088a2cd458a8ae70be231e20fcc6a5091e15fa0c8c00b0ac20f5424f83c7097905d635186a1074a0e5c0fc80150ade0b6c467862313c9027e0858507016605d404f819106521a841d28397232231f42f182db0c450ca60928ba10d4201ec2488789160a063c65a83291a861b1437c8b3b024a350c2488b0517421be425f83d7089224e468646f99742145403d8133024a15941d4848b173e2e6c3c08449082a2af489080af129603fc56d82308d8b04946a18ba10ac2137c6b083d70c1611245cf43298f12049489b8d610c1a0ca2248c1f90df10ca689b8ba1024a01ec09986a50d460e941cb8107095a0b7c6868b0d161616443a941fb93be28ac0ab8b2e8323042c0ba809f00ba159422281fb016606445828789031e0ca20c8c3a9073e017412a810b02ea027c2b2844503f602cc09283a50922064446589a5155a177c15e8202832301742b2844502662e842118b35181e30141e783cb232206443628c16934b042c0ba809f00ba159422281fb016612441d4839f04aa04943518561074a232c5568203057a17f43c584b6919715841d2810b029a1a8c1cf89a514f628044b282fb09e2044453984df0c0e04a42f585ed0bde12e415e8a60892305dc248855683f707e40fd449187520e7c02e82550aca11140998ba1072e124419183cf166a278462645578d461a841cf83970aad05de08385210319027e008800f0a0e02cc0ba809f119624ec04183ab02ee25161d4839f00ba09540998565072e116c139894517da30fc1218b32928b01742b2844502662e84564894482ef0ea41cf805d04aa1594222813317420e5c2118bed08b609cc4a2817714f924ee1d4839f00ba09542b2844502661a8c35091270cb6149c49d89c313c31a9435189c513c22b3459849e18d4a1a8c9458591145a055c4f049c594d626940ab8a00927744dc49d49c382662e842118bf09197232c194c125183601745d08a4d0a5632d42b2844502660ea41cf839704aa0ca44b582431382058c53549c1930a280c0ae89fe82f7179c4de409f80fa01fc0bd89c1013e26ea4e0c17b0d461a841cf8397090a26f629385578646196a0bdc56508b604942ab8ba0813f01fc89e809e82f31234293409f80fa0ea41cb82730aca116c2838133174205e411b85c5185e027c2e08ac082f30ea41cb82730aca116c099805d146e05e413a817682f30ea41cb82730aca116c565813282eb0e7c2a7817502f205ec8f94177949229640bb41798d461a841cf865b02f247ca4ddd191158d05de3528a4914b505d62a786a30d4205dc32d89a902ea00524d4c6a30d4215b42b7865682eb0e7c0ba91f2927718246584177873e24bc0bb8014925f1a8c350839f072e15b42b7865902fa0c8a465c133024a2e8402e856507520e7c03f808304aa111407e8a4d183631143e5c243140224bc05e80bb0fe11be609286a30df102ce08586a30d420e5c0e780b302e205cc32d854e8df300543e581e7156e2232342c39f005a06b2059c78b016513a62b6856f0cae061c32c418181e20182059c0b302160e5c0e781d30106049402e85650882060451881fb80ba1a8c00a87cb03ce223405a8aac8303159402e844101661a9435181fb09d21a140c08afa8d0b1a8c2b082a9056a31e425e85f116c913a635183a9074a0e7c1cb8c5112ee0ad457d8c59056231e20fdc133174205be20e8c5e8167042c1cb81cf03a6020c099812500ba1a94059833d06820d0c0b784e903f21a14006877903f6461c4d2858f135107ee0928ba100ba0ea41cf86f9153e26944dd81fb04a11be635183a5073e177c2ff82b900561aa459a89a48167042c1cb81cf03a6020c0928ba10d4615841d2839f016605bc0fc800d0ef213a4342854f0bbe17fc2fe878b096e44dc16f82b900562cd44f289c28d0b042c1cb81cf024a1a8c350817102e624ea274c10b072e073c35186a10a9e13a40b881730cb513a62a7810b072e) (ReplayFast.packedGroup 6 0x3204055804f01a602cc90c8c810156013c06980b300ba199418b8cfc81a701740a18d44816702ac35083a9072e02cc1378ce904c62ac2059c6a101562d4c02780d3090a15842f684b9168502ae098839f072e0c94640809d075204d405585c50166039459c41358b7204c61cf839700b204c419285dd01a61214640805d0d4a1a8c2b08d451a9e340c33283170afe04d45a0878b096904d63518b511a9e027402e84a5095617c468b8af522ea2d645448a6e82631ecc94c40d380b2320402e814f01a617842f28135026235143408d48826b2a746ac4131829e016406985e5190204d418b8665026104d609a8d0282630e7c1cb805901a60c942f2814f0d4a1a8c1d483a5169a09bc16e8aaf161a170452a40d3829e320402e8059073e0e5c69b8d390262177469d832519f60c5c069414f80b2320402e804f029e17742f28d3b0cca34da0a7c14f157634e20a7c05d16e201642f0804f1902199490a41438cca353a09ac6811a1104c60988d3882672e8c521412582b2275a02cc05d18d60164638409fa43e094202ccc8100ba1a9435183a9073e0e5c04f8a5700b215c40f38251064a21fc46f859111c50166640809f0a0202741cf8397024a18cc02c81bb08060c942dd8a38824b320404f8a570d4a1a8c1cf8397024a0c945a641258b72013a04fcc81013e19940278681073e0e5c19286a101a60c5c68486210d4a16e42e292971671034e332804f0d4a1a8c2dc8b4c813f1a8404f86210c4d027e31384bf19021a8431182c5013e341490691371a75027e3508623073e0e5c19286a307520e942fe84a504de44dc16d8137026a027c0698529095a2aa2069c09d0ac20e7c043818b035a1bb457584b68167253c02c409fa26e098c888919319a102762a78133013e04940699137013a02cc04f812501a644dc8c881f8813b027c09280d30bce04cc0dd809d174201743529187005a155c01784b3155a064426c8bf5084606a2092c05d0aca1114016844081a7027c069802d0ac212dc0158133174225dc15a8a8102de1a8c5b28a5f16c5034e04f805d0d4a0ea41cf80d304b207dc2bf40d3938604cc5f8824302661a9453b81bb01a604cc0dd8ba10d4a06a494c40d3813a2e842f18b7b0c1e324a04fc133174201741d4839f024a050c04f81e7002215bc4d4825116f624bc05a8aad1106108c0bf409f8286049404f8133174201741d483a5073e0e5c00a814f00fa020c12a817b0846060c59a86d501a6149c606851512d5034e2b083a509b248040698151027505ee04f8015029e020c0bd857107520e7c02e807d04aa2aac0998143037604945d086a504ea48044fa80d30caa27845fc8cad048606a213ac125013e00540a7808302f62dec1d4839f00ba01f412a8133028606ec5d086a50a4e25ac88f81a9048605fa0d4c60f14ed05ee35186a1073e0e5c0bd417fa322305a0bac243251d053e04f8125029e0ea41cb827302662e8402e839f19c20eac12a89450846296453e826717d9053e092856508b648041cb86a30d420e7c4de41438aca017413a4125813e02740998ba1078e324c0a181250ef212446104143813a04cc5d0841d0f16322a092c09d013e05d46498ba10aca0ea41cb812500fa308422d82730896099c5594125826606ec1cb809f078e05d409281cf00ba1a941d4839f04aa06ac49d8b88824b02740998ba100ba15941d4839f072e01fc041844517ea09540e983ab1842108c3e5409f813e0274624409f8d461a841cf8397020a040c4de409d826604945d0805d0d4a1a8c34b856107520e941cf810b013e0ca456c841908420e1c2a78143173a2ea4489859315160954128802b029e292c0eb809d02ea141c39584df029a181c34286a909d62e4c62c8c67232612e204ec09f02861a8c0a78a4b07520e7c02e813306521a945d48593151609541cb807d013a125c1398955187e02ec570414f8216153c351809f02860ea41cf805d02660ca43528ba90b262a2c12a825100560e5c0e781a902fe05d20a1c1330652027c02e86a507520e7c2c78595150e0944931810b013e0e1c35283290266163c5cc83a9073e01742ca8a8704a22e8420e84150ac20e941cb814f0d0a050c5e98be1251a0f4413783f88287076c085809f0d4a0ca4099858f1742108420c8ad9024a1a5c0a1848f148e043c3548b230c0e4a6a247c10b0a9e027c35283290266163c1d4839f00ba16545438255121e2e8420e848f18bd1aa62a9836f23dd1a1635286a312f2163c4be438782660ca456c83870c2e181c04f810b0d460e941cb86850b1e0b7c593468582660ca456c83870c2e181c04f810b0d4a0e941cb82e316450e1e25f8329026604941c384c10d0a44dc3c58afc8d0b350c3428d3e870f049425f86a907ae04cc1948ad90a962e8421084230832027c35186970aca1ddc3cb87f30d821a1c1c3836f06da116c05c80eb0d8a163c57080cf12a91b163528a47019a2542354cbb517661a1635091d28aaf12144dd43298aca017413a83288a0f1a8c350839f072e26f424a8556892f027c2b283a9072e116c13983f88923112c363448f872e074c0e7817f0e510ca604f81330d4a06ec5b9832916b616fc6384329813e042c2b083a5092e1b540a7897506524a3409986a516e629e41d4839f00ba124412a81e7072e123c1e88b69022228bc0bf81ce892f))))) (q (q (q (ReplayFast.packedGroup 6 0xe5434a86930c0e257c3e2853313ae190c2fb47c5813e256c0f281e102b22474237854903aa1fa22fbc1e110820e74299852f13ae273c2fb867c82ff078404f815906d61fcc4d6409f813e159c1d3817f0bb62d12363c7c50c5d05fe0f1809f12e62d1c27882fb02fe07844e881e51286077c50d81d5073a0e9c145846f0cd22e8c33d867d0d8e06e419d833f03322bcc53687410086293c0fa82508d8f23740ef8a1b03c20dbc52882f8837306e4237828b0e920e340cd8053248a01440d8814683730a2c0dc4669851613c417d83430cd206e60dc81b50d8d19a61a1854108de0a2c27882fb0e9206cc36c417f813e23740ef8a1b13aa07841ce86990d362edc17c8ba30c8605fa0add24509de27c204fc1df12c6027c0ab815b09e2290217bc2f70cd1056e0ef809f02ae258c0ad82fb1481056e04f815703be056c1af8a090fe70e9c1ca826e8777294433e415b813e055c0f281df1252159c1d3815b05160eea0adc1d5013e055c3f98335037e1bac4b1815b029527c6022814a8fe7077c34e8a4082b7077c04f81570ace0e9c0ad869f0777176c51f415b813e077c0ab896303ca24a401f815b00821ae43b08045144a217c19a89d50ac607540f08567071a1af448b81fb0fe628ec1dd83c31a4211042c5857112f6179c25a47f3922e07940ef85670a761f7c0d18089098e111460e86c5810a1fca334c043050e1b140a5409f83c219a44f9896313e20bec278809e937f1824343409f83c227c434e839d0cfa17ac0ef899506c2079449081d50ace0e9c31785db0f9e27bc145875506660cc44d3809f137d29461ca86430e061a52334c1df03c226541b081e51242258c2b3833713e20bec278866914a2198c32d84f105f61a6c0ea83950eaa1f3c31686070d2919a60f081df13aa0e546a58a630d220be40ef81e1132a154c34d81e51242075453389ef051611bc3aa87490f9e19a43174a678ace0e9c2ed4a638d3607840f2892103aa159c303862d0f9e1d54528c2830516269c93489ee93ab0e54318869314a1257e0ef81e1143e05644ea412583be0784092495b83be07840f1895b02b2257a52dc9f102ae290252bc1570a82290a4b1c1df03c2078c4b1815712b91fa634e82fb09e21fa2528c39d0c6219ec0f281df03c2159c17c8a5714aa250c52d8a6305060a2c52892691689298e0f089d1073a18c433d8b490686077c50d855306de1a640ea8a610eaa1fd48cb8609168d29860f1897305f62d1a52dc1df03c2296c17c4a5f8d821a9a52dc39d0c6219ec52b8a550ace0e9c2ed85b91689296608782ed222a070a52bc1df03c218e431a813294ab077c0f08633024b04945104a4d84c64472525c595016529261e983d707b212fc2b44a3994723d32523cb130f0128e62558f4283df08f40f741d980e630ea04bc1d903ba01b404b4a37826e073a518c297020128be03886b88e6308fc3988232945b01dc35c4a2987aa11cc1eb4a03a2e607ca4ffc355051a093a4fac5e30b0e19824f2cad50469278634b8517237d276620884710825270e03d926a937b161c2ef86730cbd26ee2f089f69353094c44147a7820e1e9c28f856b094526962c5924093030f7c1e6497d88e2179c8fc82c1094125e626b83d692ef0094894494f8912463c31e46a5929e1a924bac1e503c20e742b383a7088202dc4a8825092d7002c057495584de035a4a8c1e503c200ac057494f80ce232c0398c1c92970e9c1ca827292930e8c0ef839503c604e45d2813a928f137c1eb4945873a0e54192493b898a4582497c003092d243e48780691839243e5f5806917dd232e0f281df0fe7116406c47cb9872147c61147b38aee336a3c5c21b151d1e261d1839d074e0e54606851f17ed1de63bc8073186d1cc6001873105491de603a8c1c8eaf15d461e470d820e05dc19046fb83be078c08286fa8df301ec03b8ca68ddb01ec0368c0a8dab085c2c146c7828e1b1637581be8d53154c1b781c08d4b01ec63046a3868619b2256c47709591a86015824b04051a5e28b848a8d0b0fb41e9425799ae0b54646425384a60e6c12b465580ca017c27b84810165189e145846f0ba5187e1bf86948837105c20d878e8c1f0bec31545bb8a2e12222cac4fb09ea0f522b4c4870acb45c41df440386fa100a2b0c3511301155e1a780ac8a9f021422c840e8a0f162c8d944b387060742256c291019e03f224bc4ab0659124632d86610bbe19f2247c3d307f20f5a210c203060607fa20cc5130759100e30f869487f313dc09843c788960ffa1d6c3ff0757468424543a98eb61dac90743a5869205f48f9439f87be02ca1cbc37b026e074a1c3c295068e02aa196c32907810cae03986b8865345c42444321864a062a160c4f501650afe28e8410856b1074144427589ea123426f425986ba0ba48f141f98a8248b48ca866f063606820ddc2f50bde18aa0d4c37d0c3e1a420c8c29f0201060e27b84ff027905fe4bd867c82f713741eb416f887e47ea027c04f246505460279230829f013c8d84143809e492a09ac04f064104c602789d881cb013c4a440d3809e4782059c04f0ad102ae02783ac813b0c5c18d8f2e80bb0cac1c7832c80b30b041cc82be809f016404e804f0b161d5c88c8cec80b30274027858b0eae44642b98ce6809f016402785dd2532016402785dd0c4d013e1cf8397064a) (ReplayFast.packedGroup 6 0x17442bd8982837302e40ef844500a2055c42f809f03c2159c1ca844d146a116c2c483d1147a152c17c86930d2a178c3cb865e83370754028833523c605543aa87e70d4e1b040f281df088a055c494809f0b1a07841ca819b01d61554046808f138207ec2d681330cde18c41dd415583ca077c222805102ae24a419a809f0b1a0784234846f03f6260c2d385ab0266270404681f880a3111404f81e503be07540f081e3143625cc4a1815500a229843f4869d09e20b0c4de850f05f20dbc0dc82471689066e35387490d82066c07542c383c625cc3f484f10d3a29840aa81e51286077c50d88dd088a027c0ea81e1073a0b0c5a2866903722d241b786790f2e0be2161c1df14362374222809f03c20e54161836f05f212d63498695085b178c8d742c383c625cc3f484f114c201440aa81e51286027c0ea82478d3a16343d6862f16921f3c2d48755050629b2028c1e312e601440f6c2fb0fd101460f1897300a2066627887e880a3027c1ce85eb03322d2433c858703ca250c0288a6d03c625cc46e84450ac6077c0f087bb165a07b429f853b03f62cfc1e184b503eb179c2b841ed83ca250c0f1897300a229b4141815503be286c22281d50fbe1bf435e86eb028e06cc3f4869d071906663f485ed167e17bc57981e312e60bec0cc81e512860144536808d050617ac0aa809f0b1a158c1d1839d058612f40f483c3048e2cb40ad872c83332cbc3f481e5128611a40288a6d011a0a0c2f5856307460e742f785ed15e62cfc16184bd03d20ebc21740518bd607944a183a3073a01440998199050e293c3f485ef0f6a2bca0ccc051026615040f2894303be286c04f858d0ace07b45a285ab165e11a404781f50d821dd4075842d017202f40cc41f583ca250c04f8051026607b45a285ab165e055437f891683db1a6c0f2894303c625cc0ef8a1b088a075433487e880a305540f28943013e16a42d68b45165e023c29f80510dfe068a028c1e5128611bc145809f0b1a159c36087750f72014421685d10172112c0ccc3f508b62cda0aac44503be286c0aa81e51286078c4b9809f07120cfc0cc833b068629b45798b490b522d140fa804303da293c2f58b5883eb07944a1846f013e163407780530ba907b6536809f0b462bcc0f2894303c625cc46e8043008200fc52786b503ea1c540f685710bf2331a338c67108d22532230c28b08de11824c4c1e103ca24844e88445013e0a0c14589a70b52260a4c3c5a714a91f2623787c916fd260e0ef81e113de055c51f47f597d22f9c3408bdc8fd311143f48b46826711140ef81e102651fa60ef81e114b51f1618a82d111791ef604084108f2f161c320478f806e460a344c5e509ae128a33dc28b0ba1186e35f81a08bf71624040843b082117de04689cc82ff05fc11845cf83ca078c111805e8b73173c077459183ca078c068458f8d6e4a3a2a1c22303fd143e1ca869287570eac1fe450d8896099c3f8449185f613c48f5409f813e11160ef81e1031e312a1ddc693037706ec31b8635148906ee5118a1a82ff096c06b409f8776078404f817f02c607940ef815d1232299c4cb846f05161a7c0f18959073a124433e899b0a660cdc0dd82f906c614340ef81e303c225640ea874905f626620ddc1e1013e05fc0b181df02ba06ec4c4839d0cfa266c19b85330776079448c8a67132e11bc145869f03c625644ea81d50ace0e9c1ca86950d26150c2f1865f0ea21e5c2c5922d0d8219bc2c78591131a27042228251011207d40778043130506ee0bf81df013e058c0ae81e1073a19f44cd85330776079448c8a67132e11bc34f81d5072a143c34a86070a861e3c8e681bb1331150e0f081df03c614344ac450f813e05fc0b181df03c205741ce867d14ce265c4ea82f90cb616e46aa44918776078404f817f02c607940ef815d1232299c4cb846f0d3e078c4ac89d503aa17ac248899b0a660cdc33687e50eee14362788998892317ac1dd81e1013e05fc0b181e503be057448c8a67132e11bc34f81e312b2075424885fb1332264417d84f10a5e499c3c74491873a19ec1dd81e1013e05fc0b181e503be057448c8a67132e0a2c34f81e312b227540ea8567074e0e544c4833105e6143417c849106c6162c1c6875500a61fd434485c1130e09cc05c80510112111412a898d01222702286c1e103be0e7433d85df106a190c2b843bb813e05fc0b181e103be057441a83950a86151c287850d132617dc17c417f83ca077c2b383a702fe24941dd846f0bb628721ddc567074e176c04f895b12be13c40ea81df03c205fc4c585350776186c17c85470eee1ef40f28925143a16e4313461b813e256c4af81df03c205fc4c5853503aa0e5430d86950c0e1fa2335d2230295186e04f81df02fe150c287850d1432077c42b83950bef1a54349861b0bee162c2b845f789ae34921ddc1df02fe215c4ea81e1073a1a6434d8bb705f20eec510417f813e257c0f0809f02b2299c2a481df0bee0be434c839d02fe19f42f5867b0922162c4ad82fb09e207940f0891d13a611bc0ea85670afa18bc3e687770a6214bc4e69135139d05fe0f281e1013e056448e8a6713a611bc14581df0bee0be434c817f0a92256c4ea81d5024a196c2998d4b12be0bec27887490eee19ac3e6862e8bef078404f81590ace0e9c2fb85db13a517de04f815903c2)) (q (ReplayFast.packedGroup 6 0x285402081250b56270419f808d23b904960ef81e5124a075450e846f03f501060ef8a1303ca2494278869d008607e44fd403f813e014c4de844500a2256c0f281df03c224744c58161024a0114020803f13960554298852f0a1227348e581b9139d0556028844503be07844c581e5123a256c04f8053137a143c17c836f0a9217ac09982fb09e21a740ea815503da1f343e787770eaa11a423789cd13a616ac2d389aa83db13c40dbc6090c1d05560f081e5123a1114028895b024a01144e58043133e0a2c2bd89d2824b077c0f08445013e014c4de850f05f201444c5854903ca24742f5813312b60bec278869d0b1a07540aa81ed13a606dc1c48283134616ac2d489cd0ce204920dbc1e103aa256c0f2891d03be262c2a481ed13a60dbc0db84690586261c4e641ed851611bc0db4155888a027c02989bd00a2142463f405383c2014422281ed02b205844ad809f073a0c3429985310a5e141409289cd139e19e42d08313013e111402881ed02b207840f2891d02aa274c2c68053017202ec4a589ac862707844e6884103ca24740228041007e272c8e585710786179c688405383ca078448e846f051603b40298b66861b07940f08051088a07b40ac891d02aa274c2a4813312b613c434e809f0b1a07543e4415583c2014422281ed02b21524099895b09e21a7404f81df03aa0e54189830d133e0e2c2ae87770dba1f941dd89a306c227342d3838d02aa04921ddc31303c216341d1839d0b5204943d087b513710d860f281e1123a0a0c04880ef008a0d821c6c3130b1a07842d585a7135619bc092438b80a211140f6815903c20c344cf81e5123a11b41b0c57b13950c3604f844500a2056418981e503c224742a4813312b60bec278869d03be07541ca830d08d227342d3812506c20556318863302a90d860ac81e103ca24740ea895b0a920c4c1868469139a169c09285ab1356010c143858d058619bc0d987e30dd60522189c1e10a6614c409285a713990c360218287036f06dc2ae86dd01d90b0e0f281e1123a16340ea855908d227342d585a7135604943aa87e70cdd07b6099844500a2256c17d809f0ac607940ef81e1124a262c0f689fb00860c4c17c830d058611a42378a15143a16ac2d389c10cb60cfc0468c19050a10fc25e8a168627077c0f689fb03ca24940998051088a027c1ca831308d211bc50a8a1d0d2a1a4c2ce85a703310c4e4ad81df03ca249402181e1131614d442b82fb09e21a742c681d5073a19ac3f3855d0a221e8c09287970cf107b602881df03c2262c29a81e5124a04cc222895b05f613c434e809f0b1a07540f682f90a8e091c0fc8a12861b111402881df03c20be41618547131614d4099895b09e21a7404f858d0ac60e8c0ea839d072a078c3bb87e50f46049433c858713ea19842f386d902160b7c26f8ad285870e74318867914a907e60ef81e5124a07542bd81f8848f011423681fb8cd615720f6c1df10ae07b404f41f98f9228720f6c395096904ce028844503be04cc0ac815d143d04ce0288133088906fe26e83d483371bac0a5415b80423212099c1df03c2257c0b1899880a31fa4028819b088a07844e881e512420a2c4c181bf050e26841c581df132a078c4ae839509e204cc0a4810b021e1e4c4e3413380a2066c4c4813303c207944908283134e027c22289d10516260c2d589df0a7a0e242c686e9245a056c33741b7836206dc91e8148837f07840f28921050e26840f1895d008a15ec4ed419b83be0784028819b017226540f289210176252c4da41bb89e20bec39d419b83c201444e88445061a078c0f0805112ba066c3f482fb0d3a27440ef899506c2212404f81d5071a06fc38591cd03da161c320809f03c201444e881df132a0d840f1895d088a0e8c0ea839505f227d42a981c314b2042c0dd41ed83c60784028895d0fd20bec278839d0cf217ac31741bb85be271a0dcc3c31a41066e0f081df00a226540f28921033602ec3f989b4833701440f081bb13ce04cc0dc81df0aaa274419b869b033626541b081e312ba079449081d50fd20bec353838d0d821c2c07681c3008a04444ed83d113d906ee0f08051026606e429c89e903be111429e81fb0aaa274419b869b033626541b081e312ba079449081d5017a1fa417d86a70d821dec07680eb008a02244ed8b5f07ea113a0dcc1330372056e318839503be0784222813300a2056c4e841b983c201444e883370d36077c4ca836103c6257404f858d03aa06e20cdc1e100a227440ef899506c2078c4ae81e51242111404f858d03aa156c2ac846908de07ec4c185ab0b4e04cc4d5819b037319bc3f381ed0ea9066e22281df03c20e54318815b8c6a055634982f880a31114028815b03360c4c0aa419b83ca077c222805102ae24a404f81e10d3e1a6c4c18a430b4e16a451580b7011e2ec20adc1e503be111402881571252027c0f0839505060a2c4e089830b3e16a40ad86930d2a06662f1865e82b707940ef844500a2055c494828b1306027c0f08283138216ac515808f0b52295c09989630b1a06ec3d187e50d7a48420aac44500a2258c0cc844500a2258c0f681e503be1114028815712520cd44b1809f0b1a07540f086a723c60e343dc815b02aa0bdc0cd81b90e92295c29f81fb0b4e11844c141b9888a01440ab81df13fa289404f858d0372) (ReplayFast.packedGroup 6 0x433a4c1c6b513051d9e20e876694b308fc52bc03704ce49ba52ac5751e7129462ba8f6c949f15d47a94a4d8aea40b2522d069148715d485c4a418aea3cfa51fc16d02320a9a51ec6f302d91d9e3538ac30ece0f648f24a3b958600cc1f68dd0946f15d47cf4a3587da2b0a515c315222528963ba8410944706c48e04a21a33a387a230c4610781287e0858504891f06e42474a1d8f0e1d843f94a178aea3fda50acf3f142715d47a54a0d801e1d7c3c28a099526118623084888a0b054c0844167836200dc18a80770d6a1ab40b387270e6e1bc44ae82a7054a05b412185048e7b00dc517416182c2122a282c2c90a0a1cf2501c23f12b927f601b832a93f70df434949f587d227ce26883d48eab13443aa448f8a9e116424749f180f2145489f46a780f21a9a4f7d0b5020e40324f6cf1d020a3dda4f4cf19020a3d624ccc9991e31279e7ac81071e59279611f8735862a257439a915493bf06dc33049db862e08d24aec07712b9275e7c181051e3d275679981071f05274e11682a493a33c5c0828f46939f3e3c0828f22939b041c7a349cb9f1e041c79b49ad939626b40828f149397054c08389ac938f01e428a91a3138312ac58e46cd8d9a1c524dfc9a91c8926f60108e1c9373090c11949b5803e01b411e912a935b3c840818f349357389c0828e188137104420a809a9353007c7a149a7885232124d1c06b0d7126862558f9a933f12ac716499b8a0210424ccc1031e591f9e91187e68f7f07cc38fc2b11ebd087610e871f0f7d265e03586b480d301a435a499582da1bd439b499380463d024c8c0231e7d262e0118f4c9313148c20947118cc61c424c3c7270465260e39381d892e7406c18a90b292d30b3c15349638f221ba24afc0f10159257618a823292b73c5c0818f2a92b33c9c0818f3a866b2a345494285866a0a124a6c1031e71252e93b90c2865312ac194494380c2017c1ec8217151d24a639c87da924b03c40058924889f145403c844e924b06040a6c14d00c5247601d891c9243006c6cc491d84c649ba48bc37f039d0ade15b875a91971c54424c75f22822e2c58148358ebe1e143f9d261077d1fa626c83d48fcb02043ba80b308a6103a3f1c4bf0b391f3e2bb87c98aea3c423e1c0f908b51ef62ba8f0c8f770a6414f80b08f733b642558ed28f6b15cc76b47a380160fb4032479b83c207940564777869e0d343bb839b069e0d3407f80ac8f2f0d1415d471183e6166c3cd87108f2b457c2434793a3da02d23c1c3150e7228b408d82a68ef72eac5874555862a15523bbc0b508fa02b23bac435016512462488e8e8eab0fac1ea474f869247ca39dc9d901651cc63b083be8e5b2bc4506811112d11c4e75083151d351b0e3618e948e17132c1f483d48e030a4413946ff83e22b8c38946dd87021a4a257c4af0f9d09360c5852a8493093412480aa8cff19fc31146d98a2a2b0c24483d90ac91b0e1588e8886530ca41df46a78a2a0ff2351c5771e211a7e2ba8f0e8cf70ac4773467187d219be26983d48cd7196c74346698aea3c1a32dc5751d2518ce743860f8aea3b1a304c5731db517e62fc87870fa517e603c86b88bab0ac493645d38a021ef22e8c4490d09173e28e82bf12fa104a2d6c3d9037d168e90e82110461168629982a28b3b0fb41ea45858a2a01e48a8455d85622b122adc3170aa9156603b8315249a45522aac23f14061cc2299c2c50c4914be18a91548a231cdc280875f08221054549450f8a5200fa284c2b1096b0c6428b916c892312ac74a44618a021182234c48f081d118620a8410889f1e0c244444d80ee2caa222c6990f850f4634f87c88377076c0dd43c383b6124217bc1dd05ed0eee03989e4829f01fc0a7439f83b6161204fc35d013d0e3601385ce871701dc5264259866209621c4c3dd073d0d8627787ba85030d0c380419988e20662099c28b0265014e140805283df007c0f7431383ce26a204cc019013106060128180861b1a6c361404189e2010217cc5410d450b0e082911a857f162c15f42478a821e8a0fdc5410f2907e61bc879283db0dec51b41b9810a232a0dbc38303a506462418190829b0c1c0a6419988e60f2a0aac39307420b6a099c46f01d6015433d41258056092c0ff409f86620ba435340538b86174a028c3a107360ae2020c2fb0c5900fe0ef81e1072a027c222804105f200fc34986950b0e066201fc1df03c2111402082f900a200fc0b1815d013e20d43cb850e808304cc2228051007e05740ef81e303c2058c4ac82fb09e2079448c869d013e16340ea86390a8e0d8c020899b0a660cdc33787e50fce1ddc3aa846908de0a0c4c689970b562702020c03f06c60144099844502ba077c0f181e102c6256417d81e512321a7404f858d03aa0104298898d0b4e16b44cb89c106661182020c09f088a014401f815d02c601041b185470c7204cc0ef81e303c22564278869d03aa1d3c8e289be808307840f281df123211a4237898d0b4e265a01fc1330d3a0144222809f03ca077c0ea81e112b613c417d8053137a00fc0ac8535124a143c17c8547048e01440ef81e1088a027c02989bd007e056428782f90a8e079449285350bd604cc4ad84f10d3a075402084690eee1f340db404180a2111401f815903be078404f8053137a143c17c854703ca249429a813312b60bec278869d0b1a))) (q (q (ReplayFast.packedGroup 6 0x2bc63b0877115e12cb62ba90f295e715d48744adf95be2bcc8134ac785a62b1a55cc575157108061008ab794a23d4a506c5731ee1166e2cd8f8a8b4715d4840455b956e2a12100ca0d0ab608045978b2d05a6168c2b98a8496633e5c0838f3c965f156c1008023156215d45424b2d941a156c100802313ce054c50180770e4e1ad454080371eae3a1c22c8f6102120f5a595c45907ad2abe5578f90965315cc7924a0d8ab626b41008023156227a20b0c161233d1d8e038803703621d8c35845a3847e01dc5c1455b8ab615dc2d147bf8ae63e7a2d1d18b0ab5166e2b98f868ab7168c2cd855b1639168e2cd8f610ab7080411f80130ae217742f180230f7e15d44c185a30ab6123c74947bf840208fc00985710bba178c0118b290ab62cac50687150f7d2cae00985710bba473a2adcf8d1f120ac42ad4b29883a01ec8e783b8964715d48784b1d8aea3e822cdc2010046166c58e8ab1847e280c03b83150e4e2ac43a94b1d8402008c11f8b230aea2ca45248983163a3e1a4c1c07313052ca61008023047e15d425284ab0ad625341678b85055218047cf4b238402168e11f8023083a01ec2d192508b372c8c2cd4b25863228f60388037036228f43584b238402008c2aa89e514060aa4393875f0f0a2c8c25287f2964715ac3008f5e964315ac8e986430bfd166e10080230b36292422482b51eae11645908a1c963b1164749459b8ad6080401184a50956166c7af8f570b161804154855b1ec51c46154871095f715f42c1829d23711ebe2fe83510571166e100823f0ad6008c20e807b10923d7c38a87af03e6180c2cd49978042265a57cc4a9094e1d22101c5732075080610082031e7d1d8e370812289370c6c28b8697157e1e0489085c72249080e24d820115f21634005927b15f6080c7ae80771ea60c547438d95003a1d8a56ac01d15a92bee10184591eba2c740bd8b2495ab00cc0058ad48ec700c43b147778e4e2bea101cb231eba3d4c4cc858d0026002c0078e8700e6099c93d8d95003a496452b9121046e090c2b982350406108470f8f61062e1ddc15e8f630b161c0a593cb031b292c962b98f60964711641e983e507ae13dc0dc80b2964326644fe8e86962b363c0818d9095f3126c1008b151eae2be44cc800b13e21db43b891530d7611347a94af99eae10745818af91b292c762428504963313143ca9236962b080479f4af980f600749294ac58bba180255eca351b6d080624d8ac5040215d44a6857502a62be455e858b04e23c9402e8f6d1f463a4c18a85770a2e09847d08aa9081605ea55ec575002615c458c8fa3157a3e7c2ee8b14957b12ac55e4b198bc62c5257cc4591e4a05ec58a4a13877a140420a840c929b2534792420194262b142ba8577007616340058f6d15f23e84167801d16323a4c03982610d6a080438d8b1b842e085258cc9f518da116458bc3d307ca02ca58ac5771f412b2e3c08acb0f0d2c4e2bb8f70958b2c3420e858d0aea01ec5628af8961b15d47c34b0b897e16746df4b058aea414a24dcb0509363d6256ac07715a92c1624d8a889607088c1f68582960316740848f9495ff15cc8484afd896e1802492c59d07da249224dc10509363c942ba89e88937041c24d8f39156f15d44f3449b956e163457e8f5d15f200742bb849b1f412bf6005858d142a49ec2ba8d95003a365403b8f530066002c56a4afb8e6e113255bcab713ce041c52a4ab7820a16340058ab713a23c7c20e807913d22b1493d8d8e958b007401a9250956f163455b8ac5003a2be60058f4b24f63682562cab715892bde2bb8f8a958b16340058f4b1f0e49ec20e807924a6368255bcab7003a16340058a4124f615d46ca4ab78b1a002c3ad841d00f22b2492884d7006600ec55b927b1b291d6e2ba8f568937004c00585e509ae15c41ea83d7158a0f6422c840b093612941df875b0ec2448439c873d089a3b1a579c57720092bc620e807924351fae3f5923695db0c5c8044ae788b21a12571c07b24a12b862ba8faa95bf15d42b99006822b05b408a82a695bb0df416d49fb8c4a27ec3104adb8d26188256cc01d00662b5692c86b12242454c2264ad38896483a492c92503012b3e2c587e4958b15ac5624acd8ee2451a565d1210e721132564c41d00f245f2563cfb3059e401a301c6630c0507d62c581f48c070aa43014ac587aa0f5c1ec845908163b9c24d89fd094a1cc2560c44b1505042626e84d702112af628b86650636253a55dcfdd0aea3f0a4c1c03913052ae655c8103020a407a55ccfb1020e3f8255ac31500ee1aec8898ab4956f15cc7a74ab58d7608d41338ebc95671adc8bf4ab184261ad2557c1051e4928be01c8a2e955b0b3c5f24aab80423922551c57520b12a7e16a8f70953b01dc18a8a9b859e493a549c2610ddd1d8e35a826722450f6e316876307b52a3e0d8831507752a3620f8e74939b27347fa443d887a02ca545c23f04612a262ba8f90856b0ad489d925684ef365413b8e1e950f085c5944a859f22041c79c4a8384ce1bba540c41d109129f6133823494f715d48614a7988ae02ca492c4f9124929de29185fa94eb0f645614995932a0a9a15bc2b70781291e52389c08ef714543c387710fa612fc3bd4a738aea408a537c6b9143929b6291841094cf01ac7064a63a0a615d48184a618aea421a52dd0750aea) (ReplayFast.packedGroup 6 0x145c18d869713c22afc3c08787036606d43789121145a465c0b5823300421fb419f919503452c062428b0082c300ec0b086b4969b15d48394b3f9e9e15cc8224b3b8aea3b3259cc4ab0fe51e4e2fd843b04961e4c3504b318bba27ea593d06f162b15cc8394a87950e1df2580c05b1eda016c5274ae980b608047b54ad58aea432255cc9290c7d2aa603a86b4953b185431f4a9ba0b615cc82c4161898a058254cc2ff05b91b8e1c1869482c31b8c3c2816094e701c418c8556945f0c542ab405b945e15dc517805b163929262ba90608f2b13142558795191128fe56183ed1ba528de26282d30d62482437091530246058c91b4a2f80b6272a50fc317006e27a613380730789279e18b803700e6275e926923693ab177c8d74269836209a450249d180720caa4e7c575220d27362bb8b1c9273145418a8939175a45824e5d18b1ec126b6293803e8c3b15d46fb450580f201c477c41898aea381a02dc05b021614140c4455b803a2e420c4c55b0c3a272c2c4848f0026141c0c4805b16623a3c4e68317006e01cc01186b5150a1c9c53e455b8312016c303855b02a62b544d649cb831208047c749ad9602372c4d5c5751be526660d8816c92b7107c92849258e72045230ec61d03122494011801d139a2c0c6ce4925831208044e5842d1662275402d831700f6155c4f3475b8a2a46d43534749807600dc76a461d943e016a2abc03b153511a601d8a9c877300cc92c86b124121bc48a98a3e855b14540fd4189855a27d400981890ae217741d784bb00b61d241dc875b091e27d401b8c1d08d10ee61dc80130ae217742ab807b1b363d5c7c4859d16060b3c255861d00b23d141588ae88aaf155c01d8f57239e1fce59d8a488e9327d402d8013031215c42ee80330e921d6e3ad86a508d3003c234475b801e1ae450e84ab18ea11a639884688e931d243ad8f868e93004c0c485710bba016c1dc803300f6155e2ab86b91f121cfe2558a1c877327d400985710bba178c0858c7f1f4e12ac52487311f1a287403d83b90d72107c01b80331c623a644928da68e63114c05946bd883e0ee22abc51303f71ae40fd450f80e63a4a0c4c189055b008c00e82ac83f748243b88bae831307ec02d82d7085a1624287820d062e15d40c48f568a1f36847d18f870b3a144c03d8f5d097e00ec90441898a2601ec2e284bf07ae11241ff91810eda171c0c44421882e1d22156c2ad0aea2c9c79f42d989561fca0fdc20103f6016c01982d70b120b6416785751f0e0ca603d8317249d0b667ab8f5d062e144c03d925922421dac3ea850e85af080419441fb83f63e8c106c5751ec507ee2c389591eb5016e10080130016003c1068021004600740fd89d11356273c12581250d42108416c870305ae06fc6ce82bd00b6155a16cc20d040207ec4e7842d135a008c4e8801d0b120b5c0bd8f97089229cc4f442d7960636b20fdc20d0006008400982d90ae2178c2ee81fb003a008c2ba82ad9e962c0c6d041fb8c0e26647af84ab1ec60c6428b84b50b76470415687810f0e1bc439c816b054e0d9c16b873f0d7a07ec4a742d9841a0074011873105b214140df894d8aea0fb46d0473192b62c0c58a420d841a27a42ba8aae841b083400989d70ae2178c2ee894d145e06fc1ec87310a1228dc554473187b22ae454c848f0e612ae61ec8aa88a1312ac28449d78ad6275c5178a4789ba27ea16cca2f02f613744a6815313ae080452382d8945f14144a6c94d13311716289848b157e1e043b585c507fd275e100858706530ca44acc5751f310ca61008f5a841b2ce40098b4d02f6112419489590ae2178c4d68f97041a123c5a48e8e841b08344eb495986522d340bd8b3904022564517858908b243ec5a48f04945f2ce45a6817b08920ca44ac8ab914e628ba106cae50ee21aec1064a7393ae2abc1318b96945f15d487f495986522ce410085870acb15d487c4329969a06fc1ec817b08922ce40098a730ae2178c2ee8565091e2534398832916923a52398cfa71d3212ac51787308acb0ebc25d81030a5a256454c8517063215947c484ab00ba2cfa2b2c00b0aca2b947a6876d0ee2454c35d844c95333e342b28fa692b3040c79e81031e66256428984ab00ba4812539cb4d02f62ce41008a731532162422c8f9d16923a4254ccb39169a29cc0bd844902062a64586800b0a2a2c3c3b886bb041a1dc435d876d22a611347a84a9988923cf47998a990a261dc45abc07b07fd2a6635d8f3d041a3cca539c17b0892040c10080130a0e161c5398201062a3e147cc851504c62a625a9c20f054d10b6009842c969b14145a64b5194ea15925a6c94d16712d2601c831700e62aca4a6c5751299083639c807b062e1ae4153820d04692d1e2ba8fe4968b12fc15485a096732ce45a2899913d206fc1ec84dd02f6040c100801305b2291c2b885dd15533d8c7af83298a2e0ca2523c4590b12102c84d90951daa0174138831504ce145c55442d98892004c16c85710bba291a16cc56b0c4a188416c8692968b14144cc4565895615944e0450f846a18fc2e583fe864f0e541ce83270a1d2d0628a908a948f3d8c7ab8f5f0a2e291a59dc513089246da59cc2010026178c2b885871eb518ae8fb862a966f098c11f807704612cd603b8bda966715cc8374a6194c243ba597c5770aea43f257fcaff211d)) (q (ReplayFast.packedGroup 6 0x4432172d12d1779059e08d82e50956059c00e842109560eca20dc93920a90ece7b0830b859e0c542ba82a70e6e1e1424387e31bf5059e17284ab02ce046c36c830b084211a4844430b89561084255858b08d201dc18a8783082a153c76d803703620c2c8e085d31cb50c2e30c8a1c82bf00ec8cf815f146d0b9608d87bf1f4906d634283ed0f4a2c420b3c11b036a005c0108023003a059c25582e507660c2c21090f7159627021d9c021004600741728017090a17a418581e70ae2162493d8fa30ae637fa185c31516324192172c517063224a42dd893b0f0e1ce415382cf1db640ec72d8c271ba5059e08d8fa5098a0b4c0c28166836b121408d85e905ca06d42558b510616079c2b8859b0956046c2c483b30836108618a8b18883744342ba90a6876712ac08d85170632288c4a78b190aea199484c430b862a2c64234903a85cb046c0da85090f2a11a485341b5823606d426282d3030a11a485241b588d2428a0b3c7c12215046e08d85e302ce06d4011801d06160b941d9841d13e21d6c3b684a522a645a43008b450fa50ece1d986f71b990ece53f8abc85cb178c16783b30a2a0b3c17286730dee18721d9c41d13e21d6c3b684a522a6471c30042e596b62db425282a905c90c2e0da801d0046005c0b3830b0a2a01e420d89c10f021e143b5877707fe17446db430b859e24e20dac11b02ce042c0da830b13ea1b642528b5b0ce61d9c019803b0e92337c6e68a790d090c2e2f185f9089e12fc25291d30c4a180434682fd05b506d60b38b510a2a01e40da85f9097e1674185831507710c460f391ae861711a46e841b5807628ea08dc16706160c4400e81b5023610841d984210fa612fc2ce8da687671e043c391210ed61ce428a83b2884314542d041b582ce0c4418585150c0e27043c0878722421dac39c81b50767007403c83ff08921a142268dc2836b27043c38739063225a40da411b9f4e008428a80790632046c1db86a70eda1bcc8a9916902da1a5c153411b823612d43ad8185055210741678b668623145403c8b51062217741d984a50c02130415481b31ec50c462798fa68617145403c802306220c2c2ee83b3094a180426082a9036610846ea80330ab614bc2fc44218b3a0fb425f8583150e1f4a1d9c63b089e00ec0198a351ba90c460118b508617008c03c83b30952129c2798d5d1ab6429401d82cf0aae06cc2fc86b506220c2c15584bf09861c5438d859d1bfa086c5de821504f610842c244f38a2a01e418c85570772106e51a8dd08767145403c8489089e1e043c3803b0de21ce45b890a4836b145418c8079095627044e3894f023612d48e0877d07661a6c2f781850b8a075c0da810f09e61e6420d45a18c761294260452f897e1cdc2d044c1863213020d9c03b1559059e0d981670a5e266c00b801d145e15d450484a5095629845ad86730dee37b2517c5e3206237240f391af24f5282618a82cf0aea0a9c39b8785090e12fc2ce8dec933711a47ab46f78d0a0fb457d452f8046178c242852f143a129425586f70c022d6c154867308d21554841452f80461ce44cd852f0ded266e39c89f5075e0c5415282a915f91bde03b8a2f210d11863c3876108c114462ba8e4c82cf162c8d981e713ea123c28885eb0dee28cc2528b5b0ce6059c010899b0aea2ad24cdc58b15b9059e2348ebd02ce40d237bc58b2366123c00885e300461bdc252860116b60aa43398077062a1554152874924991bde2c58a1d0dee1ce403b83150f0628b420a899b022914460f38511141212ac519c58b091e079c5198021156a15d456eccb90fca390a55ac58b19861f947264a33943a11a455a9036941340e42ba905e8a23054c085858b091e0734008848500461444255827108d242743dc81b104ce2142288c0230b162874288873d0b1611a43c1841516d51e0e1e08a330f061d82288c315056245b428891548cff1e1c3b08a088c77177418c85170b7612d43c0878705521f5439c8b6d054e198c162867f0c75126e2558f888367126c7d1849b1f0e0c6428b86071446129425584a909820c6484e803b059e01dc5a781b304c212fc5958f0e94470c6428b85bb0f0e1ce415382cf12523b5c22c86851b9e01dc5ae49298632145c0388a228937126c10647c18aea429224dc7c10956129428b831909363e24260c5dd0c022d6c1548663054a24a431e449b863215d428b84a50216126c25f84c10bba1804312862105fa2b72260c4ab090a16745958dd10f72007403883b882d3116476e411b8986130428b83190b7612d44a787810efa1e1c34d833d0de244e439c82a70236046430c81688f831f045b9444d802e11325bcc57520791f0625f85750f8216746ea801d0f0628723e0c517063216ec3c091210faa18fc2e38b3482d347040b480030a820f041df84670f812dd622c83d296e715d424d8f6296e30c6408a4b6d8bba17fa5b5c54f1db12da633991bc8f27002c00787928ad3008c2b44a6d8b1629b24c4c58b131104760eb81db02392d9e72c90390d42425a5b1c60115fa13ec5b0c55f16bf15f42c1829d0bb5268e2c487028c3300844d146138c32184c55c82a696bb00741dc4b5b8bba17f25acc5dd0c07454c3eb860305491a5e08c86968c07180c31e493b85a624ea54ec2d3098a1d8a074c07701d1278654e82a68fdb16242ed41b380ee) (q (ReplayFast.packedGroup 6 0x1ed661e8bbf185a098c64d8bbc8f3308dc3cc478b846e32fc3cc878a8933041c24c87a5864600fa3ccc1e503c6250a3c5cbd5197e0e8c1d3822919ae4a1c3c54795860e1eda3c8c4f909fa127a3c1c29b02011e0618d83171fe11dfe03f80810a551df61bd813d039919b62a586350d0e1f743364751879612da28dc3f70a621d443c8851a8ecf0dec09581d28ec71b84372c6e500291c76147826e8dcb2064115881a8dc3208400a46d986a6093a367c47d08851b2e14b824e8d2f216c00a467f90ae0052332c349064518ee05189f88c3b48bc317450f8906143a2fccc6318b612ac6394069807201a21b5c36b038117a68ac80772499174e596908a8ba301c44cc45cfa142401428c90848b8b171484990010a3242022e2c5c50a2e144c7ff45c5968240222ddc4010a55168680281b11f9115a67aa855ba39e3d622a7c4df0a5f13dc1e9450f853e03f2284c4f50e7513ce23d857c898b11cc261c4750af91306037841f07f912d62c184a98afa0a748ef444f86f60b72226c2fd0bfd11162558568884b0b041e6430b88720f2a166c26104ce423a155c23d130508b65808097045a15b42ba801700420aaa116c22d012e008400b8b0103ce15d4155c93d1c5508b604b8021004600742bb857520c236fc6618e4d0b3a13443f242198956118204bc0970aea0864255803b045a29ba10cc2190b12162c2b58097090a0aac2ba83af0366155c154831716c6442a155c575045b079c580806700da00540158e2a83fb09844c18215046e07f210cc03b043212ac537848f0615086604b81e7059e00ec212807304c2260c0d986b5046e0aa438d821503fb085c0fe4097812e08642c585770aea0b348308cc308b227d458b42198556025e04b8575019200241678445045a08643c387611d262cac22c84bf07a6122c1ec8a12888b15d47498459129a0f4a212c5770aea123c21240c9859e00ec06444259e1e1c0c78844218a9611121e8c1dd07a1106e4c58f7c8773162c2e742818d360a021dac0211351014e231805281a300a40684335810e29b2187c0871311025e5808097055615b42c59243059b15d43198b4920c50aae580848f02360b3c08585770aea18cc8308ff704c201cc5a48b4f20c60c2429180870bc6277c0ca42a78612065204bc09716020a9c2b6801500ce08b2153c48f0aea143c116c21b059e00cc2ad85570e2a1c6c5de822b0429086638b8739177a08b415341858aea3622064c0730d5606cc38c8261042a07ac4c1409b860a0aea04bc11b012e004403380870102021404d8fef1d5e38dc11e8a572009026e08d8a1703660aa42ab83f502360aac1588575062e026c25f84c5204e40948148b210e05026e01d86b10dc21ae43c382cf023648246008487024612a425385490a36258c0a540979602046c0c2809701363af47f78db7006e01cc4fe86850b3a40dc35586ad0f0e112425f82670d9e4484245823501921404090c309035e065204dc097030a2c0400a810b059e04842ba8b0b013504862b6806d00e6381461482711d8e1f9413189f5023b0b84449409b82362c0410c4097830a2c0400a856d023a025c25f83d5013601b411e859d1afa295c6e7409b8b3a0fa45e687e51ad1025e08e918b1602005404b8b01002a15b41dc803700e648242808411082a472c1ec83d50136078c0f280611799026e2098073013617ec51289f52132296484f409b861e396a04bc097047a2e1415782ab05522e1c036856d0236121416684a9094e048401b86ad2412026c6004121894a04843dc42cd8ada042c50e8569066a0ed44fe83d9082a181c76c83d5082209d4090409785a60ee416682c9047a01b401b89b50d5a001c15782a10d964484387822f012e07bc133825f19ca1c721dccc2d1afa3b6c342830f0b390ed650e856913fa0f646168edb07a60f54187c4d10e61047658080150ada047418784bf07aa15d42ce83e91ae62f743f2430f9602046c10c830b80e6196a10cc2cf0076155c355857524120c2436f8501024606bc0ca8f38836b15d470941218ade180208ec2cf0076048425f84c307aa0f6403689b50aae1ae435580070aea472c15582af061e287436f870f084a04740f7821915f216745ef4121960200542b682cf0076046c09084a9094e01b411e89b50d5a482460082ab055e026e365850101ce026a090c67f0ad20cd4372873908ce048415182f3073d0616580801502d315b4247416784c22d3a0b2c3470645058623f926882bf495406b411b8236042c170816702be005c011801d02c2131416981850aee05a40b281b514fe49ec2b98dce836b24e4818416982a6042c7b185df0b1626742b8848f039a108475e416182160b847b0801d0046005c167816108360c542ba816914fe49ec6fd416982a6121402e852d1612145c28a90f682c30b3c00e8023002e2c041858a49076e0ed40f381b50aea37ea0afc16702360ee40b0831502be24ec28a8573210905960a9848500ba14b484583150a2a2c220b0c15f098a0b4c3b181610b16123c3da416182be13141698763030a05a403b8685146e00cc6ea415f898a00ec0b08a370e6e48dc0af81650efd0ee62348077062a11348448515077228fa226c31500ee11342808517214e162c4bd8011091e104c76d84491506427a226ca3d07723b6c5738dd2884306c442a43b38aea) (ReplayFast.packedGroup 6 0x4564a4803f03ca07840748237016e0454892825b02321cdc8e882cf17fd0466280894903ca077c37a85d117d6021406b4115929200fc352850103c61c9c39286f522a617440b691d1022a2fac08786b5010a20848d240e9929200fc352850103c603a43a987270e4a1bd48a9816d022a043c08c86b512da25c41db848d12dd1efe05486a5129207940f08cf11a16300c6508081016e250c11b87bf179d24b61ce8395064a315c4a486a5131224b465280210aae327a496c92d18b9024e3ec87db0dea1aec39c816b0466045404986b4925b02a44c48089073a0e9c4c58589125a26ec127492d931200fc3528501129207940f085b50cc624944c7823d1259263e4dd8cca924b18f43ec87db0dea24944cb498b81120e741d3825518d21266214824314d5102e0078499073a0e54192803f092a004c2f0857108160f5a4c4c315062e32ca4bac26110f1253e083894e92d308f41184943804a25a44a1496b802200343cd47e583be078404387e50319253e0ef81e1129d25a60fb879a92cf00ac0ec495783be07844ab4963814247524abc0830315253e28f8087031906f64ab81bc929b07940f086db049925263d98c468ddf1bbc4a3cc31184630e408d8c348ddf1bbc6254945960233e24a1c1e503c200940574591805216424a0c695134924e60f281df154e286405d8940926b0e9c1ce83a3072a3152171c1e503be078417189351272294c04689ae927302ec05f8a2692571a94280892a926315d42bb8d509257451c1ff844905c524a601181f08fcb147c29187b883b307940f0879b03b202ba3d9c7b318ad131e1ce83950a3a00fc19187e5098d247e04184c69237028405b47e5873a0e5404383228fc71f8c5e047b38f6604140ef81e302721ecc08283a303be0e540f182dd09b604ea3f1c01917dd1f7600d821b225d1f468aa801b24990c9e193850704991ede28087a48f67252408187b300261eda3e5c45b0cb91ede3db83268f671ecc2b184b91292002c5808c5d0f830f841e647b9864e077c0f0839d072a095c192808703151ede4bd858b04991ece3db87b31a791ede4a4805b1a221ed61f081be8f63108c1308b4a85c707940ef82e30f621ed404a8923018624aa3dac1e503be078448d80c312311ec60ef81e1012202f4047898485c71ec404782e28f6307940f08931012a247a3abc5e306211c368c08c608df70b3c16a8d068b3f1d5c61644998152131c12b42e383be07844d880bb131d02860508c6c84af0e741ca83250a4a00fa126c39d072a1262050c0a1049a0b8c0418256898f077c0f0839d072a1c32050c24d074e0e5413780a103ca077c1ce8323007e14ac29385e70622095412b807d01ad0b8e1d3839504de07940ef80d704af15d4616424d8ace02e422d824d02f60e8c1ce839505b6095c349832505c618a401f84d70a49095e2b380b908b60934050839d074e178c1eb84d704ae131c1888254898f003c03f84c684af159c05c845b049a178c1e980a103ce0e741d391af07c225d412a424d8ace02e422d80a10ac6095c12692690b3e27dc17185e7128d0b8e1ce8395064a00fc292849307ad095e37d8949073a0e540818498849b0e5434a82670ace02e422d83a704de0e8c0ef81e305c6095c4b38a07152e043c64b8c8305a2321a050c39d074e093c05087990499095e1d1839505c607940ef844b0f6234b412b8aa08f3307940f0800f12d5093605083a7073a093c12881e503c20934057801100fe02a42c385710b4b02a42f384c78a4e1e62190c7d10461093600683a7073a093c004824d04a2077c0f08395235e0c84054417f84521602054c52b0f6d02860fb83a7073a0944127843f015202845e881e503c60fb403040a183ee0e9c1ce824f04a210fc687807b197a028411b81e503be006c669803513061ad461a872702fd126619189ac881300d41724405985a320c64f8ccf19b62a7467541f7875e08dc20a81df03c20e742b3839503b2110c24c81f70802101401f87b5007e0c241d181e503be0e741d38395160210240818107191e1e2c5eb8c0d0066131c03686b518721c9c06b825b045d102601f839d072a0c8a0fbc499073a0e9c0ec82550b4a159c1d78443046e10541d181e503be0e540fb800f1602104c06c84090f7214745eb8c39098e30323dcc6a50a0214a4082878b0f722efc6118c43183e1efe94180e88f731e242638be917922f1c5928bce8f13300c5f98bf7062a28f2204c153020e1f2c3c484c717ad07de20483a7073a076412781f704aa16ac2bf44098ace0ebc0ec8443074e0e7412781e7072a005457784090f491ed60c68322893307641d3839d071a093a203c02117dd07660ec838d03b202841d7824b12ea101c054823709321ed23dbc945007d12660f384988f6b079c3da878b002a2c0466d898318711ed60f281df074e0e544aa4499802a12642b8478b803a2f02203c39d072a101c2c58325007d076605481d9082a0e741d38251087616ac3c5424d83be07841ce83950f321ed42f3832504991ed60ef81e10a4e1494329818a8f33158c0ef839d0ace0e5401f814f064512661ce8395093107662b383af07ea110c05080a90882092c20a81d88a1b01ec8a7828883b307940ef83a7072a09bc06b82370a1a1e640ec450d9986143461441d987ea1de43da850d17ba338c5de917303b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a4263869281d300140748327001a4882074c39d000a03141ca8323007e100432e40c5818a093204bc7690245003e0078005002e07840f286db01421e6c03e8c1d001e005c00281e103ca1b6c050879b00fa47542b383a7072a025c136845b1292077c66b8c9f19c6112c0d88267140d025e04b8931018b001426b8ca2812f00140f081e5001e1b6c00b80a123aa2532007c005001e025c00f80190b222f2a04bc00f000a2fec00d85911771003e1c687e2800b003c002894f18ae31944a4800f18ba08b46294005812e003c002839d072a0c8c1e98401007d025e0078005018a10ec07481b9012e317420a83d907da03748e540c5989631740078567000a111c04089430f1606e406e8097082a472c1ec86ab0dbe1ab48cd8949021a30740d883d3022e112402280c4822f0f644a4925d023d0436002800f18ba159c223808112862f02074c00518ba07dc00b8023004200745fd85431771025e6258071001e06e460e400f8d4a003c2b38005088602a462e809703ee25ac2208415189631844e38c650127179c8d7400f812e07842b380050886024c62e800f03ca07dc8ea802b03be078403f818b0612252462b8bc1189e00cc3e8409781d2159c002844300fe024c0ef81e103160c240f28c5d0d4a003c3c584151292025c5ea803323960f141ec825b022d025e07480970d4a1404002841507fa03a42b38005088601fc04981df03c2062c1848c5d0d4a003c3c5810c822f035c538410d8ee21aec3b581e503be1ab40af80dc81d3159c0028441088602a42c386f918ba07dc4b5897b000a003c62e878b082a2524695925317c503762fb8948801f159c002844318ba250c03f800f0b4a07dc4b58441235e02a204bc0050ac607940ef81e10ace110c050814f00164752049c1e503c2002c4b1400598ba0014049840703ca078448d4093800a008400b81e503c21b5c5f7400592920e741d38005012e0224074810d0362037412780931292045c62b409383ce07d4049410d8126001419a8c4a81d3024c002833501d206e461140e9800a03a40428c1c81d3024c00282bf01d206e461c40e9800a252408d80e8812f2fbc00280930b1602040ec82bf081e003408680b90892024c002833512921ecc2838c570dde101404b82cc821b020404982bf066a06e4086411782363192086c9471291001600281e503c2028405b8bee800b043424c8004821b02243764005800a024c086811881bb0374205410d814225240ef81e118963184041817718ca2c040c6818b0a020c245ca810d0842045c06e4119983a31844a48037014204643b88289228e112428082e3007e096c18483c481bb07940ef81e101ba2634046892681bb07940ef81e1012a024448c4005800a199c0508c610c321dc403581e503be107c26082890a02112401f8309078a096c17180dd1839199e002894903ca078433380a1016e302c39286f517d51c960a986f918160e741ca87b708411bd65608c128ccf07940f08315014202dc601400582a6024c0f281e1014202dc3338005061200fc29386f5062a300a37ac30903be078420f89c5047a090c2f38949007632e41888cde8ccf252401d8cd6800b07940f080a1016e2524019803b000a2ffc5e6841f021a08f465c863f804e150a2fbc033006e2efa24cc41f18c1125628c8a3c884307940ef86b9078a1dc412d83ff08920372205c1e503be07845008985011e248a135c0c3078904364a481df03c608cc4b28a01021a1c9a11ac267078904664fe8948821b043435a41158892460a074c1b91861024e1ce8395064a045408c87b918ae08d40748c5d18ea2624625809318fd03a611a80a918ae04540f281e101d234646038ca5010202dc4a882370e6a32f2074c235073a315c08c87b9072a0c940f281e118962fbc63f80b7062e08dc074423b8f661e245f54235873a315c08c87b9072a0c9401f81df03c2062c3f2891f0efe2fbc392823483ab08f439a40938042252401f86a50aae14040f1892501d2024c51e869b0cce08ec31f81d50dea265c0b5816d021a02544b641d5929207543938737224a47442e3836d059209aa120c4a5056d046608a839d072a0c9401f83a3001604640838495057a317462b894903be078c4c4872d18ea312c63f82b101d21cbc627411998ba2c046324115873a0e5419283a3074e04543dc82570f3204641208c0d1602301a120c563096e1c940dc86a5048208dc02d89491a4230d418b803724fd090601f86a50a0225241208d21186a344418b803712761ac45ac8d1c848300fc352850112922c0461c8d41006e27f418b86b10fb618f424c86030cc634d42b585b4823325146784115873a0e54192803f0d4a14044a481df03c2102c08a818b0fca247c3bf81190e4a08d46788cf51862107c01b9150846b02844a4803f0a0208d46908d311886107c4fe8acc846b07940f08317046a30d461b841f14d617dc49f4235862e252401f86a50a02075401b86b50d5a1c9c39b87d90ed608cc11a91d1246e0a9431f823b0482096c1338421125624e426b8d2c8e4b008462e41198d4a300c6038c19080e0c5c4a4855717fd0456205839d072a0c94054892d0f7e252435281e503c2262408a8bf7194a020405b8967128608dc64e8bc92292261a08acc5d007e14044a481e503c2045460c8081015e005c51e81b91885) (ReplayFast.packedGroup 6 0x1a2a205c78d0991068620581a091cf11ec0594431886202ca471c57d0b060a7411448ad88a645da435c45303bd217631187f586ee1a4a3f7c41d14220ff2188c28306211fb6239848101b11f9622a840e8fc70f5415b83d28fbf0f54514818301651cfe35c873e8fb7132c05947d9816e16d48f883268f7f11f42d947b980fa47d23dbc01d1b2a1e762ba8da08ebb1d74010801d1ac91d766cc80191c450f1e03a83c68e8b002c2fac4d7063b127c51481de84b30cc415082590e8a0c72222c6930d2a116c268817687e711c40594199805216741f9868509ea066405943bf8956008c22282b1077e28743ae87390f3a0a8c30885f484db0e3c1cd826c8f6701cc53e47af840244a23d2c195031a0d240d647a18b2a0f323cdc2b1003e08f45c2479984c64a3a3c7c44b083e483a3c6c78d0fdd1a1e38a89288b73063423781928483127c280824083cb0794250446b8a3a1282231c383039d0c463ef808d0b71095612a8311049d0bd62f882f4843b03340db404788d6011c10e4451860e08a2029c4630b86014c8c684508a8f151c1b4860d0d0e32a431641a18a820d0c0d0478b8cba1e2633881b88f07112c03a878e8f031bd43ba8f188e8316bc4ff85b28c4f13dc05940ed88da13bc02282f30e810156313805501d918be3f684010b69139e27383b123910bd617a862e8eff169c2ed44478b4e0fcc2234149821e0bb40a44605855212942f8860507623df2237c37503a503b623780ec8efb13e4059477988ee1e0a397c01d0042359a386c72f01651bee37d870d0fed1dd616991d68ed34274158906e8e771cec6d58dae8ec7226c47e85c112011d4e009800d00221d8a39dc72d05aa377a102c205103d1cd613780da8e630cc419e88e28e5f11d42c0472d85a60b3c6e9472591ce1204406470d808e208a37dc0430092202237cc4eb09de23a2142c86b115a20f4459804905091bd616782d11e51044e08988c7021e2172089c11102262152377c39104dd081640b820510350a1640e828511551bb643e80a3107d0e26009801100ba0dcc1c446e5859e224a36dc56f00261b6a36fc3e50165133e27a84cf2512073a36dc4fb09ee127a36bcfcb0aea3faa2c7c23d003e163a099c26104c604ca366c1e70b56029c12946bf9226241c2f888b8860b15bc0f38059060a1eba0acc013001a004446e81590cfd13ce23c84f28d5f079c7a08f3f1e863c5c1168f468d4b0a548ef46678efa074232ac8e50b962252263c1e7098d18660f386188c533d241218e1c8c331e0430c461d94723d1a30cc1e7208e0c547fc459f801a00440f38253068e167a2fbc58d048a108c18945a98a320c6c46e45a58046495a2cfc0af052e09422c8c575215d159e27582fb0bda1eb22b1c1e7068e093a2a1c5ab04a5146e179814a8a130bd43d085ef0c39137e1aa81e70b52131e14c8250896f3de44d08f8e89333dac1588f9a89270c5418b8f3c887b0a34137442587da06fa210c23d1ca9102e35f82f8880f42b420f90b6880b101473483151c81101618d83171c710ffe0f3823f1c8a107472343f98bda1b1a1f7c847076221121dcc887012a23ca1d6c08d011e220a1d5c56d03ce094c2d78299049d0e9e2a2845f0a350e8e2ba8e6c80a3079c028439d9e4e3d7c1678f6e872b116c2fd91b881db0a2c076438d838a04ea1c4c18d06920c921c3ca2901650c9e1ab91f285c70b046c942df9b6637ac6de8def13ca3762160cd970562368a15fc3ef07950ade1e58471000909d629584a284e71abc119426b87da018a12bc577203109368108317201d092612486e1024e2382124c2490dca08ac093888a8493206c09388a48477230c00a41f78b16123a002c00508490796002850883c7001439d41e1800a0b020efc00514950766002843c83730014398418f800a29e20bbc005159d057e00283b882a300143ba414f800a09220a1c0050ca904d600283f8826300144be4123800a0e1a08fc0050711013e002804e823300140a840e9800a050a072c00502690376002813081a7001407240d1800a034a059c005016502ae00280aa818b24bc25582b6815310dc07440a18a260eaa04cc02523cd00fe00284b709ae28a4059400f8d9a0262002c005001e1a9405481df03c214040c783091292315c2ab8c52800b00fc8a18004807f00fc00281e103ca1b6c0dc890f03c6034406e80a9129e047a01fc0c50152003c0f281df03c200fc05080830dda05dc08c86b90ee20364224920907fe349208cc0a9010600144a481e503be078c01980d9089203445eb83ad17a900fe0628779007e1de4007800503ca078c06880dd0231047e0078119a412319201fc0a9001e25249398521183a135c01f8c57006e31ec18489d6822f135c939410d8d721dc413583fe818b031400285670f9503a61f083c8818b095c054808303ca077c06b825b01b21124083895706121c32050c005005a01f4050879a8153031400287b30ac60e741ca80e9001a00b4191803f01520f8465184df04ea124c28e8571000a159c2c3914c81530e741ca8323007e140408680a881d30e741ca87a5018a03a2086c005072a031434881b903c2079436d87b307460b7c0f180d1001e25241d382730b3e24d413086fb12662a8411d80e30fe903a600287b3194609d43e040c581d203143d983a3072a0b6c2f2839509ae)) (q (ReplayFast.packedGroup 6 0x15bc2b681e701da0e3c1c88375070608a432c867d0b4e0eb448b828481db023c00881d101da02cc23a829301b503b6047888f09a6073a04fc04f12c20a742c1408b801a018425a406b809e01ac04f829505321602035c047011e013c0068061026e21f444087ff1072252427780ed00d60aa40f38d911aca365c6c98d9f01161552035c83903ce21ec6c88d651b2a365c6c98bc3067601ac04582cb05420bdc13940ed81de079c02c80ec81df223c2b6867312462da42d884f511cd03b64b680ee813f013c00680610ade079c12a8051873208a42c14047811e013c0068061130e04dc2b781e70c62207c41187f71026027c40c82530b1a014440e82e90676011c12a8563073219dc410822910620d7440b869b048e0a1c942404784f20a541468299102e0814023882c80a3079c1a68051049d027e41187f708da204c0068061130e023404f8127102e1bec17580ec824f079c18180510451027e3fb8813011a0a0c11b882308da00340308987103a359437d8817024e477c1c8839903a249d441780b910421a7407586c1013d049e1cd828f24ea1d4a077c00d00c2079c440887b12920b8a076cbbb01dd023e0a9804f001a018409b856f0c62258436a808f09520a741cc830304aa049c07688ed104622fc4218809011a0cfc0208e1e81db04dc027863102a6258436a808f001a018425483030ade0a741cc8255024e068441788110a8622dc14180ec834304dc027800d00c218c40a989610daa023c25482e7060615bc14e839904aa049c17c89870d3a13b41a187f71312207414182591042061c41585471066255c0d085ef10610d0e0f3833f0082387c11e8f3e867f079c710823d1e81010616782d100810be640f880506c220fa093c00d00c2079c43e888b110221ec40c89491b2636546cb82b1059e049a047c00d00c2261c0f3887510da21c440b87fd106e1a7417d804508da03bc433808f04a503be19f8283011a03bc6b482f91ad5023e2c684df0b5621dc439853d0686091c047861a8dab013c36a454383ce2044425808f011a23dc2a1888a92c3013c2be493192c2069a1aac35504aa0a54498497583ce094c70987f912ea395a4c6ce7d129f15d472a473581220ffc4a741a190620684409439789ee1b7a09bc88f002204dc1cb837b02aa263406984f70166120439a498d911e04dc1bd898b85b60bfc2c145cb88ae0f4a29dc8c31126172c4684311907e21f445f88c5100a11b429d8045062126264098819011a1fda4c3c1dd03b61fda4c2c357128d25f627f83d492e315a446c8887045622724b7c8b7103a22e4459856710790c3640e882910260c34418496d8ade19cc2ff496b8b4e15f24b3c5f107390e9e46688c911821a741d388c287f31a741d34341916e20f445c8341116614ec1fc454185ce211c48389050a8217bc363496587320e442b7856d0cb2195c0c383228137079c04d491592160c9a3fcc1e71c9a08fc73e43ad8ff20eb4441490d83ce18a2485c56f0ada05cc0b88660918f03541384617918e185c48548c7922a243430688c68e3b0dfc38e404185f601024b1c2950afd25865ec89468493004c00680110491255e00980110c8a191c0c943ad8ff20eb441c49519df63bc420f8e10908b12042be480b847e39223fcc7f9011a202a3fcc7f901222112314c629047a08fc71449478ade15b40b9894690170eb4405494f83ce3954725821b1ae10eb61d680950ffd253623c85808d070eb434149498ffe011440c405783ce0a6c02b822885270a4c137494782e2197a0cfc83f033e233a12cc35d04b10be61658a5e833f0be42a0819e926b24d474f47fb928e214405f87fa928f030c05e8800928b0034241847f00c5250e7e582611d5524fe00880d708ee037a49dc2ff126114d629a8531108924e62b6847108ea16ba49ac2631d510a46008826f04e20a4406c49338ade1892088c8510222206a498c58308fe15fa497c931125e3b32498c261235924be1318ee6925b3f4c2bb8fbe92573eac1688fb28c17229c30588a49253239430588e08b3f167c47249279176182c45b49158c1618444684617922a185c46649118f2202ca447c3d507d20e1a0b3c07302cd1e5e115884e8ec71154138466584363b5a2cfc88f0456229a0bec17d0cc912660f384991e910d1e3b18a690b96170c48841659e1a384c2148ef282bb079c3cb415982ca0d1c0be83ab029e167a0abc15902ba055c42f492587020dcc32c44c989923b4a491c6730bbe17f248fc37105b913c62a984e689933abc7668e9f02363b3a205c61708161322020c04109e2491c0a3459796b6165c2be491b957248da48cce0504863b1248bce2d05623872320c6430c81244e005800507a91e163af878505b11e4e040802b03ce1e4c00a40c5883e0312487c9911ea915ae28f808715ae10342b584530942078425148fd80e62a2a3f1c3e10fc51f9e06c891701b51f1e7938f2109563c72264c61709910d061a08a6506662bd21a0c341067a0cdc52e44eb89d61f9c3e3436391fa0d741b18b1e91fb2d0c1b48b0685e70cec17980e6861b17cc186453f8a7e23f429c853b13c523f629f89dd0a822d9229fc5370a7a14fc4f545f983ae076c2fc896091d3169c220451b8dea3c6a275c4eb0a35139e233853709cd1e367b48f6f09563d92345cf471f260ac47b444c986d2) (ReplayFast.packedGroup 6 0x64e1318f7a8083003405383cb1132225c44e88a510360ec47aa8d991eca012443486a500820bfc44940af81f6223c0068011038a13e427b80610b0615f435284df23320e44057819302f9091e1318ebc843b098c76c420580f60c820e2c1c509be1b7c2be41d98d463b5a0e2c0fb001a00440f380b3038a11ec3dd80af06a6175c12841c5816613cc07d81c5001a00440f380af06a6258c128417d8ade15b432b817d0cb107162b681d90b5d06de09a888e833b11c40acc4d1016504de002844281f704dc07d80dd03ce094c07d85ab0af904de0f3825301f616ac09b888e81f7079c12980fb09be0a641d585630db20e3c0ac419393ea1a520c8cf391ef63db408d8f2482b315b42b786590cbe223c0088159081e24e405984d10d29056602380110026062c44785270d2a13342eb80b282871fec42c880d0176226a07dc88f01f602cc09bc4f70af903f642b88070176225207dc1e704a615bc2b683550b5d03ce3328d88808f091c023852f111d032e3749245232a1f340ce883d10960bd442340518efe15f2023c0cb008e223c23b80b300a2134c0e64051808e032c23b80510a46116a028c05101f503b64a9857c80a3223c02380f308ee02cc0768051121503ee4478047019603cc23b80b301da004c00884d30b7101461c18051043903d605984f901e903ce0238205019603b407984e90706223c0098011128e01442dc40f3819603cc0238383111e2724076800d01f6254c14f8143044e064a07dc0f3019606dc023888f0dc6135442280b281e7091c02380cb0ada15bc33083750e02223c4e4800d0abe03cc07ac0fd01f60a6c0a140f381da242c00680cb111e15b42b7866106ea272427b855f000a11bc26a84e10022104c0a981370c6203cc05a815909be0d1c7b68fa105a23d72079c88f09ee157c474857c81db032c2b7856d03a212cc1ba86608197011c447824701ea03b407980cb014a255c23184d50dc5032e4478137008e0334065824701ea03b427c84f7030203cc32386450706133c006855f000a13d4270856f002218c42be8583011e137c2548601016a0e644b891f302a607140ac81910ea615bc30081db0f1a23cc47c890307f224120c8c2cf0f8e22cc15088d881e7223c12384f909ee03b40c084b503ce223c12384f50ade17f402c819109f213dc07a8383099e00342af800509c2011c065863107320b9c079810b038a47cc19183410e62150430e878d05620922079c88f048e13dc27c80ed03ce13d42b785fd00b204dc2be804701e603d41c184cf001a157c00284e10c62118c0a989470bb6067c2c6896e8323223c12384f50ade17f402380ed01e613e427b80f50706133c006855f000a138409b81e70c62028c04f8191015609442c6896f0dc613542318153033f067c19e833b1099067e0f385410c3a15a43c687c705620b3c0cf4191911e091c27c80ed09ee0604094c399096903b6447824701ea0e0c26784f709f213d4270855f008e033409b856f002215b40f380ed0bfa04a451886cb04a60a5c36c8563007a0d342c6865f0afa25bc36686e3081e14fc26a852702a60c34179883f109a212c2f7839c8253223c12384f50ade03b42fe80f509ee00342af8005008e0334008856d03ce04a402c893106b2194420986cf0b6a18a41898881110e222c302887a8253223c12384f50ade03b42fe80f50706133c27b800d0abe001427c84e1026e18c412c809f049e064440c887d111a221c445883910f60bb42f7856905a204a20c8c88f048e003407a838301da13e4023856d03ce18a42d8829f032202ac113814284b3251c0d5424f8ade17f412c4159903e076c1d340ed81ea223c12383831262255c07640f5911e091c27b857d008e093c07a80f1001a223c12384f9007a03342b684f70abe001427a84e1097e15bc009801103ce176c2c6892300b224c40ac86cf088e1b3423584130cb225bc28083090d16096448b8279050a20a44238907120a17bc3d682ed22c10a160f3823d0c3909e640c888d09d6221a12cc33f0f1a221a0acc24f001a223c12384f90286011c2b6855f01ea089c2ed856f04b2196432b85b506ea056212cc56d0022011c066840f111e091c27a824f01ea032c2af85db124613e40068143044e03c42b781370c4613dc00284df0cee02ac0e582550a761e047b28e211ece0cfc20f888284ab079c7cf8f6d1e9638ac79287750f35093e023888f048e13dc006855f002215f414f81910b0612a44b2891509be1dfc05a4247808e081605981a18902120c2be41938026004405580e5130a064a023c88f008e13e4059804f0afa049e23a83d2808f013c0068061011e011a076c1cf00a3135434a4047808e013c447856f00a20d5c076890b024e180433e81a10166134437141a18bae15f2093c88f008e01440f08357009e06b40068011024e13cc058412789be15f2076c047064e0146023804f128e003403081e723e60e6c0284047809e0034030801103ce011c05780ad0afa0a642d5825107321a942c1409f8ade079c2fe8058808f011c027800d00c2023e093858280d711d423d840e808f2584006808f009e223c2b780110ada011c27a80b308ea11ec20783cb0ea205e425e85ff0cea49d433084630966136c30f80da808f01ac02389231219011e023806b046e04dc027831105da003419f809f00c2))) (q (q (ReplayFast.packedGroup 6 0x4a404a888f00a2034c0068041002202340588477016613e40c080fb011e014400680410022023404a80b1015e004c023888f08ee02cc27c813909ea02d406983cb097e079c8f98335251205642fc869502ba0b8c0bc8309032200341e5856903ce18743c6868b033e1bd41588855117e458463b854909cd0646443889d10b62314414890512120ce413d8367032105e60098011032a25c4280803502f2221c44e88c5105224144848363067209ec0c8c60d0d3a0f0a0bcc1e70c3a006c3c6868b0562482403d8f8882bb004c09c8853115222cc40e810f0f8d03ee04a888f00a2034c0068041002202340588477016613e40c08391096902be0678270812b0104028808d015e025425680ad875a288204ac0af001a223c02880d3011a01040238013015a00f407d80b309ea13e409c806101ea02540ae8e2a812b00341e58179032606441dc819f07620254440419f83ce016445788c112ce23da0c8c3ef108505e643c883b012a22620aec57504ed03ee2b681e708ee11d449f83ad0b6625d406e8879114622642c98499036d037613382631c0d02b64478051015a02bc046888f00a2034c0208047002600440f38779075a035c06e8451027215f423a80b308b6134419a8e2f04aa387c710838b1c350376028888f01a60e8425440af811a223c02880d3008e004405780dd0ef203cc06b84a9111e034c1cc81ab0afa0cd423a845a81e7079c14786ef0451037644780af001a0144069856d0082023426180dc81d7098481b40e5909e02ec3ff40dd81a602cc27c8061053615f42ed8bd90b6902be4478051015b034c2c1408d911e01440698047002600340088471000a023405681a7088610043d240ad811a223c0288471016613e4069800d014a018425a804700220e441d08955015d02360098047111e014423880b309f204e427a84e101a6003400280410022079c3188059011a054c0c59289031a192c200845b026e11043dc858d01ca067c4b7408d911e01440698471016613e42c1800d000a023422180ad00c207dc07a40ad88e2223c069800d000a110c200856f0ada12a42be839107420e643bf83230cbd02364478471016613d406980410ade004c00680110ada02b414d808d07220e64191857d0efe197c07491c2815f223c2b7925b033a100421d8940811b0a6c23884a901e215f492d83950bb61dfc31740518082011c447856f002600442b681e7011a09c414880d9071e0e441c983730702249415d86610cfa028c04d80b303c2037429091f300a202cc27c8013027215bc31180a3001a004405a8255149e1e0442a88c31152234445f88c5119a23040eb85510d3217c4273409b89061efa046c041008e00440f380df015e054c0bc80fb013621e4428889b112620040eb83670aa2119414181c10e1248ec36080eb011a20ec079824f11220ce41748b55188230cc1588c2a81e7004c09c823d0389026e07d8179015e054c008804701be01040d18189043a0c7c079809b1162214c43d88030aa209ec232836b0e121b0411e80ea81e7004406f81a30312004c00681390322230c454815d0606172402f80f310d9087600880df03460624009818b043a08ac1278139032108ae455822b10f5093e1a7809a848f098c779421d90fa08ac45e41918022037c497893503220b3c2e48ed6838b079c75e8ebf03461b9474e4189925e0ac40c441a383ce091c7634189843a3c3a0bcc047028603ee07d888e815f011c44780af028603ee05183d2815f03ec0578011008e037c020888f0026079c0c48ebf125e3ac443c8851112a058c11f823d11423b94704929102f2149c1e9847f01d106260578011008e037c020824f0312068c43c88511136224c2a8836703ae0ccc0f383151d5e3ab461281c1058e08e488a41a3862a098c7574189912a172446b40fb815e004402380df008203ec0c481a3038a093e75c8ed7062a2254124c20f1179068e008804701be01042b681e71d7e3b9c4978eb1034621e44288163047e228477286450b6107160d181c5110a08ac44d41c5838a222411588a2838b079c2e18893054206de02c88908347237c44a85c311ad06262b783470c463ae47738ed70f8a3c4207dc88f008e050c051857c815f004402380df008200342b680af01f606241a385b306ee0c8c1cd8349016a068c4db857c8347003400880b501be079c0a183ad1c1238547028e1113ca380a0c4c01101be00343a780b50a1e050c1d681888323004406f889b10b2209c087893481f7223c07cc4f301db14bc05940dd89f2188c09c854e815f0f4c020804701ba0e6c1a481b7015d0376447804700820c8c1c984f723e60374057c01101be003405a89b702860eb470940a7859e059a020c88f015e0104051c4f7090202ca04fc8551186030c44940418afa03ec057804101e203e400680a70796028c14b8237111e15bc0f384df016613d427c809f0c0209c42ed858d12de0f4c22d84cb09a6134419a86af0d160b84361819101da099c3c0878d113903b646686ed118a207c2b388ce808301042c186a50afa0e441494041815e03b407d80af0146029c14b8089008e223c318893f016613d427c80410b06003427c84f509c20f2c3528b6f0afa137c2ed853f0b1a25bc0c981a311da1424477419383263d520d1c53f07de0cec0d185410dfa0ec48e682f511ed) (ReplayFast.packedGroup 6 0x8f482b43598486202a1abc02b12790d562af84b906a70f741e4847122ed0d461f08b5e869b01044bd434786362cd48d485d08127010404940a9815222b40f04085810a1f921a1c4d301650a663b882988483135c12086888683006c204433f803e00646c9433d8aee3bd219dc021003a358a19bc02315550cce2bb8f08864f15dc8624323886602ca190c973063f0c6c18b900a86270c5c05343118622007c00c8dba8623391400d8d6c861715dc7fe42f99dbe098483342f79afe09846e242b380360aca17acb3d0e410bce562871116b50bc628983170c260c5c2898b770c2a2afa176c4b907990bae8208ff320a2046c7dc42e9847e1c8a172ce710ae639b2171c2d1062a059a166c5a5083a2e02165c5e513f50b1e01187170e721ae44e99166857f01ec20f88cb03dd0aee012893c856708f4172429f80463d2214ec6ad0d721dac14cc7612501073e09681ce81f745d407d859507ba02ca141c28301650a5e18d85d0852b0f7c26583d4851f098447e86d300e200dc1b242878036007c6b5427984f209de01d827684f309e474f80351af109e601c803704f10a1601d80391d490a0e1ef89f284fb15d4835427b84f6431c28c90b484f7145428b90be84b3099c12c4279806236a213bc037006635f212cc037151d095618a85d0849f15d48174247a1c615cc87242318aea435a115c01f1c1508762ba8ece83c715d47aa40ad859e02b20ebc5751ef507162ba904c838710543ad41c180f6276a0dbc1b7048e3b3a0dbc26104ce41ea0d5c41d24ae0ef425283d90b2d069e707823d1d850686036858e833f0cdc336419580e6295a06ec02101b906260c481a282cb05944954193820e15aa0bec54b081505e61ef87a082cb042c563408b894a022a0a2c07b1515050e0378968811f0dbc047413580461cba097c1030719049e03d823081f700b418540f18bca1d12077c5dd0bfa0d4456240eb820604ea072c16f087e092c09286a10af646ec604802f079e4a342b0857b0b6d037603689a68177008c11f87150e4e44cc0f9823304620bc413e82b105660d7c3a140af80161f8a056c2d320f9028e1228bbc811b0034035c0af00c101460468815104620a44bf883309e22092023c2ed05f62332020c88f0082011c02880ef09ee2d82023c06b111e02ec07280ad00d601440208047111e02cc077894d0022028c3f68580814715b4008840f04e245dc1e983e701460372072c0ad00d601440208047001a00442b680b301de120c4a2847f08f603641e5840f04e2037206fc919047a08fc70840dd801a0044058886910f2226439a8800815b02cc008804704b6039406f80ad00d6014402080ef01ba11ec4a640dd801a00442b6840f01ba02c424083d281bb003415f80dc81cb01ac44780bb81a61c32056c26101d6099c0288041008e02cc0779095047e213c07280c308ee2212035c06b04b601440208047111e12fc00980110ada02cc077893f125e02b405d815f03c6140429180fb034616f47868f0701e23ae207dc0130022057c497888f097e099c0758261059a401484a80f18916481c50140eb84ce079c07540bb808e01ac12d80b3127e014402080ef111e003400881e70176034c23b847101620f2c06e80e504ce1fe411e824320b9037612d81a301e2037411e888312a2108c2148eec817702b4023806b04b602cc49f8051008203bc447800d002202ec1ec80a308f2050c05881a301e203742e188850e4a024447840f19e1a3bf42fb8974817702b42e6857c815b011c03580b300a20104077888f015a02ec078857b024d03c60068011111223d491c80d308ee0f2c058880f01e202443fc40bb84b624fc09740ad80a2010407780b300d6011c44784f304b624fc00680110ada103c069847708ea0f2c05888611112203c47a80bb012203740b2406b80a20104008856d015a03ec05980ef026a01ac45141358166004443c800d026a226c1f984771132200405885930122263209ac5cd016600442b68449081e11e42be40fb808202b40288047016603bc0d0893f01f604be92d812988f20f4a07dc80110f2003400880b1113202443fc82bf01e302441ff894e815b0144023856f002215b4138828f01e609bc492867301661fb407b8afb01b1026e18a83c4811b075c0ed88148117022c35f85ed116d022e2f986be80a3022c02882ff011a223c3138582812b36242ba8d7c811b022c49d80508117223c028840301160e4c5d281548117022c2b6856f00a202ac1b886590cfa19841bc835b111e0104023800d011a47cc0d68523012a16cc3ec84830146160c8ef80f108b61a12046c08d012b04d44b5408d801a004405a874d011a02cc27b858323be00f403080f50172025426882e0812b1384009800d0022042c2cf8753028a1b9c91d808f10a21e5c33f408f8aa6070a046c56d001a004405a809b0159022e028888f008e15bc00980110ada0e3c16d82dd025e135426d80b3011e0d2c1ab86610316149c045808c811f01441c782dd111e0b6c26a80b309b604bc2b7856d0cae196418f8527011e022e23e84790115023e02882dd111e0b6c26a80b3025e00442b6808d881e034c23b808a80a30104006801100a2023404a80b1016a11dc047845b066a223c8f98327071e11140be408f911e014400680410022023404a80b108ee02cc27c80d30302)) (q (ReplayFast.packedGroup 6 0x30c053809f008201742b7800d0022114c13881df0166260424f89fb0d1e0b8430b8397017a1b8444a8113128502f613880c3017e0f0c05e82670221030e05f80130702029c04f84530685029e138809f08b6030c04f8473001a11c41e5847508ee0e74002804100ba15bc00980a705861a2417080f902ca22f4449817d82fa055a099c5750179029e1cd80c3013e11cc0068471079611d423b839d0082017407c81a3014d03e61ce80050082017418a88df11ba04cc46a40c3817e027c23b800d08e6018423a81e703a20e441c9817e817f004c07c80bf0082017413883a7112a030c75782631d71030e138804100ba0e9c04f80fd08ee030a0d1c041001a0f2c1908157000a093418b861902fa3aec0118897113200e419583b1143905f618b82611d75055e002804115d902fe020805d000a0c5405f809f073a2374061847708ea237c239800d08e20f2c46a81570267201c0208271112a03f40db826d083e107428c81331db9055e00980f9839a1d9c09687de817f001418a809f008201742b78013001a02fc242879103ca02cc2dd847508e61d8c1e588d511be234c44a81b70762236424688db09c6055c25980f90b8223920abc005062a010402e809f0ade004c05f8791016611cc46981e50b76235400683cb0ec622540db83b111b2123446d84e308ea237c23b880700ee004433f80fd0a9a068c2c0821705d224dc21383d0817f02fc06140f9800a0c54020805d096607343b388e50216055a061c0b309f225f205fc041002215b429489d8813f02fc00283150186010404f80bf000a0c5c75d901d089602f206fc5772055030e020809f017e001406180df07360c5c07c8eba81bf010404f852b018623ec05f80050ade004c25084a301be3aec80480f984c209c444d40df8082004c00680110c7218dc48088ff0352158411d82a11161030e05f83150009027e2b680110826027c06f856d002204a420740bf813e010402e80110ada235c061840f04e2225405f83d681bf01042b78013122214a205fc1e70efa13e4191843508fa094c403887f017e037a061c39d00260044020805d001a03e433f88d7013e23740be84f9016609c444a80c304da0fdc27988d484db0dbc77e417d84e2010402e80130ade128c1cd80a7912a098c05340f9839a027c09683d6813f010402e80f9013e09b4138817d11ae225432a839d11ba173c053c04100ba0984053417d81f205f2136c041002612cc09d81a9027105f605e800500820c5418b901d20123aec131844b113502f60028041062a0c5c81440a79d723bf42d48f12813f03e4020805d0026003400880a7013e1b8405e852b11b9055e0be88bc817b010402e88d7002600440e6800d0cfe02f444a80c30a0209b41d588bd021e055c2d48ea48757004c1d5426d91ae225406180411dba098c78940bd8a02010402e81cd04da0ee445e80bd02af0014009868902c902f60ab91f31081027e05381cd01f20eb41e1809f0772004c2b785010946128427a800500820c5418b901d1d76402416788c310aa0fdc05e88c1100a11f4059409f878614040e680050082004c18a83171d76402416783ab013d0f0e0028315000a010418b8fb4875b073407c83ad0e260e7447d885f04e2030c45043ad81f2010429583ac8223044444f43b982aa49221d6c0a7039a004c415885f021e23241d5c68905c1029e07c81cd07360104296800500ba004c0068011074e237433f80a70756146428b8fd906263be21d5c3ab0a2a3c2c0d88fe287573c0c0d88fde814f010402e852d11ba0e6c00283ab1f6a029c75d43ab87563adc1898fae8757144c7d680a71d690e9e002804109250e6e020852d000a01742e288dd062a2bb207cc041002215b420980f90a510e5e00284c91e123bd41168eaa81f315b4008840f01f20e3636d83d2863f1e0445e4005800a3d4c1318f6c81f313cc0594005863e0e3400880050ada03e4207431f808201741cd831f071a14a444a80050ec61f6a1cac23f047a398a1c6c04100ba0e6c44a831f000a15bc00983d70ec614a405986db0f2201ae006858300d603ca1c5c899113a0ec444b431f808201741c58005063e15b4020856f091e24bc13888a1112a27ec31c868f114d0c7e00280110ada27641c5804100ba123c0ac831e83cb15bc00980110ada079425140058716010402e856f00260e5c1ce800504ea15bc00984a109ea0104344818f063f1a3c4978271114e228431c8894800b0e5c1ce83a707160e5444780d3000a172c1d5400587160e9c1ca8397073a223c06988eb0082017446e83ad071a0034002815901660c7c27a84d30046240c17083b1119215dc10990c50b0a404a1d5c92f04e222821d3c041074e14ac1d543a7808214b402e900d074e09ec46e439787a60e5c1eb43ad8716010402e85a91ff50eae020805d0ade004c83483a705861a247e782e1217a0b5445e43a787160c6c806439d808214aa1cdc09d07150e562898519201d0e361c5804100ba079c7f885a920810e2e0208a5a8703199c09d42418bca09021bac7c1082a12941fe91a123f90a36651865d04df12fc224841884a30a34137838f04a10dce22a80b286df099c1318ed086d7120c06d4365820a45e21b1c68112350d86340831912350d76066806082f300a40bc41b986ba132c0dc435da2ee1f6a1acc3591cea) (q (ReplayFast.packedGroup 6 0xa8407e404985c215f423a815880870014009800d0022079c021815500d602142c182ff04520b6c1ae81810179010e04880490086096c00280410ade004c00680110afa0154059862309f21a4c1ae818110ba02f61c78aa48123024425a40498122012425a40658e7602f46e24063834a02aa024c457016613e4048804304b60104006835d00c60124347838480930e3c05984f9030200f40f38377057202cc27a84f909c202e40028153008215bc009800d002218040d68679031a02fc242851f026e0144023814b01861b9c024923b0d522342031c457016613e40068065012208940c0835d007a13d427080b9000a010400980110d2202ac1978063068a0d2c1a4818d017e121428f81370a7e0334028c82901160142066c00502a6011c06180e7009220fa031c457016613e4006835d000a004c031920a8187004c006801110c61a5c3cf8864817f01042b6848f0a4902460488582817b1cec3968da88123023c1c8804304b601042b783030afa015434980b30c46138427a8091013e029e37a8a9f0a35027e1cc80410ade180433c808f05ce233445e88a911a2231446783310be218d429c86c681233d4c18f8f5300820c5c7b1406b811e0dc416d404986ce043c0de81488087010c024806382d20104292805f8996063a024c0d5000a004c048920a8087010c020806b1126115c0ac868f114a229c3068f608087010c01e805f017200140a98041001a012444a889700c6206c1ae84ef10a2229417d87f5114e1aa40cd8706811f010404f4063817200140a98041001a13e405980c308ea11c423b81c9030e05c4451806310020c94450883b0a6a0c1c091832f0d05012600680cf00c21e54031404388ae01ac020856d016613e4047848f0996010c2928091112e206c449873b0092011443488010536477c04fc39107320c92048c04101aa0e22047c06b00be01042b786230dba217444a406b808213140358371064a0e6416d406b811e05541708085008206a405984e109ea1334048806b05c2181c44b88a51036200417d846d008a0f6a048c0b9000a054c02080130022033c0668101112e229c428889d2416062c04480a50d52149444c838b0e0a0fd423385370ee610aa047c2e1010a181c02081a9017200140a9800d06ba019403081f908ee0784452881b114e214437c82fb0d5212bc316408589f2015a02fc3090085015e26180b2808700140208013001a15b4247818f08ae132c0ac852509f20b8490580d5019a0d7444b881b11262004022873a800b00140998042800b010c002831502ad0156008847506d5010e02a83d700aa010c499804100ba010c45e805700820d6c1b4869311c9015e020805d0086238402b882100aa236c45e861105de139404f80050026017c09f80d5019a225440381dd011e029c13f808506e6024445540a780aa010402e856f00260e7413a839b017a2372048c4fd0609023e0f3903b04c64182042c69d05620abc315405f8082017402a88db008622f430880850dad015e020805d00aa236c45e8611010a004c0a0813d0dad010e042804100ba015446d809f000a004c006801103ce015c06a80cd06f6029c44a88070d2604ac13f88e50dc21a641b6808f05ba2a6417e886f00be238449488ab008606ec1578dc0811f01040484057808201542b7805713f6004c18082e080af01540098011013e0e441bc80d7011e0b8409d8057017e13fc2c140bf831e027a047c041011d029e170856f08c61882042c10b008201740028085059e22f4170809180aa023e2b789fa810b02140b4809e810b010402a856f002609d41cd4055808201740428895013e023c05980550906120407b80f30b010156020805d0122235c04288950dba239404f80b90026003400887e701b2201c0e5871d025a0a4c43786e111be010c2df80548123023c059845d0082017404288950dba239434c809f0172004c006801106e6034c23b847508e2231c29588d3100e237c46a867f11ba077414585310aa6024491f84ed11c1024646a856d03ce0224048874104a221fa047c04100ba021444a84f909ee01ac020805d010a225436e808f09a615bc311838d0a9d023e020805d010a22541bc81ed014e0a42042c09f0172010402e8013001a004412d8085035207b4472867f0186138427c86e111c20bec05f82e10216023c38386eb028d02fe042809f04b607b449f8158814f034c4c580d309aa2a642c1408584b6027c020805d010a208427c80a70186073c0598383017d030e49f80b2814f010402e8248810b010402e88bd04b6027c002856f00260504053813903961a4c26980b3010a02fc29582d111ba188c05ec041017a098c8868519204d02f613190f0814f010402e88bd000a004c0068011014e043c16782d30cfe118c47280bd017e02cc26685c7213d02fe020805d11ca096c04f80850a5623742e786550b82235c23a88de810b00442b6808508aa11f406d40bd813e15b4247839a814f083c78c409f80820174009800d002202fc06181cd01f21b8433f809f117a043c1388895126a099c13085a0813f03e4020805d01860ee444a82e1013e02f406988d3014e0034008856d033a10441e588d50a5212340db83b111b103e605e80c3014e027c00283c3062a03e40ab82cf08a60564138811c81f30014020831502f902f600980bf0cce) (ReplayFast.packedGroup 6 0x594288816503360c3c29181b5089206b40368087090a067c51c8e85007209844e881ab0d5a1e1c0d7919b090e1e9406384bf00b6038c2ce8dba836b01b422480871d7e40fc0108b010243098401c83c5024206aa0cdc19b02ca285a0d6c58b069905960fb8164832f007c11e806d05561ad439387991d7105960cd81ad037a071c19a8197003e006c218817902c9065e0cb81c9036a03242ba8e34832f0cd420a80870a46072c2188179039216e413c8197047a01b493e41c7838e073e00b87e2838f069415581a2837b06b40e3830f066a148c0438449086e072421881cb02f20a1c0de8e331c1239941ca819483970cd4187811f08e2244a0e4c3350862047c33741c783363ac40e3801f0349071e1558e38837b01b411e81bd1d42247477341bd80da01a413081ab0e4e06bc153822e835b06b41d181bb829605a20d6c19b035a021c52a41ad83520c3c291844916021e940d780230cb606ae039803904c21b420d4c19b14a906962ba8e3e834715d475c419f937a26fa0cecec1004238120cdc57502923d2a0c8c0eb20c106360c68f48831f0cfc70e418d894a248c30e418b81e644020c4cf9f019e3e820c3c0f32161060e0d383411b0906066f98b371be105fe35a872702fe17a42ba8ee682ff3bac5158f1082fb0fac5b041658aea35ca0aec57721c105562bb8e16829b008c24286c3092205540f84149829a052401180fb03ad053e11f8340829305340bb80810292162c0a9867103ee07341388159029e09e40ae858b069a15d486f8559215d0576516858b069a08640ae869e829f05dc1f486710abe162c020859d0eaa13e406587a316be0b8411385fb0876193432486530b6a0e140a7414d829a006c00f8165033235920b2c01f00460e8a0a6c1f7029a05940b8c035007206120b2c1f700ee05342c5834d0aea059478785591dcd05960ae85591cca0acc6ee414d83ee05242c58199029a00e41a6816502d315d47794165807205943c287150aea384c11e867b03e5059601c869e829b05240fb80770d6a28b43b087870b160d340a681b702ca15642c84165834239ba0a6c58b069a1c9c0fb82d902ba3c3c0a68e1482bb162c1a680eb0aea442417190ca82b7098447e4159805a10e456880d10795055e168879a82ab1c5c230414d847a1e620a5c01f055505262ba80ed03ee3c1c07590fd05c6430a014c0290029051e3b884c08283178c047413f804a005209ec037053904ee2b98f38827311dc22d413785a60ca2099c76f16ad04be52a8f2c825b0c5c3e8412b89ae2cc2091c2450681047601a87dc822708f41a0405f83320f8402f41118bba291a087c68504de1672080c2b1095645b2033c06724a10016002835681ff001449e40fd800a1eba04cc005013103e60028aee81ef001493240f5800a44a2079c005236503b600281f481d7001428340e7800a25da06cc0050e55035e00291fe81ab001457540d3800a3382067c0050e0503360028728802b001400a40cb800a15c2045c5a50ebe022a061c23f014902fe10582130dfd02f6011912f04122f9205dc575203d029e3ac87ab0355029620e802305e6129416692270cc60aa45b6409f800a46cc2f1811909ae1d2c312868d0c86113416d409186a603a2047c005235d014e2a28052811b016c807405589b20152028c05107a9022e03d80ba810b00e4554406b883e056a032c00513a9018e2558023056220d434340618562011a02fc0050bba238c2c1839105fe0c0c3118b6d0c821a4a02bc23f130501562f081050639014602f83d2809300bc3f140478036086c16786fe808b17942fa4043800a268a020c0050575004e03d801703f500360a68060800b0014006801308fe0f4a009c00d07ca15f2006c00501da0032008c6030d6100361eb800580220034269800507a9004602b800588e602cc006800501a613fc07581c70026060c020856f00220bf44fd82dc8023034c009800d0306001427f812f01d6071c02180410ade00440478adb123d010e020856f0dba47a431082dc802313ec2b78601001a001406984ff01d6071c0098183025e01043498621089e0e6433c80110086022c35f85ef1209010e2b786210c02011c02180450c16227a023c56f0c42180446d89291f490116022907104c23ba2022c041062e3e9a021c04121a20c5c8874011916a22ac4598891124e22ec45c808b06be14e40cf400d801a034c447400d87aa160c3ca805709a213d4270855f0092010c00682b7000a054c020856f002600440f38045095200f4030808d0afa03d4044805108de074c1c782b90c0219e402385b900c602d429f84c701961634035830c808f15bc3008005002605cc31d80a5094225c40538753117e23040238467073d014602084d1008a12a4347800d0086157c03080f501120894046803d09ea012415b856f0026079c02a830900ca0e3c15c86010cf201441d2863b094205740c8808b0f8e18742b4841b0d8601cc2ab878c80a313d4270800502a601040098011031a018c29f8051019601ae023814a80cb00140208013001a004405581230692063405a806389961d1a02ac005002600440c5838500c5011626884f509c2157c0248043001a0adc0208391074247a4047830303a61a4411380ff013e019402284f50ade180402a84cb02b9011644b881b008a200202ac189125e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce144913b078101a62c380f3162500fe0408a42801f051c01f800f00d20526011814880d3196c034807900721ae42ba80af012642bc57890c8828f020401f800f020a0a140be8147004602bc7ba414780e21ad439385750126051a08ac1150d09053651a8de4829302bc0eb41319602016c85a40578aee363201fc00f0102015c01f801b006a179c04880931d1a01e4745829d1d2100fe02b803f1aee015c00780230122167426b833c807f015c0078081007e360c03c8d830bce024404981191b02361c13c829c807f015c00785e7007e1f3a02bc00f00ae04c401180911241051e0ad90ea8263003c0408131028e024604980910962459405985d9237219720a3c00f0aee00e403886ad2242024c0a3857502b643720a3c0710072179c14e80930bce032c4e784d70d12193c31041318bce15dc18e84d71f15023608c8f1e80d301c401c808c807f066401f405780ae003c00b87e30232024c342844900463c741478f78807f135c3aa803f093d015e040800f00ae1a142248068814715d47e8406980e200e413081ab078a058c8c1405780e200e435691210232024c342844902b6028a007c00f0036015c0348d8500460664777406980ae003c00d80810262360c011801b00d23602098c00f00ae02040118199146a3bb202bc00f00ae038c00d81991355038e011823080d3005c91081590f81015e00780690bc6006c0118081026215d4071808f00ad04c600d801f0046005c0a980870262066402f82de80d3003c00d801f0046005c0408af70a2a051c2ba80692442066402b843f1ae5051e51a801b004637a41718590826348840cc843f1add038e28a801b0046005c130815b047e1c9c102914108921a9c20a868524423792043c57521a901a6130823f040a11248c886851bf5015e86e81991bed009685c855921dd003e02b80690102003c0438f050a0a08fc7718315068209cc6c282170049021e04785e30665015e0408069010e038c02b411f8d762bc2012c0250d0a1f0c13540e380722aa4393815b0ac9015e02b90e6810f0204034858700721414079826101360c9a034c08700d20204071817702d2047c01a8ac30aea0fb46c4411f8b0a15d420e8f0c81c73bec03b823f0682360c2ce80e30d6a1c9c4ae8ee081c70a1426e811e810f0204034858702ca0d340798177010e00d456183d907da36046bf8d8d077e362a043c58701e601ec0bf406980d2021c071402d805a1f8a091d0b701923f6a071c08100e200e435a8727028d028e5498fda811b0c545594069810201c401c86b122d21ad439b8069029a052a034c58701e60d34034808780e20522034c07100721ac48b4800722721ad439b806922b2156487a4069a1520b6485d400f8102021c07180690146003c782808d03323612046c1231c1d003e051806901c602040cc8565011a2bcc211800f1355028e03480e3014602040cc83e1026200d45618d828263021c35891690262053470641318d6245a40bc813102fb15d477e4179829a3bea0aac199006a09e43da91911b19028e03480e30102021c01c86b122d21ad438a85750146053473940a38332053487580a31bd901a6034812182822cba034c0e30102021c034812102820552090c0390d6245a40a6812080d3038c040806902ca05de1f08ac282cb050408f4159894a070a034c0e30102021c01c86b122d201a40a6d1430fa501a603487370297161c1a680f30aea42e487885d521dd038e04080e31eee021c0dd8e6b1c16052601c82ac8263108c2c241218aea39ca08fc5771e01038e07180391d1e00e404080871c0200e408f841f0a2a125c74a832d094a248c7488a750fdd047e01c8e8c81c7038c04680e3023e020404386b90ee23a3c3c78f90823f02047c140e38102021c0718121023e4672090c0871d1a1ac48b486b50e4e04c4090814782b63e12098c49b091104868d38922823f1ae40a340e38a2a02ee0408b0c810f01e40388a66810303b40408087154502362ba8e76810f07dc07680810cd202040a4808701760cd421c8f7701020524043808d00460204064811f1e410236771808d01c60cd421c90aa81c7162c0ac9014811b008c05d8a7700ae4302043c08d0a460c3c19a813101c602040438eef1c1e01b423880b302f2060a071c081011a148c18783350262162c0a5857701e639e2007c245001e028a046c087029202340e38eb2811b0524043808d038e38ea046c039032d021e040808d01c6053401183350a460c3c0988087034e383c753806d123a3c1a043c30f066a148c0988449010e008c039805b0241053619a8523061e29ec098c1070261038e04681490046038c7018e9b047a01b448e8eb881c70aac0d2408d811a1e24187408d82920204046814d01c63ada0a6c081029202340718023055638f2046c1050119038e28e85e72235020604085770aea0642040c1a9061e116407181a9066a10e453b8165010205dc0be89210b2205a44c180c9047e3f52040c335087229dc040858b160201041a680230336086c0a6807313a215d41a08219047e44120cdc279004612141608d97045a0b1c3e3846082cb038c08fc67102ed038e0fb816501c6066c1878523010e11240da8e0500e6047c0e58121002e0adc65141b582ca183c0b280e3033606d40cc818e836b01b41878449010e148c0e5812081c7) (ReplayFast.packedGroup 6 0x1dc04d41039d963b2476383190a320d8a05dc4d70175040676f8ef31dea0d8475140e984020a72071c73d0183080414c40bb817625e205fc57320f902ee514845a810702e4041408589b228a422d92008107020c05d812f062a021475e903d092a3eda042c31500f6021413c859d0d0a135c22480bf1f9a3a7c7e58519172e04cc0608615132902fe01b8edd1db61fac5724085862a01ec35686f1010a3f3474f8519021a05b2042c559010a2b04071812b1db1021685080851dad02ee04180bb00f63af481e8fb7197632dc18b8037078a1ad411a832904ca097c393873705920b4c11982a5067215e45aa40bb810602ec08380bf0b3a0c7413c85e501c502fe26b80bf01c600dc30440e3817e02f406ac573214d02fe2b98fca817b0c5c03d823506520b4c76d40bb8106041c03d80bb0b3a0c7413c85e12142373c096909c8177135c7e490a11dae427c01b81368107020c05cc4d9145248041fa845a8107020c097808d9d9a3efc83a808586361252041c1071eda011450640699d9a00dc7df40618cba116c23a9164809b37cc0738e76807f02bc02d8f768027004c0578013007e04bc083804d00c2016c118406180262c040eb403f809a00fc009806100d202bc05e810500f202fc0498083007627b41008085013e3f9a042c2010aee3fa2041c0930d6a17a404d872704c6280c883809f220901a6009803f009a02bc03080e3017e016c86c806500d200d437b8de280d301e435a87270bd202fc51580e880c302bc5808085003615d40a6404d802602bc7b28013009a018410080931ed501860a38ae8809b004c057804b96023d9201fc013015e012c0098081007e0474097403f82a602042bb804b007e004c0818b2302121674026831500ee155c046404f80463dd2026c01b1b35012e00980af0102004c58080868053160c0b0857e8027004c0278060804b15dc79440138026009403080810052012c00a857501aa38aa025c1cf01e615d4016808a805300a400a857501aa39ca014c0830052366a009c0610026012c011810080970094009801f004601a200ac06d0225004e54481d7023e02ec03d8061004a020c05c80f3002a1e7401a821b06821ae4355801324a208e42ba8a1d0d92142c2818417094e0ec4026804b03b631bc91f40698aea01a2061c03b00da030a090c6850892049a08fc0bb01e601842ba80e71c5503ce037814301871ad438a8144804b009400b87e300c2009400f80230202039c711402581860244040812f004a030c57981990aea03cc01a8df281e7430c05f80790d6a1c9c2f480e981e6430c50190f881870184061804f809e0142061c0e9025e030c03c8025023e378c01a90ab0136098c86b411f804a04bc08f8035024201e435a86b90e4e2bc487c8a2b2181047e6ed811f017e15dc079411f9be2047c0c040e9804a018407483ed00a208c2074c061025e030c01280e90d0a0fb4073844900a20c5405f857701e60d64505841d151903ce2c38065031503a6061808100c21a14073844908ae04c404980e9094a0ad407984071cc504c6342844900c2039c0128127a1863984131841f047a1fc2061c081004a15d487485e70bea166a012c025039e04bc06180250046018451a8101802e03d418840c3804a007c011808101860182012c12f004a05dc0804123862a1ad404d873716a504060128a51010a04ba05fc559056202fa042cab1062a14540918101146a1dec4d98084820304042ba8577220a050488441238bbe2ac42ba8a350ef6023c6fb80351459021603c80851bcd00965288081025e2ac4091857521d637b403280350049048e040812f14a22ac423480610aea0fb40738e730aea43ac7ee8065037e43bc0ab90f081873dd40668e24810b00d41564061810a003c0978061020e3a3c042806100162c043f18e8a810b01840a48084817b008c0eb40858102003c0978061020e002c05e80c30fc62c340428230823b041c081c13121a5030e01c810713de2aa4393815b0aee430421690c4817b01cc040800f025e018405e8b010072040c35a87270aee056c06180c91faa10b47eb40bd80e62c0401c800b0d6a1c9c0ad87e3215a15dc2c3818680c3018400b87e300c2006c00f8023001e04bc2ba8de500d302647364061817a0474034857700c201ec0aa81990d6a1c543e481410f7a08fc5de818480c306640408f011b061ed402f8ea500c23bfa08ec0bd00d20204061c26100e600e406482ab0d6a1c6c393857702b6048c093917f018604740cc83e1029605043da8b46829737e40b78d74824700e435a8737029643b43da8122817b02f432d41458342081c0f741438422082c17a8142817b020458680bd130608fc2bb8144823b01cc08e41459efe05047bc40bd80d202161308073007202144c183c50e3602f4061c1eb05420852034c00f025e01a406180d503320a1a061c01b003e008c6eb80991cbd022e0cc8d7280d301a401f808b1dce3b9403d8263047e051439387210e1e2ef46bf819915023b7a045c03f00d2003c097808b0186024453d40c380ea2b540ad823f0e421aec3878bbd0186376c6eb85e70531030e0ad872700ea1a1404c844915021ec472f408b801e18c458980750186022c0cc85752192053c6ee408b8aea33fc68090c9215e432c255808a8187017c2ba90c9018642ba0a3c141064d)) (q (ReplayFast.packedGroup 6 0x438c8148fed0046030206ac0d51dae01143e740d581aa03840118b491eb9038683d80e1202e147c344815c81c341ec02282e321c1035685080d52052147c34485772219035602282e32219030601c80710d62454c2ae910b0256030200fc04f003e035410e82010aea3b542c4857301363b6a06ac01f001a08340f18575020a035478c40df8b12026e2f280ca803f007c02280558aea182200fc04f0136007c07c80ff008a03542ba91db0ae62b7c0ea8fcb00aa428a06ac023143d007e04d804f003e2d247aa401f803e03fc02291da8137013c00680e1004603e4022809b01be402204dc267013600e406a40e18aea41fa05cc31b078902c60388319016203847a740b1816202e414f86810bf6140448d40e9862a0382027c00d000203a40838105025e291455d810114c601c402785d30632155c7ab410182fa3b42074c001008a166a070c03713ad01a618b89e8801b03b40008a6300263d5a000c001001a038404880690f6e075c00140e189ae1d541c340d99b2e0064710400d8002024400640d19c5600646d040bf831e0cfc00d8d6480af1c7c79f400d80d2003402b80bf1606264a05fcf6500af00340348057160602c202bc069002e036402b81191e523a0c78c82e31e29015e034801701b219ac02b8fa10aea3d8202bc13b05c6015c7ae40b99efe008c7a740ada162402c857906705aa09a204fc1a31d5d027605681b11409015e2258258801b01a43db91911efd000605f800080071edc7aa4001801a13642ce800d017200040348017001a04b409881330fc21edc77b809d1d650006006800301722c0c0018069001a015c08f87e1013e000480582f9216649c45cb40018002095a04fc069001a000c02b811f0fc2049c00e80010aee36d202bc00300d2005c00680bd01a2015c3f0809f003a02747fe409f9b6202763bb9141013d015e3db80e11b8d000e04e8056800309840018001062a2d3c1628365035e49c41dd40b1876a044c711409d801a13642ce4057801a02e40348017001a0434069812f00ae02c404e8023003a36e2058c0b105c6413c00d8de88163008c00e82e31b81027681f801b1bad015e64c80e8801b0034581809d00ae01a400b8d79003a1f8c751400d813a015c03480b11d3a008c0068ea280af04240808b03013a01a402b810282673b7c00e8d7e80af0cf400e805682630cec70580191b01040e6be801d1d9d04060588101001b0f8c034801707ea0f4c14a8139001904060348017013a04c406c812f0202040c75f4101813a01a40118ef70a320402098c19d004608aa058c09d016201a2096c12d1af6008c6c0412d8036007476040b19aee006c742409d813a2c0c0588069002e04b43f185771fae00746d7412d9e3202c604e8b030161049e2bb90b1003a377a058c0b100d2005c3f1806901c71edc7b240bd9b8a007483340b1813a2c0c05e80690162049c2bb80e2824f00748ec411f8aee047c6f480211ae9047e00c801d1ce102f608480bc822f369400c8e2e8213073c03440bd813a02f458180d180d21edc83f40bd813a2c0c04e8069017a0344071c7b71bd10346034801d1efd02f6034800305a6034405e80690f6e371a05ec069003a038c05e8f3081c701a400e80e18032394204ec09d16523ca204ec0e3167e038c7b983f500d2038c070801701b204bc0d885190a56073402e809d1435038e03480e307ea0182071c0e31ea2005c001819f01b204bc0d883190a32034435982d308964182074d157205d038e01182470046005c00180e301b204bc0d883190a32034435982d308964382071c023003e0b92070c01f1c4103460d883190a322652063c44907b21d92034c0bf00d103062bb83132219023601c81fc80d301a40468b1c817f0fd405d40b9a40203443f440b1823e328a046c57700d1021687080e9220d020e1d483bc80d301a404180910162419a041c08300d20fd40428fbe8107042c03480831d9a02347fd810720de1a24280878281072c9c034c0691606020c08c809104f202c40db907b01363ff408b80be816301a4581811904f2024c2f3807b0d721ab4074877123363f1c76a9095024e099c0ca844b15a61e3c80180c7046e105472a80e100fe00ac058408380d2020c58180b88107020c08c8fcd1d3e0c5c4f48fc8817302e413c409fa4021124572408380d22c0c13b807b0d6a027c04180f101821ddc75740c180f61ac437986b90ee20fd406085cf15822bb44f440c184aa0f1c80240bd8056036204fc069020e2c0c0228083821609e404182d3021609e41948f628107429c05e909e80d3046404f8fbf0106024c04885e700f6030404180910232024c04f80e3025e179c09380691d9e042483d406980f60804034829c824f42545608ed481c74a24252806920ce270c836409f8106024c048811900f6027c7e08fc7083a080412091911f95027e03d8083012602442f3809f018340d48178ebd040204f204fc083012602442f38127025e030404f919101c5030618a807b0126024408c85e70182038c26b859d04f21ab42ac9121213a1ecc76c41278106024c08b919121323b6c084909e81c701e483e909901c63b6a060c2d3024e2f9415180370e921ce40608ece824f15cc3b4411f8372018208ec3af0f19024605780908227008c4de410d826a0c42009c1e9002504260398a588137) (ReplayFast.packedGroup 6 0x14e029914680f3144c8a3407780020d52004c3f50011016e000805a80e3290481b4069a29e2b4a030c51306ea488202ecddb1602375a02cca4120c5015618b8fa280a3157c1f88b5e809f02a46514031806227a2026c0590976015c548404b80da012c00c86b6809701b44dc40398d721e1c3b883e11946197425f8449090e0fec2528415079100964e689ca804712ac35e4017802e06fa007c0011512003a006c00d148a00260cc8b030011005e063817a80130034004804b001a005c0008a7a8013003400b8009025e008c012859d0d0a12fc2248f4100de004c20c8f72804b026471040238132000485581212085005e7a9800d960606640068017160a00340048f33002e0004012805b004602642bb8b230b3a137471280c31e3d00960068f74802f3d5c006c1991606009403d8017001a013401c8021083e03cc2ce84bf01423d4201cc04d0012005c012803900f6167434284bf08921064718404d8012003400b802500720134010841f0b3a1a1425f8449051214343b6877122d21aec2438013000208440ba818c809b004c28840398002016c04c812e804b003400ec0011511005e00e801700f6167434284bf089210647c0401d801a004c58181c4801b00047aa805b00f6007404c89cb001e00342f180cb0b0e1bda006c00d00f6043c72e400d801a3d8a00ec009025d0036289841f001a497c050400f80023d62004c199001229140048025001e00742bb8039160600240a98001084a0baa01ccb0320a9007601280090039009601280390046054c0278315024600f61098211169d00e60048087004b00247ab401d96064122007c00f001241dc08d8fc30b3a13742cd400f801200042d190e88013066451a8009000209f48614009946a2c0c00480170002016c073833700f2007420f9251001e15d410582bf20b1003e000800f20650076073803d000201342ba8e52801f107c03c823d10921c9c4ae400996060004007801d001209ec51a8001208641ac7718023007201e408a4009803a003c51a80011e8e01e4011802500a2146418c805502f606fc26e844907b22b2458780090eda1bcc8a987d702d64554140863c80ab0c6401180790002015476985571d4d015628c802300f2000424a8fc500720452028c0011f2d0096000802500a20ccc769405186321464011807900021a142248b0f23061db401c91530fae278484840258002424c2bb9102803b28d400bc0011eed003e51a801d0bc601e4000859d0d0a023c25f84dd0892005c00790431d86415c7dd9033083a06c401b82cf012e0fea007c001002e054c0078023211a3f14264873d15e1007651a801d00022a6a00ec00f00022bfa00bd0790026412a000c1190002135c447400d80420022000c00d00020172006c577166600064e5802500aa272c006800100c2007406b80170b360b3c01d85750652443200ec0510aea409c8708469004600748308b031bf50186006859b0122024c2f3803b00f615d400090e1010a441c00b802101fa39fa02ac5771395014600083e100a1013e03d80771e650036385800d016501160b980b6803f16242474009883e451426040018232007c04d809f003e3a4c00f8b3b003e0004022806101e20024581804f012a15d4767807715b1013e2ba8e9e808b007c0ec8055003f000400f8045009e046404d8ae11f61013e022804f023201a40518fbe80d3179408c84d700e20c5478c82610a662d3a027c119008a24b436b82e322c50116022806909ae0b2a022c069008a013c02ecb4d2199013e7b083131f510116000809b00d20024027805d04022b7c01b8045004202747b587931c410276169809d0f2610140b38e1e813b0b8c7ad405d81362b7c01b806900ba011604e857720de011483a409d80e203a202ec1b1000201a4085809b009e0b84138805d003a008404e80ad008215dc72740ad9bc202f417b82d506362a5204ec10b05c2026c02e82d3062a0734507409b8002147c083809b0f4e21ac24e409b8002064c26580b308a604a2027c10b05c20734027406981da0002027c271036e181c056809d0615000600080bb0b350026004801f009d01864568282809f0184004401f8372328a006c45324710026004800d01e2007c589906e808b01c413380b8803f0034004857501e22c52004c009003e003407881d88013007c00680f10016002400b804520c2013c08c8fbc809f0004829815f13ce418a022c01f008a04647924045801a005c064801f001a0114078909e808b003400b89e7001a002c004804502be007c8504045803e00047c3401f803e00342b980f11d2d007e2ba800d003e03c42b981191f95007e00680f10016002400b8001006e166c0af857300d2429a006c485001a013c00f80b1215e41bc04d894b008a2c4a04dc0c1040243242bb858901364332060d0cf1dce0304808851f0d122c4a060c577219a1a242808261068d02c600f8b3b003e293400f804f001a15d4058906701823efc082804516290306060820120da16242b9809b20e5030601180c11ff6147c3448b14818300dc03886b10ae61bcc83986890a020a5a058c57520e9007e027800d003e3d2c3198b790aea093c0608107020a08047f78fb7206a037c05840c1808a080a00fc04f001a007c06a8e93020a041c24280c11ef6008c7ae8aaf090a29cc54240c1a142))) (q (q (ReplayFast.packedGroup 5 0x5bc00a8e3080a301dc1a8404580663c6201ac07f1656116426883d30166054424087ed081a023c022402f80ea00dc0344023800a285200cc059000b294404b8023000a0062015cb011ef5001602d8004804700640288a510032008c2f585770aea3e640c48e2b160601b4121858b0126034402a927e80332c3401580230032039435082a90002019452880350aea00bc7d14035811207a47c080871eed00be03c8f908033008c0158065001a000403d857501263e4400c80351eda01744ad8e2a803300bc01c80610032369a015cb0d12b201240358a51001a00ac0eb80fd0f6e05c42bb85751f4210740118017014e1c647498f25005209841678b1a80d725640248035001a15d47158093084601bc9288f7a80bb00f48714029805207fa029c06f0d7900d6006875c8047008c01a80518f2615dc2ba801f1eda3e845818e930eae03445a48fa2806b014400080530aea15dc011805b1f223e7c7d08f99160608b425580eb0f6e36847928fa3006a05ec5a480dd08b200147004051800215d47bd802f00a1014e011805d00a60b5c002405d8002014c08e85751cca432404880dd006a3772029c0010aea42bc0178575215e014602883e105d9008e2ba8f870092014c2ba802300f6002452881711ef61edc01586b50e361ddc79c80d31e4a0b3c0d982a9011a3a4a029c575004600ac0428053000203d402e806b21a901768548b012169014e0428575004600ac029806b1ef5014e03d807d0aea00ac00080950d4204941258303057a0d3c02980b501c6105407a805d006a494485740958aea00ac07a82d7215d0216011802b0fc501ae02d80f480a701f44af4023961a014c03d8001001215dc2ba80230eae01240428da51efe3e940358f94810b045c0008e791cda35d474080350e7d008e004800100f60254024875d010a00f47188fa700463e0204ac009000201ec06c804901323dcc7b78f65012a3da204dc5e313ed014e2ba8f87000201ec00480490eba026c0298f791f1e12dc35e4053848600242ba8983000e00d46d040078486108c03d80070d5a14343d491210ed61664029817481371d747138d651c4638a401a899f24d5021604d803d010a436a04dc03d1cf502667308e691cce2ce472f40978aea01247bd40958a260312049c0350f39024611180290c7d006600c8e30811f116436280db06fe10f203cc513062e0a948b68737228201e41db803c810f144c03d8317054a48d439b8733228244843ea807916ae070431e845f04ba10ba042c02100f6021401ec07b062e00f418b807b0652083c1e24085883e00840069251006a37d2035c4ab006a01aa020c0410019) (ReplayFast.packedGroup 4 0xe0018006801f00040068f55001e06b42ad400f83ee09c4743858b001e00040068f5d0ae6099c7b080cf0099003e2c58f5d0ae6026c7b0400d80763d5c03d8049001e00340388025003600e43da8f190066365201dc03b0092015c038819907c21e2c07d801b16ea09e474380732256013c02a403b9eba15cc0138f60806f00cc0888f18805f018c7cf4007800e3d6a005c00b008100ae5a48a508053002c06640278092017a001c0031eb5002e00587e30056009c014402b815e15d40158029800200fc7b4402796023d5200bc1410049001e1d7890f002e3c644e58f3f00020ebc0038e1f048a02940294007883a0ebc4878201000e3654019841d075e243c571400781ce04fc01b8066800708041d789cb000e008400180411c3d005e20e80170049001e0028001083a001c74380291eb9001e20e80051eb22c041d780f71c3e01bc00380271b2a005c0229250805300bc2258f190b5a020a003c0051eaa3d64029800507ea01bc7ae8021001a365435e84a50bba10742c6822101de00a410f80ab0076137478c8033005e001a029cf551eb215a4029401b8036365202ac23f084100ee312837d0e9500de01b803b1d0d00f601e8a5080a3001404040238026008a00cc06f1c9900562bb8005002a017c1d9401580a20f8400c81991b4e)) (q (ReplayFast.packedGroup 3 0x40028051002a06641f080fb16ea02fc015865b0001000e00080030aea3dec01283f5004e01dc3e58025004e004c00a87b50aea0014014828d00de022c48b80471c69000e2ba80050046000c826802d00320a32001c00520c500060068f550002001c7b18f59062e002c00780031eb63d5c7ae85731ec21bdc6ca80311d0e11640bd8f190066046c0258f2d006a387a005c7b70042002c70f400f80023d640038f63062e003c7ab801f1eba3a1c2b987b31ec2010c39387851ebd003e0008f59000e3d8c18b800905e2144c03d8d951ec22ce43f98f5f094a177401b8010800f003c7ab8007002e000a003c00d1ea9) (q (ReplayFast.packedGroup 1 0x3e1c0028a15045a001c2bb85751e4a10947d04007845a01442bb85751e4a36847d08111043600ba001c001003a00042ba80031ef6001c5868000800f) (ReplayFast.packedGroup 0 0x2adc0008005142a00040018007002600243db8575007a3e8a003c575003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31457 : (runProg 6 (evenMask 217) (s31457,get4 s31457 0) p31457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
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
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h99 h110 h111 h114 h116 h119 h124
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3994,(R Z7416 u83 83),(R u1 Z3 1)⟩,⟨(R Z933 u114 114),Z5213,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1899,(R Z6052 u83 83),Z1899,Z1899⟩,⟨(R (R Z2996 u114 114) u124 124),(R (R Z6884 u10 10) u74 74),(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4330,(R Z7605 u83 83),(R u65 Z227 65)⟩,⟨(R u32 Z1210 32),Z5487,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),(R (R Z6232 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3222,Z7034,Z3222,Z3222⟩⟩,⟨⟨Z405,Z4646,Z7830,Z405⟩,⟨(R u96 Z1445 96),Z5634,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,(R (R Z6519 u89 89) u119 119),Z2295,Z2295⟩,⟨Z3456,Z7150,Z3456,Z3456⟩⟩,⟨⟨Z657,Z5056,Z657,Z657⟩,⟨(R u96 Z1607 96),Z5831,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6738,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3701,(R (R Z7256 u10 10) u74 74),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,Z7473,(R u1 Z42 1)⟩,⟨(R u116 Z1030 116),Z5266,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1932,Z6108,Z1932,Z1932⟩,⟨(R (R Z3046 u115 115) u124 124),(R (R (R Z6906 u10 10) u74 74) u89 89),(R (R Z3046 u115 115) u124 124),(R (R Z3046 u115 115) u124 124)⟩⟩,⟨⟨Z283,Z4402,(R (R Z7629 u83 83) u119 119),Z283⟩,⟨Z1255,Z5531,Z1255,Z1255⟩,⟨(R Z2134 u97 97),(R Z6306 u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7057 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z536 u9 9),Z4763,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1508,Z5700,Z1508,Z1508⟩,⟨Z2340,Z6566,Z2340,Z2340⟩,⟨Z3517,(R (R Z7181 u10 10) u74 74),Z3517,Z3517⟩⟩,⟨⟨Z695,Z5083,Z695,Z695⟩,⟨(R u96 Z1652 96),(R Z5863 u124 124),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2768,(R (R (R Z6760 u10 10) u74 74) u119 119),Z2768,Z2768⟩,⟨Z3763,(R (R (R Z7288 u10 10) u74 74) u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z152,Z4146,(R Z7514 u89 89),Z152⟩,⟨(R u21 Z1103 21),(R Z5304 u124 124),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1971 u110 110),Z6159,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3132,Z6945,Z3132,Z3132⟩⟩,⟨⟨Z317,Z4478,(R Z7713 u89 89),Z317⟩,⟨(R (R Z1358 u74 74) u89 89),Z5562,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2193,Z6384,Z2193,Z2193⟩,⟨Z3335,Z7085,Z3335,Z3335⟩⟩,⟨⟨Z565,Z4853,Z565,Z565⟩,⟨(R u32 Z1534 32),Z5736,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),Z6650,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3579,(R (R (R Z7204 u10 10) u74 74) u89 89),Z3579,Z3579⟩⟩,⟨⟨Z748,Z5123,Z748,Z748⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z5962 u10 10) u74 74),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2796,Z6804,Z2796,Z2796⟩,⟨Z3847,(R Z7322 u83 83),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4238,(R Z7562 u119 119),(R Z189 u67 67)⟩,⟨(R u21 Z1160 21),Z5436,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2035 48),(R (R Z6202 u10 10) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3157,(R Z6985 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z353,(R Z4542 u124 124),(R Z7764 u119 119),Z353⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5584 u124 124),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2242,(R Z6432 u83 83),Z2242,Z2242⟩,⟨Z3427,(R Z7120 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z633,Z4930,Z633,Z633⟩,⟨(R u32 Z1575 32),Z5796,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2482 112),Z6712,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3641,(R (R (R Z7225 u10 10) u74 74) u83 83),Z3641,Z3641⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5161,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6016 u119 119),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u113 Z2927 113),(R Z6838 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3875,(R Z7379 u119 119),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4010,(R Z7422 u83 83),(R u65 Z20 65)⟩,⟨(R u51 Z945 51),Z5230,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1906,Z6064,Z1906,Z1906⟩,⟨(R u51 Z3004 51),(R Z6890 u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z247,Z4354,(R Z7610 u83 83),Z247⟩,⟨(R u32 Z1219 32),Z5505,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6252 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3235,(R (R (R Z7042 u10 10) u74 74) u89 89),Z3235,Z3235⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4670,(R Z7849 u119 119),(R (R Z455 u74 74) u89 89)⟩,⟨Z1466,Z5658,Z1466,Z1466⟩,⟨Z2305,(R Z6528 u89 89),Z2305,Z2305⟩,⟨Z3464,Z7156,Z3464,Z3464⟩⟩,⟨⟨Z663,Z5060,Z663,Z663⟩,⟨(R u32 Z1633 32),(R Z5836 u124 124),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2713 113),(R Z6744 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3708,(R (R Z7269 u10 10) u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R Z7485 u119 119),(R u65 Z65 65)⟩,⟨(R Z1036 u83 83),Z5278,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1943,Z6114,Z1943,Z1943⟩,⟨(R Z3051 u115 115),(R (R Z6912 u10 10) u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z292,Z4422,(R Z7689 u89 89),Z292⟩,⟨Z1307,Z5537,Z1307,Z1307⟩,⟨Z2141,Z6320,Z2141,Z2141⟩,⟨Z3318,(R Z7064 u119 119),Z3318,Z3318⟩⟩,⟨⟨Z542,Z4779,Z542,Z542⟩,⟨(R Z1516 u85 85),(R Z5706 u124 124),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6616 u119 119),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3525,(R (R Z7186 u10 10) u74 74),Z3525,Z3525⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5098,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1656 96),(R Z5869 u124 124),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2775,(R Z6766 u83 83),Z2775,Z2775⟩,⟨Z3810,(R (R Z7292 u10 10) u74 74),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z161,Z4170,Z7523,Z161⟩,⟨Z1137,Z5309,Z1137,Z1137⟩,⟨Z1977,(R (R Z6172 u10 10) u74 74),Z1977,Z1977⟩,⟨Z3137,Z6952,Z3137,Z3137⟩⟩,⟨⟨Z326,Z4494,(R (R Z7723 u89 89) u119 119),Z326⟩,⟨Z1363,Z5567,Z1363,Z1363⟩,⟨Z2212,Z6396,Z2212,Z2212⟩,⟨Z3352,Z7093,Z3352,Z3352⟩⟩,⟨⟨Z590,Z4875,Z590,Z590⟩,⟨(R u96 Z1548 96),Z5745,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),Z6684,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3614,(R (R Z7210 u10 10) u74 74),Z3614,Z3614⟩⟩,⟨⟨Z764,Z5137,Z764,Z764⟩,⟨(R (R Z1759 u97 97) u114 114),Z5970,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u51 Z2806 51),(R Z6810 u83 83),(R u51 Z2806 51),(R u51 Z2806 51)⟩,⟨Z3861,(R (R Z7328 u83 83) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4258,(R (R Z7580 u83 83) u89 89),(R u1 Z195 1)⟩,⟨Z1167,Z5453,Z1167,Z1167⟩,⟨(R u48 Z2045 48),(R (R Z6214 u10 10) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3175,(R Z6991 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z366,Z4562,(R Z7799 u119 119),Z366⟩,⟨(R u32 Z1414 32),Z5591,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2254 48),(R Z6440 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3433,(R Z7125 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R Z641 u9 9),Z4980,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1579 32),(R Z5804 u124 124),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6718 u83 83),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3663,(R (R (R Z7241 u10 10) u74 74) u89 89),Z3663,Z3663⟩⟩,⟨⟨Z883,Z5173,Z883,Z883⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6026,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R Z2942 u89 89),Z6846,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3880,Z7390,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4038 u124 124),(R (R Z7440 u89 89) u119 119),(R u65 Z29 65)⟩,⟨(R u51 Z955 51),Z5257,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1922 u97 97),Z6084,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z3009,Z6896,Z3009,Z3009⟩⟩,⟨⟨Z263,Z4370,(R Z7616 u83 83),Z263⟩,⟨(R u96 Z1235 96),Z5514,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2116,Z6268,Z2116,Z2116⟩,⟨(R Z3259 u119 119),(R (R Z7048 u10 10) u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z519,Z4718,Z519,Z519⟩,⟨Z1478,Z5663,Z1478,Z1478⟩,⟨Z2311,Z6542,Z2311,Z2311⟩,⟨Z3491,(R Z7168 u119 119),Z3491,Z3491⟩⟩,⟨⟨Z668,Z5066,Z668,Z668⟩,⟨(R u96 Z1644 96),Z5849,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2749,(R (R Z6749 u10 10) u74 74),Z2749,Z2749⟩,⟨Z3735,(R (R (R Z7274 u10 10) u74 74) u119 119),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4114,(R Z7493 u83 83),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5283,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1951,(R Z6126 u89 89),Z1951,Z1951⟩,⟨Z3105,(R (R Z6916 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z296,Z4438,(R Z7695 u89 89),Z296⟩,⟨Z1316,Z5541,Z1316,Z1316⟩,⟨Z2164,Z6344,Z2164,Z2164⟩,⟨Z3323,(R Z7071 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z550,Z4805,Z550,Z550⟩,⟨(R u32 Z1520 32),Z5721,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),Z6626,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3553,(R (R Z7192 u10 10) u74 74),Z3553,Z3553⟩⟩,⟨⟨Z735,Z5107,Z735,Z735⟩,⟨Z1723,Z5879,Z1723,Z1723⟩,⟨(R Z2782 u114 114),(R Z6780 u83 83),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3823,(R Z7303 u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z180,Z4198,Z7539,Z180⟩,⟨(R Z1143 u85 85),Z5414,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2002 u35 35),(R (R Z6180 u10 10) u74 74),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z3147,(R Z6961 u83 83),Z3147,Z3147⟩⟩,⟨⟨Z340,Z4510,(R Z7730 u89 89),Z340⟩,⟨Z1375,Z5576,Z1375,Z1375⟩,⟨(R u99 Z2223 99),(R (R Z6408 u83 83) u89 89),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3385,(R Z7099 u83 83),Z3385,Z3385⟩⟩,⟨⟨(R Z617 u74 74),(R Z4898 u124 124),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1558 96),(R Z5750 u124 124),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R Z6694 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3618,(R (R Z7214 u10 10) u74 74),Z3618,Z3618⟩⟩,⟨⟨(R Z774 u111 111),Z5143,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u99 Z1796 99),Z5990,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2864,(R Z6815 u83 83),Z2864,Z2864⟩,⟨Z3866,(R (R Z7349 u89 89) u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4274,(R (R Z7585 u83 83) u89 89),(R u1 Z205 1)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5473,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2058 112),(R (R (R Z6220 u10 10) u74 74) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3184,Z6999,Z3184,Z3184⟩⟩,⟨⟨Z380,Z4590,(R Z7813 u119 119),Z380⟩,⟨(R u32 Z1424 32),Z5602,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2261 48),(R Z6494 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3445,Z7132,Z3445,Z3445⟩⟩,⟨⟨Z647,Z5006,Z647,Z647⟩,⟨(R u96 Z1599 96),Z5810,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z6726,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3670,(R (R (R Z7246 u10 10) u74 74) u89 89),Z3670,Z3670⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z5184 u124 124),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u116 Z1858 116),(R (R Z6036 u10 10) u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2962,Z6864,Z2962,Z2962⟩,⟨Z3884,(R Z7400 u89 89),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4062,Z7451,(R u1 Z36 1)⟩,⟨Z990,Z5262,Z990,Z990⟩,⟨Z1927,Z6098,Z1927,Z1927⟩,⟨(R u51 Z3019 51),(R (R Z6901 u10 10) u74 74),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z270,Z4386,(R Z7625 u83 83),Z270⟩,⟨(R u96 Z1242 96),Z5526,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2128,Z6288,Z2128,Z2128⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7052 u10 10) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z531,Z4751,Z531,Z531⟩,⟨Z1485,Z5676,Z1485,Z1485⟩,⟨Z2315,Z6558,Z2315,Z2315⟩,⟨Z3500,(R (R (R Z7175 u10 10) u74 74) u83 83),Z3500,Z3500⟩⟩,⟨⟨Z679,(R Z5070 u124 124),Z679,Z679⟩,⟨(R u96 Z1648 96),(R Z5857 u124 124),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6754 u10 10) u74 74),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3759,(R (R (R Z7283 u10 10) u74 74) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4130,(R Z7498 u83 83),(R u1 Z100 1)⟩,⟨(R u21 Z1096 21),Z5291,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1957,Z6142,Z1957,Z1957⟩,⟨Z3121,(R Z6935 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z300,Z4462,(R (R Z7708 u89 89) u119 119),Z300⟩,⟨(R (R Z1354 u74 74) u89 89),Z5557,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6350 u83 83),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3327,(R Z7078 u119 119),Z3327,Z3327⟩⟩,⟨⟨(R Z559 u67 67),Z4822,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1530 32),Z5728,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),(R Z6640 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3561,(R (R (R Z7198 u10 10) u74 74) u119 119),Z3561,Z3561⟩⟩,⟨⟨Z740,Z5116,Z740,Z740⟩,⟨(R (R Z1733 u33 33) u50 50),Z5954,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u51 Z2792 51),(R Z6795 u89 89),(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3829,Z7312,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z185,Z4222,(R Z7548 u119 119),Z185⟩,⟨Z1147,Z5429,Z1147,Z1147⟩,⟨(R u99 Z2016 99),(R (R (R Z6192 u10 10) u74 74) u89 89),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z3153,(R Z6968 u83 83),Z3153,Z3153⟩⟩,⟨⟨(R Z348 u67 67),Z4526,Z7751,(R Z348 u67 67)⟩,⟨Z1405,Z5580,Z1405,Z1405⟩,⟨(R u99 Z2230 99),(R Z6420 u83 83),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3395,(R Z7104 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z622,Z4904,Z622,Z622⟩,⟨Z1570,Z5792,Z1570,Z1570⟩,⟨(R u48 Z2462 48),Z6704,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3633,(R (R (R Z7220 u10 10) u74 74) u83 83),Z3633,Z3633⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5147,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6004,Z1818,Z1818⟩,⟨(R u116 Z2885 116),(R Z6831 u89 89),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3871,Z7370,Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4314,(R Z7590 u83 83),(R u1 Z212 1)⟩,⟨Z1201,(R Z5478 u124 124),Z1201,Z1201⟩,⟨(R u112 Z2067 112),(R (R Z6224 u10 10) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3207 u110 110),Z7020,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z392,Z4622,(R Z7823 u119 119),Z392⟩,⟨(R u32 Z1431 32),Z5621,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),(R Z6506 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3451,Z7145,Z3451,Z3451⟩⟩,⟨⟨Z652,(R Z5051 u124 124),Z652,Z652⟩,⟨(R u96 Z1603 96),(R Z5814 u124 124),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R u51 (R Z2600 u35 35) 51) u52 52),Z6732,(R (R u51 (R Z2600 u35 35) 51) u52 52),(R (R u51 (R Z2600 u35 35) 51) u52 52)⟩,⟨Z3680,(R (R Z7252 u10 10) u74 74),Z3680,Z3680⟩⟩,⟨⟨Z923,Z5192,Z923,Z923⟩,⟨(R (R Z1892 u33 33) u53 53),Z6044,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2979,Z6876,Z2979,Z2979⟩,⟨Z3978,Z7410,Z3978,Z3978⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R Z7418 u83 83),(R u1 Z4 1)⟩,⟨(R Z934 u114 114),Z5217,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1900,(R Z6058 u89 89),Z1900,Z1900⟩,⟨(R Z2997 u114 114),Z6886,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u65 Z231 65),Z4334,(R Z7607 u83 83),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z5499,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R Z6242 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3225,(R (R Z7037 u10 10) u74 74),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z443 65),Z4654,Z7832,(R u65 Z443 65)⟩,⟨(R u96 Z1450 96),Z5649,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2300,(R (R Z6520 u89 89) u119 119),Z2300,Z2300⟩,⟨Z3460,Z7151,Z3460,Z3460⟩⟩,⟨⟨Z658,Z5057,Z658,Z658⟩,⟨(R u96 Z1608 96),(R Z5832 u124 124),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),Z6740,(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124)⟩,⟨Z3703,(R (R Z7265 u10 10) u74 74),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R Z7479 u119 119),(R u1 Z45 1)⟩,⟨(R u116 Z1031 116),Z5267,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1934,Z6110,Z1934,Z1934⟩,⟨(R (R Z3047 u115 115) u124 124),(R (R Z6907 u10 10) u74 74),(R (R Z3047 u115 115) u124 124),(R (R Z3047 u115 115) u124 124)⟩⟩,⟨⟨Z287,Z4406,(R Z7630 u83 83),Z287⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5534,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2135 u97 97),(R Z6308 u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7058,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z538 u9 9),Z4769,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5702 u124 124),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2341,Z6568,Z2341,Z2341⟩,⟨Z3521,(R (R Z7183 u10 10) u74 74),Z3521,Z3521⟩⟩,⟨⟨(R Z697 u10 10),Z5091,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1653 96),Z5864,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2769,(R (R Z6761 u10 10) u74 74),Z2769,Z2769⟩,⟨Z3764,(R (R (R Z7289 u10 10) u74 74) u119 119),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z158,Z4150,(R Z7515 u89 89),Z158⟩,⟨(R u21 Z1105 21),Z5305,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1972 u110 110),Z6166,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3133,(R Z6946 u83 83),Z3133,Z3133⟩⟩,⟨⟨Z320,Z4482,(R (R Z7714 u89 89) u119 119),Z320⟩,⟨(R Z1359 u74 74),(R Z5563 u124 124),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2202,(R Z6386 u119 119),Z2202,Z2202⟩,⟨Z3337,Z7088,Z3337,Z3337⟩⟩,⟨⟨Z574,Z4854,Z574,Z574⟩,⟨(R u32 Z1535 32),Z5737,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),Z6652,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3589,(R (R Z7205 u10 10) u74 74),Z3589,Z3589⟩⟩,⟨⟨Z749,Z5129,Z749,Z749⟩,⟨Z1749,(R (R Z5963 u10 10) u74 74),Z1749,Z1749⟩,⟨Z2797,Z6805,Z2797,Z2797⟩,⟨Z3854,(R Z7324 u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z4242 u124 124),(R Z7563 u119 119),(R Z190 u67 67)⟩,⟨(R u21 Z1161 21),Z5439,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2038 48),(R (R Z6205 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3158,(R Z6987 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z354,Z4546,(R Z7765 u119 119),Z354⟩,⟨(R Z1411 u83 83),(R Z5585 u124 124),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2247 48),(R (R Z6434 u83 83) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3428,(R Z7121 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z634,Z4932,Z634,Z634⟩,⟨(R u32 Z1576 32),(R Z5799 u124 124),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2483 112),Z6713,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3656,(R (R (R Z7226 u10 10) u74 74) u83 83),Z3656,Z3656⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5163,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 Z1848 99),Z6018,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2930 113),Z6841,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3876,Z7382,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4014,(R Z7434 u89 89),(R u65 Z21 65)⟩,⟨(R u51 Z946 51),Z5231,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1911,Z6070,Z1911,Z1911⟩,⟨Z3005,Z6891,Z3005,Z3005⟩⟩,⟨⟨Z258,(R Z4358 u124 124),(R Z7611 u83 83),Z258⟩,⟨(R u32 Z1221 32),(R Z5506 u124 124),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6256,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3236,(R (R Z7043 u10 10) u74 74),Z3236,Z3236⟩⟩,⟨⟨Z512,(R Z4682 u124 124),(R Z7850 u119 119),Z512⟩,⟨Z1472,Z5659,Z1472,Z1472⟩,⟨Z2306,(R Z6530 u89 89),Z2306,Z2306⟩,⟨Z3465,Z7157,Z3465,Z3465⟩⟩,⟨⟨Z665,Z5062,Z665,Z665⟩,⟨(R u32 Z1636 32),Z5837,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2724 113),Z6745,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3710,(R (R Z7270 u10 10) u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,Z7488,(R u65 Z67 65)⟩,⟨(R u21 Z1044 21),Z5280,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1946,Z6115,Z1946,Z1946⟩,⟨Z3075,(R (R (R Z6913 u10 10) u74 74) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z293,Z4426,(R Z7690 u89 89),Z293⟩,⟨Z1309,Z5538,Z1309,Z1309⟩,⟨Z2144,Z6324,Z2144,Z2144⟩,⟨Z3319,Z7066,Z3319,Z3319⟩⟩,⟨⟨Z544,Z4799,Z544,Z544⟩,⟨(R (R Z1517 u85 85) u89 89),Z5707,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6618,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3528,(R (R Z7188 u10 10) u74 74),Z3528,Z3528⟩⟩,⟨⟨(R Z721 u110 110),Z5100,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1657 96),(R Z5870 u124 124),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2776,(R Z6768 u89 89),Z2776,Z2776⟩,⟨Z3811,(R Z7294 u83 83),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z164,(R Z4178 u124 124),Z7524,Z164⟩,⟨Z1140,(R Z5310 u124 124),Z1140,Z1140⟩,⟨Z1993,(R (R Z6174 u10 10) u74 74),Z1993,Z1993⟩,⟨Z3141,Z6954,Z3141,Z3141⟩⟩,⟨⟨Z334,Z4498,(R (R Z7727 u89 89) u119 119),Z334⟩,⟨Z1371,Z5568,Z1371,Z1371⟩,⟨(R u99 Z2217 99),Z6398,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3375,Z7094,Z3375,Z3375⟩⟩,⟨⟨(R Z591 u10 10),Z4879,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1549 96),Z5746,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),Z6686,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3615,(R (R (R Z7211 u10 10) u74 74) u119 119),Z3615,Z3615⟩⟩,⟨⟨Z767,Z5138,Z767,Z767⟩,⟨(R (R Z1761 u97 97) u114 114),Z5974,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2807,(R Z6811 u83 83),Z2807,Z2807⟩,⟨Z3862,(R Z7330 u83 83),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4262,(R (R Z7581 u83 83) u89 89),(R u1 Z199 1)⟩,⟨Z1173,Z5455,Z1173,Z1173⟩,⟨(R u48 Z2047 48),(R (R Z6216 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3176,Z6993,Z3176,Z3176⟩⟩,⟨⟨Z377,Z4570,(R Z7808 u119 119),Z377⟩,⟨(R u32 Z1418 32),Z5594,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2255 48),(R Z6442 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3434,(R Z7126 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z643 u9 9),Z5001,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1580 32),Z5805,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2515 113),(R Z6720 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3665,(R (R (R Z7243 u10 10) u74 74) u89 89),Z3665,Z3665⟩⟩,⟨⟨Z894,Z5176,Z894,Z894⟩,⟨(R u99 Z1853 99),Z6030,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2946,Z6858,Z2946,Z2946⟩,⟨Z3881,(R Z7393 u119 119),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R Z7442 u89 89),(R u65 Z31 65)⟩,⟨(R u51 Z956 51),Z5258,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1923 u97 97),(R Z6086 u119 119),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u51 Z3016 51),(R Z6897 u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z264,Z4374,(R Z7617 u83 83),Z264⟩,⟨(R u96 Z1236 96),Z5520,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2121,(R Z6280 u119 119),Z2121,Z2121⟩,⟨(R (R Z3261 u111 111) u119 119),(R (R (R Z7049 u10 10) u74 74) u119 119),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z522,(R Z4722 u124 124),Z522,Z522⟩,⟨(R u21 Z1480 21),Z5671,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2312,Z6544,Z2312,Z2312⟩,⟨Z3493,(R Z7169 u119 119),Z3493,Z3493⟩⟩,⟨⟨Z669,Z5067,Z669,Z669⟩,⟨(R u96 Z1645 96),(R Z5850 u124 124),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2750,(R (R Z6750 u10 10) u74 74),Z2750,Z2750⟩,⟨Z3739,(R (R Z7275 u10 10) u74 74),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4118,(R Z7494 u83 83),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5284,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1953,(R Z6127 u89 89),Z1953,Z1953⟩,⟨Z3108,(R Z6921 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z297,Z4442,(R Z7696 u89 89),Z297⟩,⟨Z1325,Z5551,Z1325,Z1325⟩,⟨Z2170,Z6346,Z2170,Z2170⟩,⟨Z3324,Z7072,Z3324,Z3324⟩⟩,⟨⟨Z551,Z4814,Z551,Z551⟩,⟨(R u32 Z1521 32),Z5723,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),Z6628,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3557,(R (R Z7194 u10 10) u74 74),Z3557,Z3557⟩⟩,⟨⟨Z736,Z5108,Z736,Z736⟩,⟨Z1725,Z5946,Z1725,Z1725⟩,⟨(R Z2783 u114 114),Z6785,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3826,Z7305,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z181,Z4202,(R Z7542 u119 119),Z181⟩,⟨(R Z1144 u85 85),Z5422,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u99 Z2004 99),(R (R (R Z6182 u10 10) u74 74) u83 83),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z3150,(R Z6964 u83 83),Z3150,Z3150⟩⟩,⟨⟨Z341,Z4514,Z7741,Z341⟩,⟨Z1376,Z5577,Z1376,Z1376⟩,⟨(R u99 Z2224 99),(R Z6410 u83 83),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3388,(R Z7100 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z618,Z4900,Z618,Z618⟩,⟨(R u96 Z1559 96),(R Z5751 u124 124),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R Z6696 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3619,(R (R (R (R Z7216 u10 10) u74 74) u83 83) u89 89),Z3619,Z3619⟩⟩,⟨⟨(R Z775 u111 111),Z5144,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5992,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R Z2865 u52 52),(R Z6816 u83 83),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3868,(R Z7351 u89 89),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4278,(R (R Z7586 u83 83) u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5475,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2061 112),(R (R Z6221 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3189,(R Z7012 u119 119),Z3189,Z3189⟩⟩,⟨⟨Z382,Z4594,(R Z7814 u119 119),Z382⟩,⟨(R u32 Z1425 32),Z5603,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2266,(R Z6496 u89 89),Z2266,Z2266⟩,⟨Z3446,(R Z7133 u119 119),Z3446,Z3446⟩⟩,⟨⟨Z648,Z5007,Z648,Z648⟩,⟨(R u96 Z1600 96),(R Z5811 u124 124),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6727 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3672,(R (R (R Z7247 u10 10) u74 74) u89 89),Z3672,Z3672⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5185,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u116 Z1860 116),Z6038,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2965,(R Z6865 u119 119),Z2965,Z2965⟩,⟨Z3885,Z7403,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4066,Z7452,(R u1 Z38 1)⟩,⟨Z992,Z5263,Z992,Z992⟩,⟨Z1929,Z6100,Z1929,Z1929⟩,⟨Z3037,(R (R Z6902 u10 10) u74 74),Z3037,Z3037⟩⟩,⟨⟨Z272,Z4390,(R Z7626 u83 83),Z272⟩,⟨(R u96 Z1244 96),Z5528,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2130 u97 97),Z6292,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7053,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z532,Z4754,Z532,Z532⟩,⟨(R u21 Z1486 21),Z5678,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2319,Z6560,Z2319,Z2319⟩,⟨Z3505,(R (R (R Z7177 u10 10) u74 74) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z680,Z5071,Z680,Z680⟩,⟨(R u96 Z1649 96),Z5859,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6756 u10 10) u74 74),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3760,(R (R Z7284 u10 10) u74 74),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R Z7499 u83 83),(R u1 Z102 1)⟩,⟨(R u21 Z1098 21),Z5293,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1960,Z6152,Z1960,Z1960⟩,⟨(R Z3128 u57 57),Z6936,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z308,Z4466,(R Z7709 u89 89),Z308⟩,⟨(R Z1355 u89 89),Z5558,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6351 u83 83),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3328,Z7081,Z3328,Z3328⟩⟩,⟨⟨(R Z560 u67 67),Z4831,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1531 32),Z5730,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),Z6644,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3564,(R (R Z7199 u10 10) u74 74),Z3564,Z3564⟩⟩,⟨⟨Z741,Z5118,Z741,Z741⟩,⟨(R Z1734 u33 33),Z5955,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u51 Z2793 51),Z6796,(R u51 Z2793 51),(R u51 Z2793 51)⟩,⟨Z3830,Z7313,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z186,Z4226,Z7550,Z186⟩,⟨Z1148,Z5430,Z1148,Z1148⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z6193 u10 10) u74 74),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3154,(R Z6969 u83 83),Z3154,Z3154⟩⟩,⟨⟨(R Z349 u67 67),Z4530,Z7753,(R Z349 u67 67)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5581 u124 124),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2231,(R Z6422 u83 83),Z2231,Z2231⟩,⟨Z3397,(R Z7105 u83 83),Z3397,Z3397⟩⟩,⟨⟨Z626,Z4910,Z626,Z626⟩,⟨Z1572,(R Z5793 u124 124),Z1572,Z1572⟩,⟨(R u48 Z2468 48),Z6705,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3635,(R (R (R Z7222 u10 10) u74 74) u83 83),Z3635,Z3635⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5152,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6012,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R Z2890 u119 119),(R Z6832 u89 89),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3872,Z7372,Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4318,(R (R Z7593 u83 83) u119 119),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1203 32),Z5479,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),(R (R Z6226 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3208 u110 110),Z7021,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z401,Z4630,Z7826,Z401⟩,⟨(R u32 Z1432 32),Z5623,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),(R Z6508 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3452,Z7147,Z3452,Z3452⟩⟩,⟨⟨Z653,Z5053,Z653,Z653⟩,⟨(R u96 Z1604 96),(R Z5815 u124 124),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 Z2673 116),Z6734,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3684,(R (R (R Z7253 u10 10) u74 74) u119 119),Z3684,Z3684⟩⟩,⟨⟨Z926,Z5197,Z926,Z926⟩,⟨(R (R Z1894 u33 33) u53 53),Z6046,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2991,(R Z6879 u119 119),Z2991,Z2991⟩,⟨Z3982,(R (R Z7412 u83 83) u89 89),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4002,(R (R Z7419 u83 83) u119 119),(R u1 Z8 1)⟩,⟨Z941,Z5223,Z941,Z941⟩,⟨Z1901,(R Z6060 u89 89),Z1901,Z1901⟩,⟨(R (R Z2998 u114 114) u124 124),Z6887,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4338,(R (R Z7608 u83 83) u119 119),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z5501,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,(R Z6244 u83 83),Z2083,Z2083⟩,⟨Z3226,(R (R Z7039 u10 10) u74 74),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z447 65),(R Z4662 u124 124),(R Z7843 u119 119),(R u65 Z447 65)⟩,⟨(R u96 Z1451 96),Z5652,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2302,(R Z6524 u89 89),Z2302,Z2302⟩,⟨Z3462,Z7153,Z3462,Z3462⟩⟩,⟨⟨Z659,Z5058,Z659,Z659⟩,⟨Z1624,Z5833,Z1624,Z1624⟩,⟨(R (R u116 (R Z2679 u115 115) 116) u124 124),Z6741,(R (R u116 (R Z2679 u115 115) 116) u124 124),(R (R u116 (R Z2679 u115 115) 116) u124 124)⟩,⟨Z3704,(R (R Z7267 u10 10) u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R Z7483 u119 119),(R u65 Z62 65)⟩,⟨(R u116 Z1034 116),Z5272,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1937,Z6111,Z1937,Z1937⟩,⟨(R (R Z3049 u115 115) u124 124),(R (R Z6909 u10 10) u74 74),(R (R Z3049 u115 115) u124 124),(R (R Z3049 u115 115) u124 124)⟩⟩,⟨⟨Z288,(R Z4410 u124 124),(R Z7631 u83 83),Z288⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5535,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z6310,Z2136,Z2136⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7060,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z539,Z4773,Z539,Z539⟩,⟨(R (R Z1514 u85 85) u89 89),Z5704,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6602,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3522,(R (R (R Z7184 u10 10) u74 74) u119 119),Z3522,Z3522⟩⟩,⟨⟨Z705,Z5093,Z705,Z705⟩,⟨(R u96 Z1654 96),Z5865,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2770,(R (R Z6762 u10 10) u74 74),Z2770,Z2770⟩,⟨Z3784,(R (R Z7290 u10 10) u74 74),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z159,Z4154,(R (R Z7518 u89 89) u119 119),Z159⟩,⟨Z1114,Z5306,Z1114,Z1114⟩,⟨(R Z1974 u110 110),Z6168,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3134,Z6949,Z3134,Z3134⟩⟩,⟨⟨Z322,Z4486,(R Z7716 u89 89),Z322⟩,⟨Z1360,Z5564,Z1360,Z1360⟩,⟨Z2205,(R Z6388 u119 119),Z2205,Z2205⟩,⟨Z3339,Z7090,Z3339,Z3339⟩⟩,⟨⟨(R Z587 u10 10),Z4868,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1546 96),Z5743,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R Z6676 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3591,(R (R Z7207 u10 10) u74 74),Z3591,Z3591⟩⟩,⟨⟨Z761,Z5132,Z761,Z761⟩,⟨Z1751,(R (R Z5964 u10 10) u74 74),Z1751,Z1751⟩,⟨(R u51 Z2804 51),(R (R Z6807 u83 83) u89 89),(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3859,(R Z7325 u83 83),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4246,Z7566,(R Z191 u67 67)⟩,⟨(R u21 Z1162 21),Z5441,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2039 48),(R (R Z6206 u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3163,(R (R Z6988 u89 89) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z356,Z4550,Z7768,Z356⟩,⟨(R (R Z1412 u83 83) u89 89),Z5586,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2248 48),(R (R Z6435 u83 83) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3430,(R Z7123 u89 89),Z3430,Z3430⟩⟩,⟨⟨Z638,Z4957,Z638,Z638⟩,⟨(R u32 Z1577 32),Z5800,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2484 112),(R (R Z6714 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3660,(R (R (R Z7238 u10 10) u74 74) u89 89),Z3660,Z3660⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5164,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6020,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u113 Z2933 113),(R Z6844 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3878,(R Z7388 u119 119),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R Z7436 u89 89),(R u65 Z22 65)⟩,⟨Z953,Z5236,Z953,Z953⟩,⟨(R Z1919 u97 97),Z6074,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3006,Z6893,Z3006,Z3006⟩⟩,⟨⟨Z261,Z4362,(R Z7613 u83 83),Z261⟩,⟨(R u96 Z1229 96),Z5508,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,Z6262,Z2110,Z2110⟩,⟨Z3250,(R (R Z7045 u10 10) u74 74),Z3250,Z3250⟩⟩,⟨⟨Z517,Z4690,(R Z7851 u119 119),Z517⟩,⟨(R u21 Z1474 21),Z5661,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2308,(R Z6532 u89 89),Z2308,Z2308⟩,⟨Z3467,(R Z7163 u119 119),Z3467,Z3467⟩⟩,⟨⟨Z666,Z5064,Z666,Z666⟩,⟨(R u32 Z1642 32),Z5845,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2734,Z6746,Z2734,Z2734⟩,⟨Z3719,(R (R Z7271 u10 10) u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R (R Z7490 u83 83) u89 89),(R u65 Z68 65)⟩,⟨(R u21 Z1050 21),Z5281,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1948,(R Z6118 u83 83),Z1948,Z1948⟩,⟨(R Z3077 u52 52),(R (R Z6914 u10 10) u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z294,Z4430,(R Z7692 u89 89),Z294⟩,⟨Z1311,(R Z5539 u124 124),Z1311,Z1311⟩,⟨(R Z2159 u10 10),(R Z6336 u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3321,Z7068,Z3321,Z3321⟩⟩,⟨⟨Z545,Z4802,Z545,Z545⟩,⟨(R (R Z1518 u85 85) u89 89),Z5712,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2346 u110 110),Z6622,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3533,(R (R (R Z7189 u10 10) u74 74) u83 83),Z3533,Z3533⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5104,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1658 96),Z5871,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2780,Z6772,Z2780,Z2780⟩,⟨Z3813,Z7299,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z165,Z4182,(R Z7527 u119 119),Z165⟩,⟨Z1141,Z5362,Z1141,Z1141⟩,⟨Z1997,(R (R Z6176 u10 10) u74 74),Z1997,Z1997⟩,⟨Z3143,(R Z6955 u119 119),Z3143,Z3143⟩⟩,⟨⟨Z335,(R Z4502 u124 124),(R (R Z7728 u89 89) u119 119),Z335⟩,⟨Z1372,Z5571,Z1372,Z1372⟩,⟨Z2218,Z6400,Z2218,Z2218⟩,⟨Z3378,(R (R Z7096 u83 83) u89 89),Z3378,Z3378⟩⟩,⟨⟨(R Z614 u74 74),Z4896,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1556 96),Z5748,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),Z6688,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3616,(R (R Z7212 u10 10) u74 74),Z3616,Z3616⟩⟩,⟨⟨(R Z772 u111 111),Z5139,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z5978 u83 83),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2840,(R Z6813 u83 83),Z2840,Z2840⟩,⟨Z3863,(R Z7331 u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4266,(R (R Z7583 u83 83) u89 89),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5459,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),(R (R (R Z6218 u10 10) u74 74) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3181,(R Z6997 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z378,(R Z4578 u124 124),Z7810,Z378⟩,⟨(R u32 Z1419 32),Z5596,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),(R Z6444 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3437,Z7129,Z3437,Z3437⟩⟩,⟨⟨(R Z644 u9 9),Z5003,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1581 32),Z5807,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2517 113),Z6721,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3666,(R (R (R (R Z7244 u10 10) u74 74) u89 89) u119 119),Z3666,Z3666⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5178,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6032,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2958,(R Z6859 u119 119),Z2958,Z2958⟩,⟨Z3882,(R Z7394 u119 119),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4054,Z7446,(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R Z957 u17 17),Z5259,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1924,(R Z6088 u119 119),Z1924,Z1924⟩,⟨(R u51 Z3017 51),Z6898,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z267,Z4378,(R (R Z7623 u83 83) u119 119),Z267⟩,⟨(R u96 Z1238 96),Z5521,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2122,Z6284,Z2122,Z2122⟩,⟨(R (R Z3262 u111 111) u119 119),(R (R Z7050 u10 10) u74 74),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z529,(R Z4726 u124 124),Z529,Z529⟩,⟨(R u21 Z1483 21),Z5673,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2313,Z6552,Z2313,Z2313⟩,⟨Z3495,(R (R Z7173 u10 10) u74 74),Z3495,Z3495⟩⟩,⟨⟨Z670,Z5068,Z670,Z670⟩,⟨(R u96 Z1646 96),Z5852,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2754,(R (R (R Z6751 u10 10) u74 74) u83 83),Z2754,Z2754⟩,⟨Z3756,(R (R Z7276 u10 10) u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4122,(R Z7496 u83 83),(R u1 Z91 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5287,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1954,Z6130,Z1954,Z1954⟩,⟨Z3109,(R Z6928 u119 119),Z3109,Z3109⟩⟩,⟨⟨Z298,Z4446,(R Z7705 u89 89),Z298⟩,⟨(R Z1333 u10 10),Z5554,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2183 u110 110),Z6348,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3325,Z7074,Z3325,Z3325⟩⟩,⟨⟨Z554,Z4817,Z554,Z554⟩,⟨(R u32 Z1522 32),Z5724,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),Z6634,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3559,(R (R Z7195 u10 10) u74 74),Z3559,Z3559⟩⟩,⟨⟨Z737,Z5110,Z737,Z737⟩,⟨Z1727,Z5950,Z1727,Z1727⟩,⟨(R Z2785 u114 114),Z6791,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3827,Z7306,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z182,Z4206,Z7544,Z182⟩,⟨(R Z1145 u85 85),Z5423,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2007,(R (R (R Z6184 u10 10) u74 74) u83 83),Z2007,Z2007⟩,⟨Z3151,(R Z6966 u83 83),Z3151,Z3151⟩⟩,⟨⟨Z346,Z4518,(R Z7744 u119 119),Z346⟩,⟨Z1380,(R Z5578 u124 124),Z1380,Z1380⟩,⟨Z2225,(R Z6412 u83 83),Z2225,Z2225⟩,⟨Z3393,(R Z7102 u83 83),Z3393,Z3393⟩⟩,⟨⟨Z620,(R Z4901 u124 124),Z620,Z620⟩,⟨(R u96 Z1560 96),Z5785,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2456 48),(R Z6698 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3620,(R (R (R Z7217 u10 10) u74 74) u83 83),Z3620,Z3620⟩⟩,⟨⟨Z777,(R Z5145 u124 124),Z777,Z777⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5998,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R Z2866 u52 52),(R Z6817 u83 83),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3869,Z7357,Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4302 u124 124),(R (R Z7587 u83 83) u89 89),(R u1 Z207 1)⟩,⟨(R (R Z1199 u83 83) u119 119),Z5476,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u112 Z2064 112),(R (R Z6222 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3191,Z7017,Z3191,Z3191⟩⟩,⟨⟨Z385,Z4606,Z7815,Z385⟩,⟨(R u32 Z1426 32),Z5606,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R Z6502 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3447,Z7135,Z3447,Z3447⟩⟩,⟨⟨Z650,(R Z5026 u124 124),Z650,Z650⟩,⟨(R u96 Z1601 96),Z5812,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6729,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3675,(R (R Z7249 u10 10) u74 74),Z3675,Z3675⟩⟩,⟨⟨Z920,Z5186,Z920,Z920⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R (R Z2970 u50 50) u57 57),Z6868,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3886,Z7404,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4070,Z7467,(R u1 Z39 1)⟩,⟨(R Z1014 u52 52),Z5264,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1930,(R (R Z6102 u10 10) u74 74),Z1930,Z1930⟩,⟨Z3041,(R (R Z6903 u10 10) u74 74),Z3041,Z3041⟩⟩,⟨⟨Z276,Z4394,(R (R Z7627 u83 83) u119 119),Z276⟩,⟨(R u96 Z1245 96),(R Z5529 u124 124),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2131 u97 97),Z6294,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7054,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z533 u9 9),Z4757,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1489,Z5679,Z1489,Z1489⟩,⟨Z2338,Z6562,Z2338,Z2338⟩,⟨Z3510,(R (R Z7178 u10 10) u74 74),Z3510,Z3510⟩⟩,⟨⟨(R Z693 u10 10),Z5072,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1650 96),(R Z5860 u124 124),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2763,(R (R Z6757 u10 10) u74 74),Z2763,Z2763⟩,⟨Z3761,(R (R Z7286 u10 10) u74 74),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,Z4138,(R Z7500 u83 83),Z141⟩,⟨(R u21 Z1101 21),Z5298,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1966,(R Z6154 u119 119),Z1966,Z1966⟩,⟨(R (R Z3130 u53 53) u57 57),Z6939,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z309,Z4470,(R Z7710 u89 89),Z309⟩,⟨(R (R Z1356 u74 74) u89 89),Z5559,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6362,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3331,(R Z7082 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R Z562 u67 67),Z4848,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1532 32),Z5731,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),Z6646,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3566,(R (R Z7201 u10 10) u74 74),Z3566,Z3566⟩⟩,⟨⟨Z745,Z5120,Z745,Z745⟩,⟨(R (R Z1735 u33 33) u50 50),Z5956,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u51 Z2794 51),Z6798,(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3831,(R Z7316 u119 119),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z187,Z4230,(R Z7557 u119 119),Z187⟩,⟨(R u21 Z1149 21),Z5432,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2030,(R (R Z6194 u10 10) u74 74),Z2030,Z2030⟩,⟨Z3155,(R Z6970 u83 83),Z3155,Z3155⟩⟩,⟨⟨(R Z351 u67 67),Z4534,(R Z7759 u119 119),(R Z351 u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5582,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u99 Z2235 99),(R Z6424 u83 83),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3399,(R Z7106 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z628,Z4916,Z628,Z628⟩,⟨(R u32 Z1573 32),Z5794,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2471 48),Z6707,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3637,(R (R (R (R Z7223 u10 10) u74 74) u83 83) u119 119),Z3637,Z3637⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5158,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 Z1845 99),(R Z6014 u119 119),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2921 113),(R (R Z6835 u89 89) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3873,(R Z7373 u119 119),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4322,(R Z7595 u83 83),(R u65 Z221 65)⟩,⟨(R u32 Z1206 32),Z5480,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),(R (R Z6228 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3210 u110 110),(R Z7027 u119 119),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z403,Z4634,(R Z7828 u119 119),Z403⟩,⟨(R u96 Z1440 96),Z5624,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),(R Z6516 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3454,(R Z7148 u119 119),Z3454,Z3454⟩⟩,⟨⟨Z654,(R Z5054 u124 124),Z654,Z654⟩,⟨(R u96 Z1605 96),Z5816,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R Z6735 u83 83),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124)⟩,⟨Z3697,(R (R Z7254 u10 10) u74 74),Z3697,Z3697⟩⟩,⟨⟨(R Z931 u114 114),Z5203,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6048,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2993 u114 114) u124 124),Z6882,(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩,⟨Z3986,(R Z7413 u83 83),Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4006,(R Z7421 u83 83),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u51 Z943 51),Z5227,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1905,Z6062,Z1905,Z1905⟩,⟨Z2999,(R Z6888 u83 83),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z238 65),Z4342,(R Z7609 u83 83),(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),(R Z5503 u124 124),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6250 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3234,(R (R (R Z7040 u10 10) u74 74) u83 83),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z450 65),Z4666,(R Z7844 u119 119),(R u65 Z450 65)⟩,⟨(R u96 Z1456 96),Z5656,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2303,(R Z6526 u89 89),Z2303,Z2303⟩,⟨Z3463,(R Z7154 u119 119),Z3463,Z3463⟩⟩,⟨⟨Z660,Z5059,Z660,Z660⟩,⟨(R u32 Z1629 32),Z5834,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2712 113),Z6743,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3706,(R (R (R Z7268 u10 10) u74 74) u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R Z7484 u119 119),(R u65 Z64 65)⟩,⟨(R u116 Z1035 116),Z5277,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1942,Z6112,Z1942,Z1942⟩,⟨(R (R Z3050 u115 115) u124 124),(R (R Z6910 u10 10) u74 74),(R (R Z3050 u115 115) u124 124),(R (R Z3050 u115 115) u124 124)⟩⟩,⟨⟨Z289,Z4418,(R Z7632 u83 83),Z289⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5536,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2138,Z6318,Z2138,Z2138⟩,⟨Z3317,Z7061,Z3317,Z3317⟩⟩,⟨⟨Z541,Z4775,Z541,Z541⟩,⟨(R Z1515 u89 89),(R Z5705 u124 124),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6604,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3524,(R (R Z7185 u10 10) u74 74),Z3524,Z3524⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5097,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1655 96),(R Z5867 u124 124),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2774,(R (R Z6763 u10 10) u74 74),Z2774,Z2774⟩,⟨Z3787,(R (R Z7291 u10 10) u74 74),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z160,Z4162,(R Z7521 u89 89),Z160⟩,⟨Z1121,(R Z5307 u124 124),Z1121,Z1121⟩,⟨(R Z1976 u110 110),(R (R Z6170 u10 10) u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3135,Z6951,Z3135,Z3135⟩⟩,⟨⟨Z323,Z4490,(R Z7717 u89 89),Z323⟩,⟨Z1362,Z5565,Z1362,Z1362⟩,⟨Z2208,Z6390,Z2208,Z2208⟩,⟨Z3341,(R Z7091 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R Z588 u10 10),Z4870,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1547 96),(R Z5744 u124 124),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),Z6680,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3613,(R (R Z7208 u10 10) u74 74),Z3613,Z3613⟩⟩,⟨⟨Z762,Z5133,Z762,Z762⟩,⟨Z1753,Z5966,Z1753,Z1753⟩,⟨(R u51 Z2805 51),(R Z6808 u83 83),(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3860,(R Z7327 u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z194,Z4254,(R (R Z7578 u83 83) u89 89),Z194⟩,⟨(R u21 Z1164 21),Z5445,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2041 48),(R (R Z6208 u10 10) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3165,(R Z6989 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z359,Z4558,Z7798,Z359⟩,⟨Z1413,Z5589,Z1413,Z1413⟩,⟨(R u48 Z2253 48),(R (R Z6436 u83 83) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3432,(R (R Z7124 u89 89) u119 119),Z3432,Z3432⟩⟩,⟨⟨(R Z639 u9 9),Z4971,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1578 32),Z5803,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2485 112),Z6717,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3661,(R (R (R Z7240 u10 10) u74 74) u89 89),Z3661,Z3661⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5167,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u99 Z1851 99),Z6022,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2936 113),Z6845,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3879,Z7389,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R Z7437 u89 89),(R u65 Z28 65)⟩,⟨(R u51 Z954 51),Z5247,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1920 u97 97),Z6076,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u51 Z3008 51),Z6894,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z262,Z4366,(R (R Z7614 u83 83) u119 119),Z262⟩,⟨(R u96 Z1232 96),Z5510,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,Z6266,Z2113,Z2113⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z7046 u10 10) u74 74),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z518,(R Z4710 u124 124),Z7852,Z518⟩,⟨(R u21 Z1477 21),Z5662,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2310,Z6538,Z2310,Z2310⟩,⟨Z3488,(R Z7167 u119 119),Z3488,Z3488⟩⟩,⟨⟨Z667,Z5065,Z667,Z667⟩,⟨(R u96 Z1643 96),Z5846,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2748,(R (R Z6748 u10 10) u74 74),Z2748,Z2748⟩,⟨Z3725,(R (R Z7273 u10 10) u74 74),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4110 u124 124),(R Z7491 u83 83),(R u65 Z71 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),(R Z5282 u124 124),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1950,(R Z6120 u83 83),Z1950,Z1950⟩,⟨(R Z3078 u52 52),(R (R Z6915 u10 10) u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z295,Z4434,(R (R Z7693 u89 89) u119 119),Z295⟩,⟨Z1312,Z5540,Z1312,Z1312⟩,⟨(R Z2162 u10 10),Z6340,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3322,(R Z7069 u83 83),Z3322,Z3322⟩⟩,⟨⟨Z548,Z4804,Z548,Z548⟩,⟨Z1519,Z5720,Z1519,Z1519⟩,⟨(R u48 Z2349 48),Z6624,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3540,(R (R (R Z7191 u10 10) u74 74) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z724,Z5106,Z724,Z724⟩,⟨Z1712,(R Z5872 u124 124),Z1712,Z1712⟩,⟨(R Z2781 u114 114),Z6777,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3816,Z7300,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z179,Z4194,Z7529,Z179⟩,⟨(R Z1142 u85 85),Z5368,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1999 u35 35),(R (R Z6178 u10 10) u74 74),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z3145,(R (R Z6960 u83 83) u89 89),Z3145,Z3145⟩⟩,⟨⟨Z336,Z4506,(R (R Z7729 u89 89) u119 119),Z336⟩,⟨Z1374,(R Z5574 u124 124),Z1374,Z1374⟩,⟨Z2219,(R (R Z6406 u83 83) u89 89),Z2219,Z2219⟩,⟨Z3384,(R Z7097 u83 83),Z3384,Z3384⟩⟩,⟨⟨Z616,Z4897,Z616,Z616⟩,⟨(R u96 Z1557 96),Z5749,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),(R Z6692 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3617,(R (R Z7213 u10 10) u74 74),Z3617,Z3617⟩⟩,⟨⟨(R Z773 u111 111),Z5141,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z5986 u89 89),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2843,(R (R Z6814 u83 83) u119 119),Z2843,Z2843⟩,⟨Z3864,(R Z7345 u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4270,(R (R (R Z7584 u83 83) u89 89) u119 119),(R u1 Z201 1)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5462,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2050 48),(R (R (R Z6219 u10 10) u74 74) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3182,Z6998,Z3182,Z3182⟩⟩,⟨⟨Z379,Z4582,(R Z7812 u119 119),Z379⟩,⟨(R u32 Z1420 32),Z5597,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),(R Z6448 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3439,Z7130,Z3439,Z3439⟩⟩,⟨⟨Z645,Z5005,Z645,Z645⟩,⟨(R u32 Z1582 32),Z5809,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2519 113),Z6723,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3668,(R (R (R Z7245 u10 10) u74 74) u89 89),Z3668,Z3668⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5183,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u116 Z1856 116),(R (R Z6034 u10 10) u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2959,Z6860,Z2959,Z2959⟩,⟨Z3883,(R Z7398 u83 83),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,(R Z7449 u119 119),Z35⟩,⟨Z989,Z5261,Z989,Z989⟩,⟨Z1925,Z6096,Z1925,Z1925⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨Z268,Z4382,(R Z7624 u83 83),Z268⟩,⟨(R u96 Z1241 96),Z5524,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2125,Z6286,Z2125,Z2125⟩,⟨Z3264,(R (R Z7051 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z530,Z4730,Z530,Z530⟩,⟨(R u21 Z1484 21),Z5674,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2314,(R Z6556 u119 119),Z2314,Z2314⟩,⟨Z3496,(R (R Z7174 u10 10) u74 74),Z3496,Z3496⟩⟩,⟨⟨Z671,Z5069,Z671,Z671⟩,⟨(R u96 Z1647 96),Z5855,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z6753 u10 10) u74 74) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3758,(R (R Z7277 u10 10) u74 74),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4126,(R (R Z7497 u83 83) u119 119),(R u1 Z99 1)⟩,⟨Z1095,Z5288,Z1095,Z1095⟩,⟨Z1956,Z6138,Z1956,Z1956⟩,⟨Z3115,(R Z6933 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z299,(R Z4458 u124 124),(R Z7707 u89 89),Z299⟩,⟨Z1348,Z5555,Z1348,Z1348⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6349 u83 83),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3326,Z7075,Z3326,Z3326⟩⟩,⟨⟨Z557,Z4819,Z557,Z557⟩,⟨(R u32 Z1523 32),Z5727,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),Z6636,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3560,(R (R Z7197 u10 10) u74 74),Z3560,Z3560⟩⟩,⟨⟨Z739,Z5114,Z739,Z739⟩,⟨Z1730,Z5951,Z1730,Z1730⟩,⟨(R Z2786 u114 114),(R Z6793 u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3828,(R Z7307 u83 83),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z184,Z4210,Z7547,Z184⟩,⟨(R Z1146 u85 85),Z5427,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u99 Z2010 99),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z3152,(R (R Z6967 u83 83) u119 119),Z3152,Z3152⟩⟩,⟨⟨(R Z347 u67 67),Z4522,(R Z7750 u119 119),(R Z347 u67 67)⟩,⟨Z1385,Z5579,Z1385,Z1385⟩,⟨(R u99 Z2229 99),(R Z6418 u83 83),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3394,(R (R Z7103 u83 83) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z621,Z4903,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5788,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2457 48),(R Z6700 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3632,(R (R (R Z7219 u10 10) u74 74) u83 83),Z3632,Z3632⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5146,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6002,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 Z2878 116),(R Z6829 u89 89),(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z3870,Z7360,Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4306,(R Z7589 u83 83),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5477,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2065 112),(R (R Z6223 u10 10) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3193,(R Z7018 u119 119),Z3193,Z3193⟩⟩,⟨⟨Z386,(R Z4610 u124 124),Z7817,Z386⟩,⟨(R u32 Z1430 32),Z5618,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z6504 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3449,Z7136,Z3449,Z3449⟩⟩,⟨⟨Z651,Z5028,Z651,Z651⟩,⟨(R u96 Z1602 96),Z5813,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6731 u10 10) u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3677,(R (R Z7250 u10 10) u74 74),Z3677,Z3677⟩⟩,⟨⟨Z921,Z5189,Z921,Z921⟩,⟨Z1873,Z6042,Z1873,Z1873⟩,⟨Z2978,(R Z6874 u119 119),Z2978,Z2978⟩,⟨Z3974,(R Z7407 u119 119),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4074,(R Z7470 u119 119),(R u1 Z41 1)⟩,⟨(R u116 Z1028 116),(R Z5265 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1931,Z6106,Z1931,Z1931⟩,⟨Z3044,(R (R (R Z6904 u10 10) u74 74) u83 83),Z3044,Z3044⟩⟩,⟨⟨Z277,Z4398,(R (R Z7628 u83 83) u119 119),Z277⟩,⟨(R u96 Z1247 96),Z5530,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2133 u97 97),(R Z6298 u83 83),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7055 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z534 u9 9),Z4760,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1502,Z5692,Z1502,Z1502⟩,⟨Z2339,Z6564,Z2339,Z2339⟩,⟨Z3515,(R (R Z7180 u10 10) u74 74),Z3515,Z3515⟩⟩,⟨⟨(R Z694 u10 10),Z5077,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1651 96),Z5862,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2764,(R (R Z6759 u10 10) u74 74),Z2764,Z2764⟩,⟨Z3762,(R (R (R Z7287 u10 10) u74 74) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z146,Z4142,(R Z7512 u89 89),Z146⟩,⟨(R u21 Z1102 21),Z5303,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1969,(R Z6156 u119 119),Z1969,Z1969⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6942 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z310,Z4474,(R Z7711 u89 89),Z310⟩,⟨(R (R Z1357 u74 74) u89 89),Z5561,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨Z3333,(R Z7084 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R Z564 u67 67),Z4850,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1533 32),Z5733,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),Z6648,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3578,(R (R (R Z7202 u10 10) u74 74) u83 83),Z3578,Z3578⟩⟩,⟨⟨Z747,Z5122,Z747,Z747⟩,⟨(R (R Z1736 u33 33) u50 50),Z5958,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2795,(R Z6802 u119 119),Z2795,Z2795⟩,⟨Z3832,(R (R Z7321 u83 83) u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4234,(R Z7561 u119 119),(R Z188 u67 67)⟩,⟨(R u21 Z1151 21),Z5434,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2032 48),(R (R Z6196 u10 10) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3156,(R Z6982 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R Z352 u67 67),Z4538,(R Z7763 u119 119),(R Z352 u67 67)⟩,⟨(R Z1409 u89 89),Z5583,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2238 u111 111),(R Z6430 u83 83),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3424,(R Z7118 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z632,Z4926,Z632,Z632⟩,⟨(R u32 Z1574 32),Z5795,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2481 112),Z6708,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3639,(R (R (R Z7224 u10 10) u74 74) u83 83),Z3639,Z3639⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5160,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 Z1846 99),(R Z6015 u119 119),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2924 113),(R Z6837 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3874,Z7376,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4326,(R Z7596 u83 83),(R u65 Z225 65)⟩,⟨(R u32 Z1209 32),Z5484,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),(R (R Z6230 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3211,(R Z7032 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z404,Z4642,(R Z7829 u119 119),Z404⟩,⟨(R u96 Z1444 96),Z5625,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),(R (R Z6517 u89 89) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3455,Z7149,Z3455,Z3455⟩⟩,⟨⟨Z656,(R Z5055 u124 124),Z656,Z656⟩,⟨(R u96 Z1606 96),Z5830,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R Z6737 u89 89),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124)⟩,⟨Z3699,(R (R Z7255 u10 10) u74 74),Z3699,Z3699⟩⟩,⟨⟨(R Z932 u114 114),Z5211,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6050 u83 83),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2994 u114 114) u124 124),Z6883,(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩,⟨Z3990,(R Z7415 u83 83),Z3990,Z3990⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31457 ok31457)
