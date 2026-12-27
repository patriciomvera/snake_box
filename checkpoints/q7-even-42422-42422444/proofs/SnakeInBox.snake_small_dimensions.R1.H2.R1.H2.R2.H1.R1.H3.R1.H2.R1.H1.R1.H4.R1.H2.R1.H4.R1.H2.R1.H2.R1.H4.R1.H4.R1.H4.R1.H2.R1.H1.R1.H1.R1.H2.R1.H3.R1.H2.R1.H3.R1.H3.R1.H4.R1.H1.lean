import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s36699 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3391821) (lf 286731) (lf 286731)) (node (lf 3288670225) (lf 6862972508620426952734) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728590) (lf 1044923633632083980) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1648386740367212590) (lf 9224470993237368012814) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 113811198713999) (lf 3277179) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577454263) (lf 8855337967672552390696) (lf 16577454263) (lf 16577454263)) (node (lf 14967038163) (lf 1157522971775352868) (lf 14967038163) (lf 14967038163)) (node (lf 140204310192311) (lf 9002902910864219226148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50031738740763) (lf 981897981551394894) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 9372026952319524274228) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1044946172882255946) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634616894) (lf 9002956972751445442630) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692565637) (lf 6862900447727854010392) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 9298276015816687157320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990885) (lf 9224263826554996965388) (lf 1990885) (lf 1990885)) (lf 3408159))) (node (node (node (lf 145138219417616) (lf 3539291) (lf 145138219417616) (lf 145138219417616)) (node (lf 1378133375302656034) (lf 9150422816960100646942) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948557) (lf 88520215805966) (lf 16174948557) (lf 16174948557)) (node (lf 16577880243) (lf 1107970178647638042) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316511015053) (lf 927820693310300176) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 9371927866530652176424) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 97867339808806) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554777) (lf 9224471005331995918372) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129237069837) (lf 1144050657881211000) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 9150566945342316298294) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 1126035157578367094) (lf 16980353229) (lf 16980353229)) (lf 2105585)) (node (node (lf 7046766631) (lf 7526983236581629083676) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 9298140911126400680014) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 6567734522651896659982) (lf 1908841) (lf 1908841)) (lf 3375405))) (node (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363464596172608782372) (lf 9298140884738121613342) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1089990970954113218) (lf 1044923633766301710) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028053) (lf 8560199061995336056858) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116558702772356) (lf 1144000075715076124) (lf 116558702772356) (lf 116558702772356)) (node (lf 12819325107) (lf 8043618181331607306286) (lf 12819325107) (lf 12819325107)) (node (lf 51133398212635) (lf 137449758998566) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243630683) (lf 1044946171204288550) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 86441664369572614550798350) (lf 6862900443329807499280) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 9371873833230728282170) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 8559982881516640485388) (lf 14967038159) (lf 14967038159)) (lf 3514795)) (node (node (lf 1523884) (lf 6862999529118679597084) (lf 1523884) (lf 1523884)) (node (lf 119860459299010) (lf 9372062999808240975958) (lf 119860459299010) (lf 119860459299010)) (node (lf 9150666052579048063144) (lf 801718802353274894) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424565))) (node (node (node (lf 918828891648401540) (lf 3309941) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 7822230227550390878248) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1157533966220705818) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684415537923154006) (lf 909817289648685092) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 117659959279768) (lf 1080971124630487086) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107757) (lf 9371909855430677545006) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 909835985037639750) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052860663316666) (lf 9002902918560800620594) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319065) (lf 7600959357463881646096) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 8855365006862502707272) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 1044912086343532556) (lf 1827025) (lf 1827025)) (lf 3490065)) (node (node (lf 12684992653) (lf 8043699236229295472668) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 134151224172660) (lf 1695823) (lf 1695823)) (node (lf 138554573095116) (lf 7748524301755060109326) (lf 138554573095116) (lf 138554573095116)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3195219) (lf 1597575) (lf 1597575)) (node (lf 11879702697) (lf 8855220868584682405918) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 1157559254048997388) (lf 5436465169) (lf 5436465169)) (node (lf 7584161841) (lf 7453223280784909303834) (lf 7584161841) (lf 7584161841))) (node (node (lf 113811198828687) (lf 3416479) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655849) (lf 8043708250025619996712) (lf 3825655849) (lf 3825655849)) (node (lf 14967038151) (lf 909817295487451172) (lf 14967038151) (lf 14967038151)) (node (lf 9372063017957968232630) (lf 8560199067492894195748) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10404369013426366930954) (lf 981902372551442467) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341855) (lf 9297996782744185028662) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 1157562556744679498) (lf 8389369941) (lf 8389369941)) (node (lf 1153061709118619838) (lf 9076897071433748742214) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1026919682362613892) (lf 9371765728147973521432) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 598087) (lf 9371900864724097204300) (lf 598087) (lf 598087)) (node (lf 1990851) (lf 9076707888363561631756) (lf 1990851) (lf 1990851)) (lf 3195173))) (node (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 133603213615283) (lf 8043681222930297585694) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948497) (lf 1157522970298957838) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 7748434236359582302234) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936845490254913676) (lf 1143993478645309456) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416524441) (lf 9372062974519473537064) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 111055640772641) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 945853783786012710) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478164998020239958028) (lf 6862873421732043227152) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056825) (lf 9298276005921082507318) (lf 1056825) (lf 1056825)) (node (lf 6376087631) (lf 639588115450806284) (lf 6376087631) (lf 6376087631)) (lf 3219847)) (node (node (lf 128104984289445) (lf 8855148809891132719132) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829979623499) (lf 9372026966613175435342) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500509225) (lf 8559982882616152113166) (lf 66527500509225) (lf 66527500509225)) (lf 3506477))) (node (node (node (lf 9887797121270329483274) (lf 3211631) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416622771) (lf 9372062969021915398174) (lf 12416622771) (lf 12416622771)) (node (lf 7852433491) (lf 1157560353694859278) (lf 7852433491) (lf 7852433491)) (node (lf 134705544077493) (lf 8560235090792355086362) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671562887) (lf 981871586225446942) (lf 10671562887) (lf 10671562887)) (node (lf 16845856947) (lf 9371846805035894243374) (lf 16845856947) (lf 16845856947)) (node (lf 67626072694859) (lf 891810591411847218) (lf 67626072694859) (lf 67626072694859)) (node (lf 13946306041455445885018) (lf 1044950569250865190) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 14966579355) (lf 8043492064049366286352) (lf 14966579355) (lf 14966579355)) (node (lf 2105505) (lf 9371909862027747311674) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 6567779557548658819084) (lf 14966972575) (lf 14966972575)) (lf 3211529)) (node (node (lf 11068316686594672459788) (lf 8043600157037493141532) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6241755211) (lf 9372026973210245202010) (lf 6241755211) (lf 6241755211)) (node (lf 9150666052578913616040) (lf 1044913185855160334) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473719))) (node (node (node (lf 25839664226315) (lf 3277175) (lf 25839664226315) (lf 25839664226315)) (node (lf 34638307680295) (lf 8855256902879259574312) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 1157536165243994138) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775538391) (lf 1107975676205776932) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1261056277933719577) (lf 981891933365026870) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685107357) (lf 9372080992216517935150) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 1044943976006484038) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084797) (lf 8560199075189475590194) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 417827) (lf 8043708236831480463376) (lf 417827) (lf 417827)) (node (lf 179226167279687) (lf 9150539933640156676168) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810641) (lf 7305712370893166362636) (lf 1810641) (lf 1810641)) (lf 3490073)) (node (node (lf 11142112670088899641358) (lf 9150566931048665137180) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5302214671) (lf 738678858970333196) (lf 5302214671) (lf 5302214671)) (node (lf 138553767592108) (lf 9224263827654508593166) (lf 138553767592108) (lf 138553767592108)) (lf 3162439)))) (node (node (node (node (lf 1351813) (lf 3342675) (lf 1351813) (lf 1351813)) (node (lf 11879686289) (lf 6863008537417445982238) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 1125988426924900364) (lf 7583965257) (lf 7583965257)) (node (lf 16174948529) (lf 9076536759274302636058) (lf 16174948529) (lf 16174948529))) (node (node (lf 927837191354318991) (lf 3539325) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 8855392010868080934952) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 945846092506480676) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 8560235096289913225252) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 1117012562409111587) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 7896134305132256542774) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 1126015366369067090) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 9076743951245441122378) (lf 2105473) (lf 2105473))) (node (node (lf 1324083581899038754) (lf 9372062965723380514840) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 860233) (lf 9150539936938691559502) (lf 860233) (lf 860233)) (node (lf 15638241445) (lf 9076743917160580661260) (lf 15638241445) (lf 15638241445)) (lf 3326245))) (node (node (node (lf 5033287691) (lf 3539297) (lf 5033287691) (lf 5033287691)) (node (lf 133053122248883) (lf 8043708244528061857822) (lf 133053122248883) (lf 133053122248883)) (node (lf 185823237144659) (lf 909805195020738574) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528305913909) (lf 9224173762259030786074) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147957893) (lf 878296495806578716) (lf 12147957893) (lf 12147957893)) (node (lf 67624059232307) (lf 9372026947921477763116) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368537) (lf 115459526115366) (lf 14564368537) (lf 14564368537)) (node (lf 9445854496202495295672) (lf 1125997771565187110) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12684861581) (lf 5829873768000938803216) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 8855337977568157040698) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 7748272099076415275020) (lf 8523604055) (lf 8523604055)) (lf 3285391)) (node (node (lf 127555161366692) (lf 6862945485923151052828) (lf 127555161366692) (lf 127555161366692)) (node (lf 58829979607051) (lf 9372026969911710318676) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789404841) (lf 6567779558648170446862) (lf 132506789404841) (lf 132506789404841)) (lf 3457327))) (node (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170917) (lf 7822203205952626606120) (lf 12148170917) (lf 12148170917)) (node (lf 134704738771155) (lf 1157515274522755098) (lf 134704738771155) (lf 134704738771155)) (node (lf 9150688575524852891828) (lf 9003056027753991962650) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429659271) (lf 900827139132686376) (lf 14429659271) (lf 14429659271)) (node (lf 4094124085) (lf 9150512897748741242926) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961290) (lf 945853789087875122) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204713140467) (lf 1108013059601661990) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8191210140627843104910) (lf 7379472327789397770256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728707) (lf 9371927876426256826426) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 8560027917512914272268) (lf 761945) (lf 761945)) (lf 3244301)) (node (node (lf 1450157) (lf 8043618171436002656284) (lf 1450157) (lf 1450157)) (node (lf 14027432139) (lf 9298276037806919712880) (lf 14027432139) (lf 14027432139)) (node (lf 16980517093) (lf 7305712371992677990414) (lf 16980517093) (lf 16980517093)) (lf 3408193))) (node (node (node (lf 25840603750411) (lf 3424633) (lf 25840603750411) (lf 25840603750411)) (node (lf 11437260579666835947558) (lf 8043618178033072422952) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12618104422856315822150) (lf 1157559254988521498) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204444672183) (lf 7748434241857140441124) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269787) (lf 1144016568389681187) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 9150485879449511854132) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 1157560357452955718) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227422780) (lf 8560235103986494619698) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1315079681179164706) (lf 9372062961325334003728) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 127008023060679) (lf 9150548940839411433544) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 9002812825677532119052) (lf 2105561) (lf 2105561)) (lf 3293467)) (node (node (lf 1450033) (lf 9372026939125384740892) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 801729253753634828) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751503) (lf 9076707889463073259534) (lf 8523751503) (lf 8523751503)) (lf 3293511)))) (node (node (node (node (lf 2751668241) (lf 3424599) (lf 2751668241) (lf 2751668241)) (node (lf 1466419) (lf 7600896314765679738910) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 1157509776159227918) (lf 14027448521) (lf 14027448521)) (node (lf 16443662547) (lf 909811792090546202) (lf 16443662547) (lf 16443662547))) (node (node (lf 3288473615) (lf 119859854393379) (lf 3288473615) (lf 3288473615)) (node (lf 8120639513) (lf 9150548923247225389096) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 1157559255659610148) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 9003056033251550101540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952629915) (lf 1144034165206794330) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 9371900852629469298742) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 1157560359734657128) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 9076897073632771997770) (lf 1056881) (lf 1056881))) (node (node (lf 2751782949) (lf 6641539521041959993372) (lf 2751782949) (lf 2751782949)) (node (lf 127557309112518) (lf 9298122896727891165262) (lf 127557309112518) (lf 127557309112518)) (node (lf 16577798375) (lf 9076897039547911536652) (lf 16577798375) (lf 16577798375)) (lf 3260711))) (node (node (node (lf 24740152582155) (lf 3260771) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638579237) (lf 8043735266125826129950) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605092925651) (lf 945833992576573454) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675405039931916340) (lf 9002902905366661087258) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14295474309) (lf 963877533110681628) (lf 14295474309) (lf 14295474309)) (node (lf 12685107379) (lf 7600878309163263246382) (lf 12685107379) (lf 12685107379)) (node (lf 9150562459341049888920) (lf 141303619682342) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827377979451) (lf 1098987168514752550) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915343) (lf 7600761199080276983824) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 8043699252721969889338) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 693631310979350540) (lf 14967070935) (lf 14967070935)) (lf 3350935)) (node (node (lf 12550791341) (lf 8043555121041219354652) (lf 12550791341) (lf 12550791341)) (node (lf 12175328519691929477130) (lf 9371927891819419615318) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 136905372803241) (lf 8560027918612425900046) (lf 136905372803241) (lf 136905372803241)) (lf 3277107))) (node (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443187381) (lf 9150368779262130241576) (lf 16443187381) (lf 16443187381)) (node (lf 16443449557) (lf 141297579245594) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511255) (lf 9224470999834437779482) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429905055) (lf 981879282806915107) (lf 14429905055) (lf 14429905055)) (node (lf 4094074925) (lf 9298113871936450363438) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 1157560356110778418) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578660539) (lf 1126035154961088550) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270361) (lf 9371729694952907980816) (lf 270361) (lf 270361)) (node (lf 21743894600) (lf 9372062984415078187066) (lf 21743894600) (lf 21743894600)) (node (lf 1056849) (lf 801717702841647116) (lf 1056849) (lf 1056849)) (lf 3293455)) (node (node (lf 12684992653) (lf 9371783744745506291740) (lf 12684992653) (lf 12684992653)) (node (lf 13758980237) (lf 88520082333708) (lf 13758980237) (lf 13758980237)) (node (lf 16980418765) (lf 9002812826777043746830) (lf 16980418765) (lf 16980418765)) (lf 3522881))) (node (node (node (lf 9961593105863934074890) (lf 3187075) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16577405111) (lf 9371783751342576058408) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415303) (lf 1157562553523453978) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 9224173767756588924964) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 50029725442059) (lf 1144024269602144328) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228341807) (lf 9371909858729212428340) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 945866983227408458) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345000124) (lf 9002920943954426413126) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692598437) (lf 6862891440528599253016) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093634) (lf 9298140907827865796680) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9445732885817342951584) (lf 7748524300655548481548) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473693)) (node (node (lf 7583703087) (lf 7379454321087469649950) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 909804099200434188) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523702319) (lf 9003056021156922195982) (lf 8523702319) (lf 8523702319)) (lf 3244363))))) (node (node (node (node (node (lf 17314365450) (lf 3457357) (lf 17314365450) (lf 17314365450)) (node (lf 7583703081) (lf 7379481342685233922078) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378695822) (lf 1044912088021794828) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1648379043382935598) (lf 738675003834531866) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 96217938911367) (lf 3309947) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989974287311026) (lf 9371846801737359360040) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804116164807) (lf 891802896977936420) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 9076689887159191650340) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 50031738707979) (lf 1080977167783411747) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341879) (lf 9372062981116543303732) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 1157552661139882058) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889951) (lf 9076743949046417866822) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 810742502202318980) (lf 8043492068447412797464) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 9372062992111659581512) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 7748542315054057996300) (lf 1876163) (lf 1876163)) (lf 3490079))) (node (node (node (lf 145140366901264) (lf 3318163) (lf 145140366901264) (lf 145140366901264)) (node (lf 1378133375436873762) (lf 9297996769550045495326) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432081) (lf 78073982926862) (lf 14027432081) (lf 14027432081)) (node (lf 16846315731) (lf 1125984577425555482) (lf 16846315731) (lf 16846315731))) (node (node (lf 792721505079378060) (lf 963877532305375248) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416622761) (lf 9150666016837537234984) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 141299189956646) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554745) (lf 9224480012531250675748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478020867438799962124) (lf 1144052856904466556) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516145) (lf 9298140897932261146678) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 1157562559697469558) (lf 14832738461) (lf 14832738461)) (lf 3162371)) (node (node (lf 3288670245) (lf 7600770212876601507868) (lf 3288670245) (lf 3288670245)) (node (lf 50033081294923) (lf 9371927887421373104206) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 7305604285601620901902) (lf 66528037642313) (lf 66528037642313)) (lf 3391789))) (node (node (node (lf 42333143965709) (lf 3260777) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716799950966136882) (lf 9371927861033094037534) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1744981) (lf 1157552657113350158) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 9002920919765170602010) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 116560313417880) (lf 783713199668355102) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325083) (lf 7600959373956556062766) (lf 12819325083) (lf 12819325083)) (node (lf 67626341195859) (lf 137447611514918) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243630651) (lf 1098989367538040870) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10551960982613844549646) (lf 7379409277394614468624) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105529) (lf 8043735281518988918842) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 9002704739286475030540) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 1523886) (lf 8043591149838238384156) (lf 1523886) (lf 1523886)) (node (lf 119860593516738) (lf 9372081014206750490710) (lf 119860593516738) (lf 119860593516738)) (node (lf 8855486620552901755048) (lf 891790796242862094) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506485))) (node (node (node (lf 918828892453732493) (lf 3342709) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339772796967) (lf 9150395800859894513704) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254355) (lf 909811792090505242) (lf 65426915254355) (lf 65426915254355)) (node (lf 1684415537923153974) (lf 945846087204519972) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 117659959230598) (lf 1144009971319816227) (lf 117659959230598) (lf 117659959230598)) (node (lf 8389107741) (lf 9371927869829187059758) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 1157536168196784198) (lf 138003676356819) (lf 138003676356819)) (node (lf 1135045111048782010) (lf 9076689894855773044786) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1319057) (lf 8043681215233716191248) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 9150512912042392404040) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 1098955282677284876) (lf 2105567) (lf 2105567)) (lf 3375385)) (node (node (lf 1433647) (lf 8043708243428550230044) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 725157614727577612) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573095084) (lf 8560181040999756775438) (lf 138554573095084) (lf 138554573095084)) (lf 3260741)))) (node (node (node (node (lf 13020217476) (lf 3227987) (lf 13020217476) (lf 13020217476)) (node (lf 11879702673) (lf 9371729702649489375262) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 1107974028415385612) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161131920359472) (lf 7748371185964799000602) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 783713206245908614) (lf 3441021) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825655833) (lf 8855364989270316662824) (lf 3825655833) (lf 3825655833)) (node (lf 16577716439) (lf 909817293339967524) (lf 16577716439) (lf 16577716439)) (node (lf 9150697582724241866934) (lf 9002920925262728740900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10404369013426501148682) (lf 981902379597906006) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325111) (lf 8855337975369133785142) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 1157552661676752978) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 9224480031222948347974) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026919682631049348) (lf 8043618169236979400728) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047028807) (lf 9372026965513663807564) (lf 7047028807) (lf 7047028807)) (node (lf 133056343867586) (lf 9224281840953506480140) (lf 133056343867586) (lf 133056343867586)) (lf 3227941))) (node (node (node (lf 1812045835) (lf 3473761) (lf 1812045835) (lf 1812045835)) (node (lf 133603213631667) (lf 9371846796239801221150) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 891801246435426318) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8560090975604278968346) (lf 2007157) (lf 2007157))) (node (node (lf 10537345157) (lf 981868287690563608) (lf 10537345157) (lf 10537345157)) (node (lf 16711622825) (lf 9372080988917983051816) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 111059332055078) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360888) (lf 1044932977064558630) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361549) (lf 7600743184681767469072) (lf 10537361549) (lf 10537361549)) (node (lf 96718788214909369626001440) (lf 9372062982216054931510) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 6567680478356856487948) (lf 8523604059) (lf 8523604059)) (lf 3227907)) (node (node (lf 128105521160357) (lf 9150296715071022415900) (lf 128105521160357) (lf 128105521160357)) (node (lf 50032947060747) (lf 9372062995410194464846) (lf 50032947060747) (lf 50032947060747)) (node (lf 1621357445551554600) (lf 9002704740385986658318) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3522861))) (node (node (node (lf 9887797121271134789642) (lf 3244399) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134702591025331) (lf 9372080983420424912926) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852466261) (lf 1125988427059118094) (lf 7852466261) (lf 7852466261)) (node (lf 9298276040563618513108) (lf 9002956948562189631514) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282224793) (lf 981891931754414110) (lf 12282224793) (lf 12282224793)) (node (lf 138001260109979) (lf 7896134300734210031662) (lf 138001260109979) (lf 138001260109979)) (node (lf 50033349713947) (lf 1157533967831318578) (lf 50033349713947) (lf 50033349713947)) (node (lf 13946306041455445884986) (lf 1098993765584617510) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 122606218076303) (lf 7379454313390888255504) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445588753034933305504) (lf 8855419042361449857082) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 7305649320498383061004) (lf 17114587295) (lf 17114587295)) (lf 3293449)) (node (node (lf 1351112876781576204) (lf 9371765730346996776988) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5167996941) (lf 9298276025712291807322) (lf 5167996941) (lf 5167996941)) (node (lf 1007723) (lf 1098956382188912654) (lf 1007723) (lf 1007723)) (lf 3391803))) (node (node (node (lf 25840603766799) (lf 3309943) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161715) (lf 9150404808059149271080) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907527) (lf 945844442769276954) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775538359) (lf 1125990074983694372) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1515673) (lf 1144021519950659638) (lf 1515673) (lf 1515673)) (node (lf 16980091067) (lf 9371765743541136310324) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 1157552660871446598) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 9002920932959310135346) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1351717) (lf 9150512881256066826256) (lf 1351717) (lf 1351717)) (node (lf 179226167328839) (lf 9298113886230101524552) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105565) (lf 7453286323483111211020) (lf 2105565) (lf 2105565)) (lf 3522841)) (node (node (lf 11879702671) (lf 9298140883638609985564) (lf 11879702671) (lf 11879702671)) (node (lf 5302181903) (lf 1157515273583230988) (lf 5302181903) (lf 5302181903)) (node (lf 8523751531) (lf 7748542316153569624078) (lf 8523751531) (lf 8523751531)) (lf 3211591)))) (node (node (node (node (lf 1171591) (lf 3391829) (lf 1171591) (lf 1171591)) (node (lf 16174686381) (lf 8043600158137004769310) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 1125976881314611212) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011328954544) (lf 9224110711864247484442) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837191354310790) (lf 3359103) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639541) (lf 9150539916047970631720) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 1157540563961659428) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393833) (lf 9002956954059747770404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073901723) (lf 1117012567442522202) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 8855364996966898057270) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 1157562557281550418) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 9003056054142271029322) (lf 1056895) (lf 1056895))) (node (node (lf 1324087979945549858) (lf 9372080980121890029592) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128107668906183) (lf 8043744299713359953998) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007269) (lf 9003056020057410568204) (lf 2007269) (lf 2007269)) (lf 3162407))) (node (node (node (lf 5033385995) (lf 3162467) (lf 5033385995) (lf 5033385995)) (node (lf 133053390684339) (lf 8855364983772758523934) (lf 133053390684339) (lf 133053390684339)) (node (lf 185823505580115) (lf 909815644944941070) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727329169461) (lf 7453376403172240179226) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295441541) (lf 878304192388087836) (lf 14295441541) (lf 14295441541)) (node (lf 67624193450011) (lf 7600869301964008489006) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 115457378631718) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 909835981346619430) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 6198808649475800924176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 9150485882748046737466) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 8559928838321111941132) (lf 6376054815) (lf 6376054815)) (lf 3293443)) (node (node (lf 127555698237604) (lf 8043537106642709839900) (lf 127555698237604) (lf 127555698237604)) (node (lf 12175328519692063703115) (lf 9372081013107238862932) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 128108608430249) (lf 7305649321597894688782) (lf 128108608430249) (lf 128108608430249)) (lf 3506479))) (node (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702322573477) (lf 7895990182247599030312) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368595) (lf 84664945745946) (lf 14564368595) (lf 14564368595)) (node (lf 9298262528114529304756) (lf 9076843004048964386842) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429905049) (lf 981877083783626787) (lf 14429905049) (lf 14429905049)) (node (lf 4094124077) (lf 9298086850338686091310) (lf 4094124077) (lf 4094124077)) (node (lf 104575551798932480008470554) (lf 1157540564901183538) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140204713140411) (lf 1126027458379579430) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1318945) (lf 7379481334988652527632) (lf 1318945) (lf 1318945)) (node (lf 5704884297) (lf 9150666026733141884986) (lf 5704884297) (lf 5704884297)) (node (lf 761937) (lf 9002749775282748817420) (lf 761937) (lf 761937)) (lf 3293453)) (node (node (lf 12684992677) (lf 8855274910680699322396) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 9372063014101892137072) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517069) (lf 7453286324582622838798) (lf 16980517069) (lf 16980517069)) (lf 3440961))) (node (node (node (lf 43433863536651) (lf 3449251) (lf 43433863536651) (lf 43433863536651)) (node (lf 93696104730989123407855654) (lf 8855274917277769089064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 1107974029354909722) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775440087) (lf 8560090981101837107236) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 17044376608779) (lf 981894683016511560) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091053) (lf 9371846808334429126708) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 1126008769299300422) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824769596) (lf 9003056040948131495986) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1315079681447600162) (lf 9372080975723843518480) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 127007083520135) (lf 9371909869724328706120) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777825) (lf 9076599801972504543244) (lf 1777825) (lf 1777825)) (lf 3326235)) (node (node (lf 3288719405) (lf 9372062967922403770396) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 1157522970164740108) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751471) (lf 9224281842053018107918) (lf 8523751471) (lf 8523751471)) (lf 3342663)))) (node (node (node (node (lf 4899151889) (lf 3539287) (lf 4899151889) (lf 4899151889)) (node (lf 32439284441139) (lf 7896044219945569435678) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 738678859104550926) (lf 16174948559) (lf 16174948559)) (node (lf 16443662515) (lf 945840589646381082) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957263) (lf 139651063988259) (lf 5435957263) (lf 5435957263)) (node (lf 12416639157) (lf 8855419032465845207080) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 1157560355171254308) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 9076843009546522525732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119859250954395) (lf 1144046255204073507) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325167) (lf 8855401025763917086774) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1157562558757945448) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 9224480033421971603530) (lf 2105599) (lf 2105599))) (node (node (lf 57727112241189) (lf 6715326497336932417564) (lf 57727112241189) (lf 57727112241189)) (node (lf 127557845983430) (lf 9371909873022863589454) (lf 127557845983430) (lf 127557845983430)) (node (lf 15638257863) (lf 9224479999337111142412) (lf 15638257863) (lf 15638257863)) (lf 3309863))) (node (node (node (lf 42332338626571) (lf 3309923) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538661834789) (lf 8043744273325080887326) (lf 33538661834789) (lf 33538661834789)) (node (lf 981902380739748034) (lf 945844441963970574) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675407238955171892) (lf 9076689881661633511450) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14295670941) (lf 981870486713819164) (lf 14295670941) (lf 14295670941)) (node (lf 138001394393267) (lf 7896026214343152943150) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 135250735710246) (lf 1794139) (lf 1794139)) (node (lf 68727732002907) (lf 1107994367903711270) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 52231030431771) (lf 8043483056850111528976) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 7896134307331279798330) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 6567734521552385032204) (lf 14967070927) (lf 14967070927)) (lf 3416479)) (node (node (lf 12483674284) (lf 9297933718055750565916) (lf 12483674284) (lf 12483674284)) (node (lf 12175328519692063694858) (lf 9150666042126304673878) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132506789159081) (lf 9002749776382260445198) (lf 132506789159081) (lf 132506789159081)) (lf 3309875))) (node (node (node (lf 112711552966797) (lf 3539313) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058213) (lf 9297942731852075089960) (lf 12685058213) (lf 12685058213)) (node (lf 16443482325) (lf 801729254693158938) (lf 16443482325) (lf 16443482325)) (node (lf 69827109511223) (lf 9224480007033692536858) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905031) (lf 927837185984806947) (lf 14429905031) (lf 14429905031)) (node (lf 4094074909) (lf 9371900848231422787630) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 1125997774183022642) (lf 121510733439131) (lf 121510733439131)) (node (lf 138005018534075) (lf 7453376416366379712562) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 270353) (lf 9371765723749927010320) (lf 270353) (lf 270353)) (node (lf 21743960136) (lf 9372080998813587701818) (lf 21743960136) (lf 21743960136)) (node (lf 106390194915959185433296928) (lf 891789696731234316) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375377)) (node (node (lf 1548461) (lf 7527172387765978988572) (lf 1548461) (lf 1548461)) (node (lf 14027432077) (lf 141296773898254) (lf 14027432077) (lf 14027432077)) (node (lf 16980418733) (lf 9076599803072016171022) (lf 16980418733) (lf 16980418733)) (lf 3547567))) (node (node (node (lf 87420906365063) (lf 3195259) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819292339) (lf 7600959370658021179432) (lf 12819292339) (lf 12819292339)) (node (lf 14564384967) (lf 90170758316068) (lf 14564384967) (lf 14564384967)) (node (lf 135805995245751) (lf 7453376408669798318116) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50031738724379) (lf 981896874993221667) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 9150566944242804670516) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 945866981079924810) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 9076707920249398837318) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 8043483061248158040088) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 9371927884122838220872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 876579) (lf 8560181039900245147660) (lf 876579) (lf 876579)) (lf 3490077)) (node (node (lf 3288703017) (lf 8043537107742221467678) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 945844441829752844) (lf 122609439662223) (lf 122609439662223)) (node (lf 7181295663) (lf 9076842997451894620174) (lf 7181295663) (lf 7181295663)) (lf 3260747))))) (node (node (node (node (node (lf 1106053) (lf 3539277) (lf 1106053) (lf 1106053)) (node (lf 7583703057) (lf 7600842271570151194654) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 1157552656979132428) (lf 5436465229) (lf 5436465229)) (node (lf 1648386739964330030) (lf 6567779565245240213530) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 113810124955783) (lf 3375485) (lf 113810124955783) (lf 113810124955783)) (node (lf 1515577) (lf 9150503887250951602216) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 1157533966891794468) (lf 14430134471) (lf 14430134471)) (node (lf 9372063017957968363734) (lf 9224263839749136498724) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10404368998033204142090) (lf 1144027563506122787) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228243487) (lf 9372080995515052818484) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 1157559258209747018) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889919) (lf 9224317901636362715206) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1026919682631073957) (lf 8043537104443686584344) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5973286983) (lf 9372081006510169096264) (lf 5973286983) (lf 5973286983)) (node (lf 1990887) (lf 8560199054298754662412) (lf 1990887) (lf 1990887)) (lf 3522847))) (node (node (node (lf 145140367032336) (lf 3375457) (lf 145140367032336) (lf 145140367032336)) (node (lf 102816619602099) (lf 9371783745845017919518) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948553) (lf 141296773939214) (lf 16174948553) (lf 16174948553)) (node (lf 16846315699) (lf 7305712378589747757082) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638256168252850316) (lf 981863889644052496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 9298239969427482083368) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 108862456250406) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456441) (lf 891810587452260390) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164982626875817996) (lf 5756068777307456864272) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 499769) (lf 9150666024534118629430) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 5682236762817187397644) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 7046766629) (lf 7895918118056491204636) (lf 7046766629) (lf 7046766629)) (node (lf 58829174317131) (lf 9150666037728258162766) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 7453178238191565750286) (lf 66528037642281) (lf 66528037642281)) (lf 3440941))) (node (node (node (lf 42334217707533) (lf 3309929) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950966136868) (lf 9298239963929923944478) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973385299) (lf 1157559254183215118) (lf 5973385299) (lf 5973385299)) (node (lf 136905641205973) (lf 9076707896060143026202) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 116560313385092) (lf 878304192522305566) (lf 116560313385092) (lf 116560313385092)) (node (lf 16845889723) (lf 8855337970971087274030) (lf 16845889723) (lf 16845889723)) (node (lf 52232909905947) (lf 141304022384678) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243499579) (lf 1107996566926999590) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10671579279) (lf 7600770206279531741200) (lf 10671579279) (lf 10671579279)) (node (lf 1450145) (lf 8043744288718243676218) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 9076491715581447454732) (lf 14967038111) (lf 14967038111)) (lf 3383707)) (node (node (lf 1417261) (lf 6863008536317934354460) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9150666044325327929434) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 909805195020779534) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408183))) (node (node (node (lf 918828892453707908) (lf 3211639) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508531) (lf 7379517376979811090472) (lf 65424767508531) (lf 65424767508531)) (node (lf 52232641470535) (lf 909815645750247450) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684412239320891446) (lf 1044925280483065892) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 117659959279750) (lf 981883680853491747) (lf 117659959279750) (lf 117659959279750)) (node (lf 12685107381) (lf 9150666020136072118318) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 945864784204152902) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052310303523002) (lf 9224263847445717893170) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 303139) (lf 9371846788543219826704) (lf 303139) (lf 303139)) (node (lf 1468220762757857351) (lf 9371873840927309676616) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 1107962482066243596) (lf 1826977) (lf 1826977)) (lf 3408153)) (node (node (lf 4228243495) (lf 8043735265026314502172) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1157503178955145228) (lf 5302214727) (lf 5302214727)) (node (lf 131956697825452) (lf 9002902898769591320590) (lf 131956697825452) (lf 131956697825452)) (lf 3293509)))) (node (node (node (node (lf 1155205) (lf 3277139) (lf 1155205) (lf 1155205)) (node (lf 16174686383) (lf 6862999530218191224862) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 1157560353560641548) (lf 7583965261) (lf 7583965261)) (node (lf 16175145169) (lf 8560027925209495666714) (lf 16175145169) (lf 16175145169))) (node (node (lf 927828394321764486) (lf 3473789) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8120639543) (lf 9150512894450206359592) (lf 8120639543) (lf 8120639543)) (node (lf 16577650887) (lf 1157536165915082788) (lf 16577650887) (lf 16577650887)) (node (lf 9372063017957162926262) (lf 9076707901557701165092) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 102815008792731) (lf 1135024766928781398) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 9150485880549023481910) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 1157559258746617938) (lf 8389369933) (lf 8389369933)) (node (lf 1153061709118423230) (lf 8560235117180634153034) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 30239724216359) (lf 9371846792941266337816) (lf 30239724216359) (lf 30239724216359)) (node (lf 663625) (lf 9372062994310682837068) (lf 663625) (lf 663625)) (node (lf 1908965) (lf 8560235083095773691916) (lf 1908965) (lf 1908965)) (lf 3260709))) (node (node (node (lf 5033271307) (lf 3490145) (lf 5033271307) (lf 5033271307)) (node (lf 102266796671155) (lf 8043699237328807100446) (lf 102266796671155) (lf 102266796671155)) (node (lf 50033618231379) (lf 891790800202547214) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 9002812833374113513498) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147990681) (lf 981891931351760920) (lf 12147990681) (lf 12147990681)) (node (lf 16711622809) (lf 8043618180232095678508) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 141300800765990) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 1098976173398310950) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684861595) (lf 8043465042451602014224) (lf 12684861595) (lf 12684861595)) (node (lf 1564861) (lf 9372080996614564446262) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 7305550241306580729868) (lf 6376087583) (lf 6376087583)) (lf 3252619)) (node (node (lf 101166882300068) (lf 9297870667660967264284) (lf 101166882300068) (lf 101166882300068)) (node (lf 58829040082955) (lf 9372081009808703979598) (lf 58829040082955) (lf 58829040082955)) (node (lf 1621361843598065704) (lf 9076491716680959082510) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3359023))) (node (node (node (lf 86321394720901) (lf 3260783) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915996995749) (lf 7379481348182792060968) (lf 103915996995749) (lf 103915996995749)) (node (lf 7852499029) (lf 1157562552718147598) (lf 7852499029) (lf 7852499029)) (node (lf 9298276040563618513076) (lf 9076743924857162055706) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429708441) (lf 1080950779503992862) (lf 14429708441) (lf 14429708441)) (node (lf 16845856923) (lf 8043708253324154880046) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694811) (lf 909824992068845618) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946297033705294348346) (lf 1126015363751493670) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12819095695) (lf 8043537100045640073232) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 9150566947541339553850) (lf 1630403) (lf 1630403)) (node (lf 778333) (lf 7453223273088327909388) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 11879686309) (lf 7379535384781250838556) (lf 11879686309) (lf 11879686309)) (node (lf 5436448781) (lf 9372063002007264231514) (lf 5436448781) (lf 5436448781)) (node (lf 876619) (lf 1107963581577871374) (lf 876619) (lf 876619)) (lf 3350935))) (node (node (node (lf 43432789811215) (lf 3342711) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258023) (lf 9371765736944066543656) (lf 65424633258023) (lf 65424633258023)) (node (lf 12617996333166656897094) (lf 1157540563290570778) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204444672231) (lf 7305712384087305895972) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1777817) (lf 981886979388424227) (lf 1777817) (lf 1777817)) (node (lf 12685058221) (lf 8043618184630142189620) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 1157559257941311558) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619388) (lf 9076707909254282559538) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10773132750418941878306) (lf 9371873810140984098832) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118211393167559) (lf 9371900862525073948744) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810593) (lf 7748434228663000907788) (lf 1810593) (lf 1810593)) (lf 3244315)) (node (node (lf 12819226767) (lf 9371927859933582409756) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 88520081588236) (lf 6375989263) (lf 6375989263)) (node (lf 7584178255) (lf 8560199055398266290190) (lf 7584178255) (lf 7584178255)) (lf 3227975)))) (node (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 16174686377) (lf 7379535385880762466334) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 1157562552583929868) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 801725399423041562) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 9298113868637915480104) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 1157552658589745188) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 9076743930354720194596) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 102265185861787) (lf 1135026961187029027) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819292319) (lf 9150512902146787754038) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1099005861085216872) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 9076843030437243453514) (lf 1056893) (lf 1056893))) (node (node (lf 1324087980348203042) (lf 6198817663272125448220) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1044953874766045382) (lf 8855401038958056620110) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1876133) (lf 9076842996352382992396) (lf 1876133) (lf 1876133)) (lf 3211559))) (node (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 133053390700723) (lf 9150512888952648220702) (lf 133053390700723) (lf 133053390700723)) (node (lf 185823505596499) (lf 909805198712061966) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407239156768852) (lf 7748524308352129875994) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14295670937) (lf 900827138327379996) (lf 14295670937) (lf 14295670937)) (node (lf 67623924949019) (lf 7822230230848925761582) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 141301337702438) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979499) (lf 945864778902454310) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1302559) (lf 6862891436130552741904) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 9298059835337991585850) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 9002650696090946486284) (lf 6375989279) (lf 6375989279)) (lf 3318163)) (node (node (lf 127555698294953) (lf 6862963500321660567580) (lf 127555698294953) (lf 127555698294953)) (node (lf 12175256455500821782538) (lf 9150566962934502342742) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108474212521) (lf 7453223274187839537166) (lf 128108474212521) (lf 128108474212521)) (lf 3162419))) (node (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443154611) (lf 8043564134837543878696) (lf 16443154611) (lf 16443154611)) (node (lf 14832804051) (lf 88521021112346) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040562678857908) (lf 9224416956638909235226) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282224775) (lf 1135014319756378152) (lf 12282224775) (lf 12282224775)) (node (lf 4094124061) (lf 9371873826633658515502) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 1157552659529269298) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067229371) (lf 1108019656671526950) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 270367) (lf 7600842263873569800208) (lf 270367) (lf 270367)) (node (lf 178126521466952) (lf 9298239979323086733370) (lf 178126521466952) (lf 178126521466952)) (node (lf 729169) (lf 9076536751577721241612) (lf 729169) (lf 729169)) (lf 3211535)) (node (node (lf 11611185293) (lf 9150422815860589019164) (lf 11611185293) (lf 11611185293)) (node (lf 14832738507) (lf 9372081028500401651824) (lf 14832738507) (lf 14832738507)) (node (lf 16980517037) (lf 7748434229762512535566) (lf 16980517037) (lf 16980517037)) (lf 3473729))) (node (node (node (lf 43433863667727) (lf 3506553) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639155) (lf 9150422822457658785832) (lf 12416639155) (lf 12416639155)) (node (lf 135804250415315) (lf 1157560354500165658) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775440055) (lf 9002812838871671652388) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 32437673631771) (lf 1117002666804314147) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 9371864822732938641460) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 1157562556476244038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 7748542346939895201862) (lf 16980599029) (lf 16980599029))) (node (node (lf 99517413531813) (lf 5829873772398985314328) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 8855419050058031251528) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 9224173754562449391628) (lf 2105553) (lf 2105553)) (lf 3391773)) (node (node (lf 3288719401) (lf 9372080982320913285148) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 891801246301208588) (lf 122609439695047) (lf 122609439695047)) (node (lf 7583948847) (lf 8560235084195285319694) (lf 7583948847) (lf 7583948847)) (lf 3162443)))) (node (node (node (node (lf 4899282961) (lf 3359067) (lf 4899282961) (lf 4899282961)) (node (lf 11289668611578937106466) (lf 8043618172535514284062) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027448465) (lf 1157515273717448718) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 1044919782924927002) (lf 16846348531) (lf 16846348531))) (node (node (lf 5436219409) (lf 711647908310794256) (lf 5436219409) (lf 5436219409)) (node (lf 12416639145) (lf 9150566937645734903848) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 1125990077601628196) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 9224416962136467374116) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 119859250970779) (lf 1144046259834699888) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325151) (lf 9371909859828724056118) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 1157560360539963508) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 9003056058540317540434) (lf 2105597) (lf 2105597))) (node (node (lf 3288670247) (lf 6862900449926877265948) (lf 3288670247) (lf 3288670247)) (node (lf 1044953874766045382) (lf 8855419053356566134862) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577781959) (lf 6051225688587089690638) (lf 16577781959) (lf 16577781959)) (lf 3326247))) (node (node (node (lf 42333143932939) (lf 3342691) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987412517) (lf 8855419026968287068190) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771796639938) (lf 945833995731091470) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664576181) (lf 9224263834251578359834) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295670917) (lf 981891931620196380) (lf 14295670917) (lf 14295670917)) (node (lf 12685107355) (lf 9150404811357684154414) (lf 12685107355) (lf 12685107355)) (node (lf 67626206978131) (lf 141303753916454) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732002875) (lf 1126008766681628710) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10551960966121102983182) (lf 9371648630159615164432) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 2105533) (lf 8043708259921224646714) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 7305604284502109274124) (lf 17114587355) (lf 17114587355)) (lf 3449251)) (node (node (lf 12483674284) (lf 8043564128240474112028) (lf 12483674284) (lf 12483674284)) (node (lf 120410416455883) (lf 9372026971011221946454) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 9076536752677232869390) (lf 136904835670185) (lf 136904835670185)) (lf 3326259))) (node (node (node (lf 774704907479523460) (lf 3178869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16443154597) (lf 9371729708147047514152) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269854716114) (lf 1157522971104264218) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440148023) (lf 801730896981180452) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100066162573446) (lf 981880382318559267) (lf 100066162573446) (lf 100066162573446)) (node (lf 8389107765) (lf 8855401021365870575662) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 1157562555134066738) (lf 138003542139083) (lf 138003542139083)) (node (lf 1144052860663513306) (lf 7748524321546269409330) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1319071) (lf 8043618164838932889616) (lf 1319071) (lf 1319071)) (node (lf 21743960140) (lf 9150503904843137646664) (lf 21743960140) (lf 21743960140)) (node (lf 1827037) (lf 909804095509151756) (lf 1827037) (lf 1827037)) (lf 3408145)) (node (node (lf 1417357) (lf 8043681221830785957916) (lf 1417357) (lf 1417357)) (node (lf 14832738445) (lf 141302814277665) (lf 14832738445) (lf 14832738445)) (node (lf 15369609389) (lf 9224173755661961019406) (lf 15369609389) (lf 15369609389)) (lf 3178821))) (node (node (node (lf 96216999387271) (lf 3219847) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802505322675) (lf 7896107275837910876200) (lf 135802505322675) (lf 135802505322675)) (node (lf 16577667287) (lf 141298250334244) (lf 16577667287) (lf 16577667287)) (node (lf 140204310323415) (lf 7748524313849688014884) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 32437673615371) (lf 1144026463994478627) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341883) (lf 9371927873127721943092) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 1157540566511796298) (lf 1810525) (lf 1810525)) (node (lf 8523833463) (lf 9224281872839343685702) (lf 8523833463) (lf 8523833463))) (node (node (lf 99517413499013) (lf 9371648634557661675544) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 9298239987019668127816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 23757406242) (lf 9002902897670079692812) (lf 23757406242) (lf 23757406242)) (lf 3522845)) (node (node (lf 3288702993) (lf 6862963501421172195358) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728646) (lf 1157540562351046668) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8523472943) (lf 9224416950041839468558) (lf 8523472943) (lf 8523472943)) (lf 3293515))))) (node (node (node (node (node (lf 1597573) (lf 3162451) (lf 1597573) (lf 1597573)) (node (lf 11879702701) (lf 8043564129339985739806) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 1098955282677243916) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 7305649328194964455450) (lf 1974385) (lf 1974385))) (node (node (lf 113811198697607) (lf 3391869) (lf 113811198697607) (lf 113811198697607)) (node (lf 3825655861) (lf 9298077839840896450600) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 909817289648668705) (lf 16577650899) (lf 16577650899)) (node (lf 9372063017957968363702) (lf 7748542328248197529636) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10404369013426501156891) (lf 1144030862041055267) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341871) (lf 8043618185729653817398) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1157560357721391178) (lf 6241820749) (lf 6241820749)) (node (lf 1153061709118619870) (lf 9003056051943247773766) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1026915284316102788) (lf 7600842268271616311320) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047028807) (lf 8043708269816829296716) (lf 7047028807) (lf 7047028807)) (node (lf 1892547) (lf 9002920912068589207564) (lf 1892547) (lf 1892547)) (lf 3178789))) (node (node (node (lf 145140367032344) (lf 3408225) (lf 145140367032344) (lf 145140367032344)) (node (lf 133602945179827) (lf 7600959365160463040542) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027399313) (lf 801729253887852558) (lf 14027399313) (lf 14027399313)) (node (lf 16309182643) (lf 7453286331179692605466) (lf 16309182643) (lf 16309182643))) (node (node (lf 936845490254913678) (lf 1135014318145765392) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16711622837) (lf 9372026945722454507560) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 141300532297766) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 909824986230177830) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164998020239958042) (lf 5829855753602429288464) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 466993) (lf 9372026953419035902006) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 6051171644292049518604) (lf 6376087639) (lf 6376087639)) (lf 3195139)) (node (node (lf 89464347826477860678582308) (lf 8043492070646436053020) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 43435877294091) (lf 9298239990318203011150) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129453998121) (lf 7748326143371455447054) (lf 62129453998121) (lf 62129453998121)) (lf 3457325))) (node (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 9372026940224896368670) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820755) (lf 1107974028549603342) (lf 6241820755) (lf 6241820755)) (node (lf 136905641074869) (lf 9224281848650087874586) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 116560313417860) (lf 927828389891694622) (lf 116560313417860) (lf 116560313417860)) (node (lf 12550824091) (lf 9150485876150976970798) (lf 12550824091) (lf 12550824091)) (node (lf 52232909840411) (lf 891810593559330866) (lf 52232909840411) (lf 52232909840411)) (node (lf 67627146502203) (lf 1126010965704917030) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 12819095707) (lf 7895918111459421437968) (lf 12819095707) (lf 12819095707)) (node (lf 2105521) (lf 9298122885732774887482) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 738667307253137420) (lf 17114587343) (lf 17114587343)) (lf 3178761)) (node (node (lf 26941055082509) (lf 7896026204447548293148) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448843) (lf 9298239996915272777818) (lf 5436448843) (lf 5436448843)) (node (lf 9150666052579047833768) (lf 945833992576614414) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424567))) (node (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 8043600163634562908200) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907539) (lf 909811795781828634) (lf 65427317907539) (lf 65427317907539)) (node (lf 1684415537855774774) (lf 1098968476816818212) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1253401) (lf 981884780365135907) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 9372062977818008420398) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356763) (lf 1157540566243360838) (lf 138003676356763) (lf 138003676356763)) (node (lf 2072701) (lf 7748542335944778924082) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 7896134284241535614992) (lf 319523) (lf 319523)) (node (lf 179225630408775) (lf 8855392028460266979400) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810649) (lf 1125976880844161036) (lf 1810649) (lf 1810649)) (lf 3424537)) (node (node (lf 3154436111) (lf 8855419025868775440412) (lf 3154436111) (lf 3154436111)) (node (lf 43435743043599) (lf 725164211797442572) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554572898476) (lf 9076689875064563744782) (lf 138554572898476) (lf 138554572898476)) (lf 3342661)))) (node (node (node (node (lf 11074117765) (lf 3293523) (lf 11074117765) (lf 11074117765)) (node (lf 11879686313) (lf 8043591150937750011934) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 1125976880844120076) (lf 5436448785) (lf 5436448785)) (node (lf 16175145137) (lf 9002749782979330211866) (lf 16175145137) (lf 16175145137))) (node (node (lf 927837190414786694) (lf 3506557) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825639465) (lf 9371873823335123632168) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 945846087204503585) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372058511608756486326) (lf 9224281854147646013476) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120407194837147) (lf 1080983764853276707) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 9371846809433940754486) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1157560358258262098) (lf 6241755165) (lf 6241755165)) (node (lf 1153061708849987774) (lf 9002956974950468698186) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10846928735012546469922) (lf 9372026936926361485336) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 729161) (lf 9372081008709192351820) (lf 729161) (lf 729161)) (node (lf 16443580645) (lf 9002956940865608237068) (lf 16443580645) (lf 16443580645)) (lf 3309861))) (node (node (node (lf 1812062219) (lf 3514795) (lf 1812062219) (lf 1812062219)) (node (lf 1089973376620331187) (lf 7896134291938117009438) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1522266157846528083) (lf 1157533965415399438) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867061) (lf 9076599809669085937690) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295474329) (lf 878288799225069596) (lf 14295474329) (lf 14295474329)) (node (lf 1531963) (lf 7527172396562072010796) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 115454224154657) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302006923448) (lf 1107983372787269670) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14832345243) (lf 9371630615761105649680) (lf 14832345243) (lf 14832345243)) (node (lf 1564857) (lf 8043681238323460374586) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 7453124193896525578252) (lf 6376054863) (lf 6376054863)) (lf 3260675)) (node (node (lf 1044936280432255140) (lf 9371657643955939688476) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 58829979639883) (lf 9150666041026793046100) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 738668406764765198) (lf 136905372803303) (lf 136905372803303)) (lf 3440943))) (node (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460787) (lf 7600842277067709333544) (lf 134702859460787) (lf 134702859460787)) (node (lf 12544308438262711230546) (lf 738678859909857306) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040563618382004) (lf 9224317877447106904090) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12282175623) (lf 1144001175226703902) (lf 12282175623) (lf 12282175623)) (node (lf 9224227824150620029082) (lf 8855364992568851546158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072629275) (lf 1157536166854606898) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306040904549089338) (lf 1099005860212703270) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 14966579343) (lf 8855193839290336739344) (lf 14966579343) (lf 14966579343)) (node (lf 1663171) (lf 9298140900131284402234) (lf 1663171) (lf 1663171)) (node (lf 778329) (lf 7748371178268217606156) (lf 778329) (lf 778329)) (lf 3178765)) (node (node (lf 11879686285) (lf 7527109337371195686940) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493458444) (lf 9372081016405773746266) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8255266891) (lf 1125977980355788814) (lf 8255266891) (lf 8255266891)) (lf 3375425))) (node (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 65425170161703) (lf 7379535391378320605224) (lf 65425170161703) (lf 65425170161703)) (node (lf 12618104422856315822162) (lf 1157552657918656538) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204444672215) (lf 7453286336677250744356) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14564139161) (lf 981891933633462330) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 7822320306140008218676) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1107994370789785670) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 9224281861844227407922) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315075283132653602) (lf 9372026932528314974224) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 127007486189767) (lf 8855401035659521736776) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777873) (lf 8560090967907697573900) (lf 1777873) (lf 1777873)) (lf 3277083)) (node (node (lf 104465417232526) (lf 9298239962830412316700) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858300615) (lf 141296639721484) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584178223) (lf 9002920913168100835342) (lf 7584178223) (lf 7584178223)) (lf 3260743)))) (node (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (node (lf 16174686353) (lf 7527109338470707314718) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 725164211931660302) (lf 14027448525) (lf 14027448525)) (node (lf 16846332147) (lf 891797393312628762) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973581) (lf 3539327) (lf 1140973581) (lf 1140973581)) (node (lf 8120639529) (lf 8855401018067335692328) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 1098968479837356068) (lf 5973401625) (lf 5973401625)) (node (lf 66528440295481) (lf 9224317882944665042980) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 119857371906203) (lf 1144034160575987747) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325175) (lf 9371873831031705026614) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 1157559260223012968) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 9224416983027188301898) (lf 1056889) (lf 1056889))) (node (node (lf 1384489) (lf 6346391615862070296604) (lf 1384489) (lf 1384489)) (node (lf 118761216090310) (lf 9150548944137946316878) (lf 118761216090310) (lf 118761216090310)) (node (lf 16443547813) (lf 9224416948942327840780) (lf 16443547813) (lf 16443547813)) (lf 3227943))) (node (node (node (lf 15944059559947) (lf 3228003) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 9371873817837565493278) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 1157536164438687758) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768820) (lf 8560181047596826542106) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 12147990661) (lf 954870333855924252) (lf 12147990661) (lf 12147990661)) (node (lf 11584834534455804051482) (lf 9371756733043346669614) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711884953) (lf 141302814277670) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979483) (lf 1044943972181000230) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870927) (lf 7379400270195359711248) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 9371846811632964010042) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 6051225687487578062860) (lf 8523603999) (lf 8523603999)) (lf 3326211)) (node (node (lf 1044936280432255140) (lf 7379472334386467536924) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 12175328513094859710474) (lf 9298140915524447191126) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 136905372803273) (lf 7748371179367729233934) (lf 136905372803273) (lf 136905372803273)) (lf 3195187))) (node (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622757) (lf 8855220874082240544808) (lf 12416622757) (lf 12416622757)) (node (lf 16443416787) (lf 84671052693530) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 9076897047244492931098) (lf 2023543) (lf 2023543))) (node (node (lf 14429708423) (lf 963877534184423468) (lf 14429708423) (lf 14429708423)) (node (lf 8389107771) (lf 9150539919346505515054) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 1157559256599134258) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067032763) (lf 1126034055449444390) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270365) (lf 8855220860888101011472) (lf 270365) (lf 270365)) (node (lf 178126521466952) (lf 9298276008120105762874) (lf 178126521466952) (lf 178126521466952)) (node (lf 1056857) (lf 9224110704167666089996) (lf 1056857) (lf 1056857)) (lf 3244303)) (node (node (lf 1417381) (lf 9297996768450533867548) (lf 1417381) (lf 1417381)) (node (lf 121509793849485) (lf 9372081032898448162936) (lf 121509793849485) (lf 121509793849485)) (node (lf 16174915757) (lf 8560090969007209201678) (lf 16174915757) (lf 16174915757)) (lf 3506497))) (node (node (node (lf 9961593097067841052682) (lf 3539321) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 135802102669491) (lf 9297996775047603634216) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384979) (lf 1125988427864424474) (lf 14564384979) (lf 14564384979)) (node (lf 136905775308983) (lf 9076599815166644076580) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50029859676187) (lf 1135017070347386952) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 9150539922645040398388) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 945866977925742625) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 8560199086184591867974) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 95119098552453) (lf 6198808653873847435288) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007486173319) (lf 9150566955237920948296) (lf 127007486173319) (lf 127007486173319)) (node (lf 1712289) (lf 7453376395475658784780) (lf 1712289) (lf 1712289)) (lf 3440925)) (node (node (lf 3288719377) (lf 6862945487022662680606) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 909815644810723340) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523702351) (lf 9002956941965119864846) (lf 8523702351) (lf 8523702351)) (lf 3195211)))) (node (node (node (node (lf 4899282969) (lf 3391835) (lf 4899282969) (lf 4899282969)) (node (lf 1378131176279400482) (lf 8855274911780210950174) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432137) (lf 78067875979278) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 1098962979258679322) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 783705503086960656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 9298140890235679752232) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 1157562554194542628) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 9076897052742051069988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 1144050653250650147) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 8855419040162426601526) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 1157562559563251828) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 9076843034835289964626) (lf 2105593) (lf 2105593))) (node (node (lf 3825541159) (lf 7379409283991684235292) (lf 3825541159) (lf 3825541159)) (node (lf 127557846040777) (lf 9150566958536455831630) (lf 127557846040777) (lf 127557846040777)) (node (lf 135255501365446) (lf 693632410490978318) (lf 135255501365446) (lf 135255501365446)) (lf 3424553))) (node (node (node (lf 42334217674763) (lf 3178857) (lf 42334217674763) (lf 42334217674763)) (node (lf 64325524299813) (lf 9150566932148176764958) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089990970819895490) (lf 1157540562485264398) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 134706483601589) (lf 7748542322750639390746) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 98966516727940) (lf 1135014318951071772) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845873339) (lf 7600896323561772761134) (lf 16845873339) (lf 16845873339)) (node (lf 51133398278171) (lf 137447141064737) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727731871803) (lf 945866977925742630) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10551960982613844549658) (lf 6198817656675055681552) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515697) (lf 9298086856935755857978) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 7748326142271943819276) (lf 14967070879) (lf 14967070879)) (lf 3482023)) (node (node (lf 1425580) (lf 9371729701549977747484) (lf 1425580) (lf 1425580)) (node (lf 113263389532354) (lf 9298276023513268551766) (lf 113263389532354) (lf 113263389532354)) (node (lf 9150666052579048063176) (lf 9224110705267177717774) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391797))) (node (node (node (lf 918820095555379332) (lf 3277173) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9002857885867424759972) (lf 7527082322370501181480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 891801247240732698) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 891802890870767652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117658348617862) (lf 1080959575597105187) (lf 117658348617862) (lf 117658348617862)) (node (lf 4094009373) (lf 9150548926545760272430) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 909835981346619425) (lf 121510733373595) (lf 121510733373595)) (node (lf 1144052860663513274) (lf 8560181060790966075442) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1319069) (lf 7527172381168909221904) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 9371864833728054919240) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 945832893064986636) (lf 1827033) (lf 1827033)) (lf 3457297)) (node (node (lf 11611185293) (lf 9371846795140289593372) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989769868) (lf 141303619682337) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16980222125) (lf 7453376396575170412558) (lf 16980222125) (lf 16980222125)) (lf 3195205))) (node (node (node (lf 113809185431687) (lf 3244411) (lf 113809185431687) (lf 113809185431687)) (node (lf 16577388723) (lf 8043681228427855724584) (lf 16577388723) (lf 16577388723)) (node (lf 122609976631495) (lf 801730904430362660) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310323383) (lf 8560181053094384680996) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 50029859659787) (lf 981897974504865827) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228309039) (lf 9150666023434607001652) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 1044946171204288545) (lf 6241869909) (lf 6241869909)) (node (lf 8523800671) (lf 8560235114981610897478) (lf 8523800671) (lf 8523800671))) (node (node (lf 125906229502117) (lf 6198817661073102192664) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9372026963314640552008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 9076689873965052117004) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 7583703085) (lf 8043555122140730982430) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 1044912086343491596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648386740367212622) (lf 9076897040647423164430) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p36699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e92594c56b0ac6297c279871d0b0a0cd410e8c5d0afe0d3c0b3871f068e192c326823704ba02f4640800b002607bc61481bf005e071458dc0031e7205ca10ec56b0ac6297c279834f09761c7c38e871b163615fc2c286df055e3d0458b8d0d0c96193410e826104da343c2ce85990d12339c685845f1f822ca43cd87350fe23e8a7e0c1e7187e004c7dfc0bd00152ca60b38fc1032108762bf85850e3a1c7c32682370c9608640b387210ae2158c1a18335043a1ed43db87250e521f743ca87eb10ca3f0c1418d0f1f7e2ca422f848f1a16199c332837506e22c4c0c785a50b522c2a589c5fd0be62c4a7e1c57f0b0a1c7438f864d02ce166468581931f83066c12e8c929f7f3dbc61f8443069e0d0c19a82831652167c00a83f7077e0dec1e2838306a92c5e2c2857f0432059c38f871d1f7e10d4219845f0886192c7e082230f6e1ee439487310f2a20e47b78c45162e166468b8f518342064a58bc1670e421c6c1a18335050634742348ced07ee3d4432c8b27162e17b42be4f6f82ce3dba7e0c71f0e36098413686891a393efe2c2857f02ce1c7c38e871b1012203c39487350fd61eec111822104c209b411b864d1a3a16742cc868919da345c7dec45f1f453d0625d8f409f77117c21a4fb984da3ede2348f949e830abc7a084490afe10cc40387250fba3e7a7dac62f0c5a08847d9cf9308653ec6411880e9f573eac2be4faf8c663eb62be84331f5720e47d4c84f10193e9e0dc85e29f2f00440c54f418b0a15fc0b387210e3e1c7438d8f410b3a16646738d0b1f2e0984344845f1f461fac39487b71eea324c7d2c1d70bc53e8e1c583689f2f059c390871d04461edc39487950bc6075c0c9819b19253d0610c81670e421c7c1a183350506343c13682230f6e1ee439487310f2a1fac43288391652342c34986631f2e2c92594c57f02ce1c8438f871b0b36339c0c98195032e17241c183670bea17f45934b1b94be08642b5856309e6059c390871f0e3a1c6c1a183351e82160430b861d0db60a0c58d8d0f1a1a09b45948ce71f463d443498d0b0b7e17041c1819703261e543cd87290e6a1edc3f8821f06d218bc32c8b2c9f471c8438e8fa1877a1782594c335069e0d1c59483f703de070a594cd0f04da086419a83430506059c390871f16520e0c7a886931a1617040cb81930f261e5443c87290fba1edc1ad8631043d3d46390871f0e362cac59285f116292ca600b837c9637086419a8343050616042b5856309e60d3c25d87210e3a3d4459485e1078a0ef47d08d1d0e421c6c2b88563091e33b42348b1b163a17c45884fa1868e0cd47d08435100e1c940e187dd03de0d6400a838306f93e8622f801707012ca67a88219066a0d0c1418b289f3f1c8438e85e1078a3e76224835c9653059c25d8b290e621e640e181e303292ca638f871d0f72203410f8b2908653e662be879510fa20d27a8c4bb02ce09b468e8f51043607047cc8731101a3e6e22484329f3307143c681d702e6326a7a8c26d1a3a12ec0b387210e3e1c6c2248433101a203c398873510721eec1108f5116b22d4c7cbc5eb0af93d46390871d0e3618bc2be8b5b0bd62d527a0ca5f0ad6158c279834f0976059c38f871d0e361b7c157858b1ea2098413686871a1e3d0421985930b2a203c68e8c9b0e6a1eec7ba4f95886a088c7c9c80f10461eea7a8c1670e3e1c6c11187b50f761c9439a8787101e3e4c21a8f5108be1a127c9c1670b2616542c68d0d1926342c11e819b02e13d460b382230f761cd44078433086a086419a834305063d447a04f6f83ce06527a8c71f0e360d1c1a185930b2a16340d784491eaa29ac32c8a6c9e83164c2248d1c94bf12ec38e871b06860cd41a8862309d21b7c15782c91ede162c542828314be3d047a84f8f90fa1eda7adc19b03253d460b38f511a0e09b411187b70e5216542c687951eb6064a7a8c5cd1ea23da463a4f5180663d441dd8f6907ca33c27b4c16704da2a1e2be8f690445297e1a8858b0976333c62e85cd0066297a542c71f0e36121c3424a5f999e059c390871d068e0d0c19e85930b2a163466b825f190233540d7819b14be07747c785e694bf333c38f871d0aea15ac1ef8bf307962a1c542862f14bd3e462f08f8f878a3d627b7c4e91edd2ca6318863316513e363ca87290f6e088a7c5c011018d3e262bf87210e3e15d42b8859b072e17227c3c01100153e160ca8f839e521eda7c0cd1d1eff09b41114f7d907215f27bdc7b51ef321e43c34f779eea3da42be4f75847a08827b7cf751edd1d3e43c874e9eeb15fc390871d1ee715d42b585e31ee307741ef4f6f8afe3db6390871d0bc13dae38f871d08ae192a7b4c8391ecf213c3dc4f658cbe2b9a7b1c65d17553d867a783ba9ebf0eec7aec8230ff93d6e646819b1a053d667a783b89eaf00540054f559932066c68b4f538e421c7c38d8aa9154617cc52c4f5182ce3d3e39687f89e9b0eec7a5c36b1e933ccc3fb4f478fea3d1643c87dc9e871c7c38d84830d093d0600b8485087a038c79fc0b300153cf6009800a9e7709543264f398f0e21e43914f378afa0dac79ac8351e6721f43f5472d8e5a3cc641b857c95671c7c38e8ab315a218bc5694f2f974617cc5ce4f2d890a1102795c867106d3ca643e87949e4f059c0ca4f2582d20872791c169043d3c861a38343035d) (ReplayFast.packedGroup 6 0x256e1ad85559e8a1fa221cc71b0e3a2cb438f8b2b0872163482e85931a2e18b458c862f15d615c405a89890b2a15d41a3834320a910e682e871b0e3e2cac3908b270e3a2cb438885710ad6178c2f08439161e15442aa849b09462c644c4845d0c5602bc4e582e30de6221c39d849f10a6256c102860a961f10e438e871b0e3e2cac59685710ad62c3c315862d08ba2c62835c4cf19f92c3e82e871b0e3e2cac3908b270e3a2cb4388857506920d1c58789cb02ae14441718a6d0de60c9c443888f0e761d04429877b0c1604a420a80350152256a587c7210e3a17842f1905d0e361c7c5958b270e222c3c34e88710e7a215424f895b20c3081420a860a963b0b743794b0f85320a4c4c480ad15d529b617185110d3a1bcc43788eb9112221a21cc71b0e3e2cac8308a6d052e10ac390871d0bc2178c82e8b2d0e22204c58c906d08721a743178aeb093e256c00c80b51311127e2ba8349068e41aa21cc7110e3a1c6c596871f16564174215906114da0a5c4098b1911d615d42b88495093e2c7458784390b160dc41cb506d8e361c8459382030e3a17842f1905d0e2215d41a4834710e21cf442a860b082a256c835c0550151204e316849b0a121a74227881310dd419e833835ca0d30d54833c7e70f2205ca832c6191ed5418e3c787e590461f92830c34706863ce40d6505f9e7206da82ec71b0e422c9c38f8b2b0b462c3c82dc5a120b315d42b8839e8ed71d0c3b5505784ba193282ac39f036e2c3c00f8a6ca0a70d64828c57d0fba413e43c8832a09b1444171812720971dec3a0888f0de5412619e8335043a0b3a81bc623206d0b2e31282cb0469411e2c08234a08b00c41db504387ca33d2820c435207f000c406884f0e5d40f60a28116a07700943c9874790f21d1a81ccf99032940de38e871b0dba13b410e4fc98f3a3f241b45035890a40a2819c017205140c638d85470af140be2dc86b09377083c0ba81ac936b26d416b82d3137526d64da82e113ad40b638b84950a4e156a815d0130fa540a61a68380a04f107c1cb5011a02204a2812c5630805408e19a856302a1289e51384f2a04316440c4501f8a360f7a80ec7d10655289e21d843d0c4613da501ca2700de01b45014a27944e01ac561501b82ea06da344c6890b0a1a3280cc6210465405e2c4800aa02b1d0c41850138e7a21c2808c55b0eea222441347a391121e8a807c15f0a46016c09948139112204a416c741105a156a449c8951125403674b84cb1d1d402e44487be848b091419587bf11121f42804c6250469401e2de86b097d72fac5f4834aa00b0c2c0e15003993a327c1a54777825209143bb87c190e61f02800c61d0b153ffe30b858a9ffb05d4176825e9ff716342c54ff98a7e13ca7fbc251017d3fd6312858a9fe71fe44054ff19046220a7f7c1d703813f9e1718fe69fdb1e5c3abc8670ead3fae1a783c29fd30b240e14379869a0de27f3c7150a220cac09487d111121dd27f2c32b10ae21643ea4fe39112214a7f0c80b1fbf219c43f4fdd83ba01727edc1d500b93f66310858a9faf225440b4ba79f320642542c8350af929d6390871d0e362eb42f98ba694e713347c046c78aea0d241a3805501491aee38e871b0d761af436186c7179d29be390871f14ea29bc2d18a728d83187c54246bb8e3a1c6c3608b510d762d6a360c6c10d6a2d3a7a8cf5106cd3f5641187f08e571cac0014fd384c2039239cc79d086a1ce44084fd19ef21e4a5aec3cb16b92eee390871f17751cd600187338e6a1cca7e7c3bb1e920d9a7e6c7390f393f2e3ce836b1f931ce43f9475590fa1d527e3c1a103213f16242801701c93e360b38f8d03293e160b3826d1f0a29827a8c7f110461e6a394c7290f2a3d427e1c13501c93f06390871f0b4e16a45924bbb8b4e16a45dd4fa58e521fac7cec38b06cd3e062348bf386d610d452fc7eb10fa20223fcc8670ff108760b387210e3a1c6c10e86e10dba16042c286170c3a188c3128a5f19ae334c62e84490bc2178c1e281dd17e600ac7bfc35d152b1f7439287238e46000a52fc2af14be2a52549c1d50315297e15781670e421c7c38e85e10bc63ce41e281c51526297c64c87b50e4a1e1c0b781970b823d52549c1671efe3dd47bd8a929eff326c7ce8a610fba21e43da4a9382ce2a4a577c5f9150d2a560b387210e3a34346878a610f6a1c943c385e31e7207146498a93847a05ca530c1671efd297e0b38f8119ad087638e871b14be087457785810dbe0b2453047918e721e42530c59314c11cc638f871d0afa20cc41c87250e621e1c4068171086608dc221864e94c3334c38f871d0ae215ac1a38343067a117466b84490b2a1634640825f19aa06bc0cd8a61152a18bc5494aef95de08742b5856314be13cc1a784bb0e421c742c586170c4a334c66b84490866201c39287dd0bc23e7e1e2835c9e8318945b5c2c90dbd2bbe38e871b0b0a1b7c1648aee96d316642cd8d1d08d233b2594cf45100d2bbe10e856b0ac6297c27984bb19a62ca466b8aef086a201c39287dd0afe3e7a577cfa519a63d0422f8fc10b3a332c66a8cd719a61c7c38e85750ae215ac22e839508920e1c5b58b690c5e2bba7e0c34f0aea15c42b1834906860cd4141859f002e03940a8839f07ee0dea7d2c57f06860cf479c825e9e8316642cd8cd908d2332a79cc7210e3a)) (q (ReplayFast.packedGroup 6 0x14344f88bb102fe02ec0298b0112de18bc3a0869d0b42006458c8aa68e83056443a87410ed203a2579cbb101762c02564c5931ed528ae38d871f0e422f4c04e898f0532128c0ac80350e3a2f5438885750ac60d24009801701d21d943b3873b0e7a1dd441487bf13e204ac8118a471456156c29a8403175128ae38d87210aea0d1c1a480a712de15c4209839716fd027601a871d0e361c845ea871f17a61c442ba8349068e28ac06480cf01a2004c4108a4708722ef405389f102aa0a3418084950a6625bc28882e31fce02748084a2b801a1c8438d8965923a002a47cc71d0e361c845ea871f17a618b43178bb1016a2c02410c71d0e361c845ea871f17a602bc83d8bb10c5a1c6c38f872117a6033c06884390d122ef432e8d1c88231c4444386f2852f21d4101c82f0ed101ee390871f0aea15c41cb807b0b8e208403ec1d720d101ee2b88575072e0a5c20887210e3e1c6c1a4834720e223e45bf8b8316da2c745ee8d170c5e2bcc05d80b5017a277c83c829916d22a0c101801912ca02a405380351fce002c03d807d14560c145644b69a0e215c42ba83970e361c7c5c18297163a345c3178af30e421c741a38343036e25c4595c5950bc52c762b8871b0aea0e5c838871f17060d1c1a18aea95f333ac1f28d028f7f0b8c09447258c5e2c7214bc71f0e3615d42b8839720ae41c45c190570b2610441a3834320be1c6c2b88575072e2db422b9057164e0f14315871113962a0c6758d0b052e0d5c3ee8725100e10c424a846914da34644ef861520e9104638f871d0e3615d42b885630886104431687bf072e2be42c9864f0c96415c52486150c3225c424789cb19d63464685838908d22dca57cc5710aea0e5c390871b19da0e245bf8af9165641a45414b2b8e421c7c0cb85a50b8e345a57cc71b11f23e1a3dfc4110c5a15d42b8834706860e5c3df88211492345c575c1b513952926390871d1027164c2f147bf8aea0d1c1a48013014e15c41cb8411093618b484784430e361c441a185dd149203440678439051a1efc0da8813015a272c6758a6d0712277a4e5c7210e36272c2d1908093971c8438d907d16fd204e1a18347036a15c42ba8397000a1c7c38e871b0c9e062468b8ced197232640cc838715051efe24d862d08861c8438f871b0e220d0c2d089cb0b7e171c4098b2b16d226ec3df8af8949315c42ba8397000a1c8438f80c51492171c5759068949315c42ba83970e3641e44b8906d20e6259400c8a8292e30d1c1a1901a90431c8438e89708823110c2088821000a29240624bdf8ab6027c269882a94931c8438e834320de2c644dd89718b1a178a490c76710e620a2410c71b0e3e26442ba857106920d1c1cb8b83104202a400d897090431c7c38d89210e870034005473f88860302208cbdf0e3e1c6c490908f0a12425c4f982e3212a18cc58180b10822002a269c73f0ebd104638f871b13e61c845e987110aea15c40648a49072e2e0c068849908222f042999011006a15d42b583df07421c7c38d80c9149242645d583bd179a03dc296812708921df426987431041426638f871b0aea15c41a48347072e02a45c1897101a2004c0368bc106c230ba84ac71f0e36425c4f982e317be1424221871d0e2215ac2b1833d066a1bcc44787410ef6049c07890950b263cec32586170c320b3c27a8b5901f62f3284bc71f0e3641ec0568b030c66425667685750ae20e5c38f871b07122e0a5efc71f0e36055c0ac89f3132241ec0568bdf0c662c0a849c3e51755424644a877ea11f4244593817f0e3615d42b8834706863db42ca858d072a423c3168d1706a616940db8a82a12305fc390871b0aea15c41a98b7f072a16347b6508f8e3e1c6c2ba857106a60e545c1486590fa2192846c2b5150d422e0b281691901421638f871b21091cbe3978002a1131c7c38d859d0d0d421e38f871b06860cd414186150b3a42162468684a0e30e4483850578ae215d41cb87210e3e1c742c785c70b7e41a42c290569e771c7c38e8f3aa10702c400550818b522a9a83fc597031141f62d28a82a0f71c7c38e80af015a193a83cc5750ae20e7c390871f0e36263c4c89073131941de38e871b0aea15c41cf801b170941d638f871d0c9a02ec32550738b4641c61c48ceaa0df1c7c2b88575072e1c6c5c18991003e2aa2836c7210e36263c553801f16fd41a61a3834303591efe31782dd04861a743df888910dd419e1ae906302e13cee30d8f3aa0bb066465b505586c62e3e79a857c8eef055c3bb4b8d8b2e09747cb4b8b8aea0d241a380a897131c7438d826d1a462d7e36f8b2d859a0872595c21906860cd42cc8cb91a3a0a0c57ac26d087123f6419857c82ff2c9c57a82370e3a1c842f381c50e3623f438f8b8d171e2e2c2ba85710ad605fc3168b8916563db42bf85810b1a117459686930b462d7c1ca8f4320d2326a596d06719292cae38e872103ae179a0bfcaf50e3a1c842f3871b11fa1c7c5c68b8b165605fc2f04af58e3a1c842f3871b11fa1c7c5c68b8f17162bd4593862f03ae2cae38e87210bce071464c8f6d0b1a345c2d185a506b2418c0b74b278e421c742c985e08cab1dd444487648b931cfc42b45c78b9215fc2e3464f8caa16043274b19868e2c3e1a181b495d71c8438f817f02ea17224e5c7210e3e1c742c7864b0b0a16fa4c4c0170015) (q (ReplayFast.packedGroup 6 0x6c4b947618e361c742ba834706921924054897320ee168402987110ebf215483046498e3a1c6c491800d0c911d7630e86de8c931924005475b9f92064a324c013093d14d62ce8534893f0a3424f864906860d1c0d6873b8b1a1d8a324c71d0e361c7c5eb80530c92169458c8aaa8c930a3438e871b068e0d0c64a81b720ba2aaa31fcc4518861a4c62445b38c4e162a29ac61f1e85127e2ba83470ac60cd420181ef0e3a1c6c5d680530bea2ba20a0c82f0ec104961028415013d016e524805b002e1c7438d85750ae2415c1cb90711709016e38e871b1246002c38e871b00b62c9c0a0810f016604920a0c05b021e1c7c38e864f164e1c6c4919083024b264c092849f12e5049682b907680b71c7438d8923001a016c00541238c2a163c064c5990b15016e59381410e361c7402a897300b627d40068035124614d4029841502b61c7438d871f17ae03245258123175a0ef45e7850501ee04943be87db106240b40688bc28247014c20a82050e3a1c6c09180f516b617d40dc8ae88a6b264c05f80c10c9218fc00c801b20ee2aac5c281df8b66162a0a0c0530e361c74593805512e61054102805b13ea003401a862b0e3e2f5c491871103be1d7407887430e7616840098141175a048c52580c9052e264a0a0c5750ac61002091c15b00da14d404f875b0ebe225442c877f0ef2050418f81228ebb1c7438d8775179e248c1a48563066a002c3ae8a4b002605423bac56b0ac613dc279861715911d760298415040a056c38e871b0aea158c28280f7024a31a43ba88890eba027c1f4806708022eb239dc0170e3a1c6c2ba8571068e0d0c0db839d155600745c247258a22412c3df4411890a037a087c72501e218ac1a6871f0e3a1c6c38885750ae20d241a3800b021e02a43b4873b073e16842088159052e2f5c82689f2852f056414c84a301d20a5c34e473b80a61c7c38d873b082226442d1898c8ed31c7c38e80b30162193a39dc0530e3e1c7438d871102b21da48268bd712e61cec5c2476980a61c7c38d871113e6277c49e873b8532168c39d90608e7b20bc3bd473b82b21c7c38e871b10a6215439d873d0ece03a42a884a317ae1da44f9441180a61c7438d8711125e25f44c98415040a1444171860b1fc610423c0c6150b150e061a685750ae20e041bd87658b360e7a3b1c7210e3e166c2e04725869a0cf419a87250ec60b3c30d87450afe3cea3b1c6170e3e1c742c9864b0c9a0d347df47458b26162a042c08513da276408089ae810b021451280f716a11c963a28725068e0cd40e181ef08da15ac2ba83df164d1d1638e871b0c2e1b7a392c5930ad6158c83284f488db0d341fb83c2889f0d3430c8f2c82ff1c7438d86e0824f3f94305409b80a61c7c38d8b590b4a29e2042c0fb01ea290a03dccb71a3209b466a405382fe014c03d809b181101ee38d8721010a27c4087891d13121c8438d871d00f62f52087c71f0e3a02dc05c864e8137026c38d87210aea0d1c1a48053015225bc0bf856b067a02144f88133123a15c404b8c45024e263c00d8b7f089e00141ef839707ee0f0c087808c889f1c6c390891d1e79049e38d8721010a27c448e812681371c6c3908575068e0d2402980a912de02144f8891d01362a9c00c898f024f02ac410800a8137014c38d8721164e05fc604871d17aa026c5bf812700f505fe38d8721010a27c438e8bd50e3e2f4c316862f15e5049e38d87210aea0d1c1a48053015225bc04289f1123a006c04b898f188a02ac7ab409b8aea15c41cf85b51ed90266445873d102a113a042c71d0e361c845ea82e30a22055c38f8bd30e2215c42b580990e76221c04d86f30c5618b45d888f9131e128c14c80e90ec61d1440b817f08ba10ac04283bd086e2ea45de852f08da0d7c03d408581361c7438d872117aa0b8c04c873b110e1444388871f17a61c9458086f30c5a2ec40ab8775024e05fc05e891d01e2002c1a48bc9078603dc5238085204505fe02985750ad60f7a04dc17f01321cec3ba871d0e361c845ea851102ae014c2ba8349068e1efc021809a851b165479c40cf84fe1a22066c1570251026638d872102ae1c7c5e987650132263c251829901d10266029871b0e4215d41a483470132026e054896e81331c6c38f872117a603345de8495104e1e0438e8bd50a22055c388809906420a3421c80cb148e14cc2ad809b02850266437871b0e420264580871f17a603345de8495123a1c4447c80b10d32197421c80cf0015033638d872101322c0443787d10e3a2f54171815700a61c7c5e987110aea0d241a380cd01a6291c21c828d06020cac47c80b501522ec44b7849b040207f434e8aa7156216844b840998f021d9438d872102ae014c38f8bd30aea0d241a38a2b131e2bac2a78495177a03340698a4708720c040a18067014a02644b74b1d81a2002a04cc71b0e421c7c5e98aeb092a2ef42a787651456263c14987d10f021c745ea82e302ae1c4406680d3148e10e4180832b0132050a575c71b0e3e1c845e982930e3a2f54317871110de1a742d0871b0e3e1c845e98347068641645754a2b8526055c25180e892cb31bc3498c748fa700340ea81868ed30b8c208450990e61d9a05dc7d30655014e38d8721001a014c4b2409da0560caa029c71b0e3e1c845e9809d131e0a64251871d17aa1c4451585110a12) (ReplayFast.packedGroup 6 0x31246178c2502ce161c38d85750ac60d1c19a81ef0806070c2e586fd055e0d8c1e18c3707ca2e8c16384cf18310d8e25d821f8d9e1cb443f413d8b0e1c7c38d813d161a2a64009821f19ea329c66585cb02ce0d8c34482610f0a051400580df01560454537c2af150d1e166658cf5211a31821b1ccf502ce172c00985870afe1c8438e845f0d0629bc0a2878506c6002a537cce719ea31842668aa6843f004c2c3871f0e36087c0a2800b15de29bc34480df04c202ac59881150ec60abc0f18b691946172c5b6c169150d2d963e68b59907a2d062e5857c966300345c54aef8b0e004c10f800b0b32258458c81450e3e1c6c6628cdd1a36059c4e58a6f0d12037c13080ab022a0abc5778f8c94df161c009800b028a15fc390871d0d061e141b1c0dd01563e9c08a421f95321664390871f0e3615ac2b1833d066a0b3c27a821f04c21a2422f8a6f166232dc6518cb518b2133415a843516962d345a888090b4617c443e87eb06c52cc635d858716220f841f283c319fa31a42668af49623059c79b4a6f88be0cf419a82cf0ac615ac27a8d1314de31e256fc28d035d29be68d8cc51632258456f81a114dd2b7e4e5816715be2a6c08184cb0d8634241f08fea95371c8438f8b75178a16a454d4adf82ce17ac2f88af502061b0a10fc33d066a0b3c0e181e30ac615ac27a821f0d762d946518b1118b1087e19e8335059e070c0f185850afe1c7c38e83470686087a54cc71f0e362cc454c8b0094af1c8438f8a56953315d42b1868315be05141fe8a989663166438f871b067a0cd416781c303c6121c344826100262d045ac8b69196e328c5988c5896d3172c5b2c16720712d6e15a8c6e96b3331463c8c1516a7059c01581950e67000c399879a9683161c3a14b31856a2cc259fc787033605ba598c71f163225845378aa50b4e16945994b1182d24232586cb0502792af60098abc961732d462c86fd08d213345dc4b058b3e161c1a3834300263e247c381ac843f331466e8167032a1e5443e87b7043e08dc3268d1f047a0a348014ac3866a0d0c1418cf519e2329c5618cca951715f4001873310751e162c383490aea0d1c009814500162a2c045413d8e3e1c6c2ba8563068e0cf419a8c4d184a30bc6148167159207bc20181c30b960abc167813d187e1e1457a845f15632ac43444af582ce2a9a3c2c587097613241e18c36892b1c8457a413d81e2070c32b8bdb0b0e1614390871f0e3610ac582868315be110461b811307ca21c44ef8533027a1e143ed881b08de1254584cbab15a217cc5d249df8e421c6c4ef8aca960b1c7c38d8b01890e1a2257acf8d162610e2564cac918992bce0f18f8c95d71c7c38d80531782168c5b94ae99622196c5cb4a539396294c2f989f58e4227d2563ccd519d6346403d8fb71a152a964e587210e3e25bc35c8a6f16a616a4598496f8e421c7c38e896e952f1c8438e818d0be62a9435b8a9a93eb2a5c5dd8b6e93971c7c38d8053139627d42d38b82958b1b3c7f0843494a71c8438f8a5294b716942d38ac694ab1c7438d8a5d14b61adc52a4a5795ca295c2d48ac495c71adc5f94adf8b0e1614275844095930cd41a18283184a31246148ac38dfa2bd255ec14501c92aee0a280130016045405580de956309845434a5395be294c2d28adc9557161411a4aa98fd625c2361c36b00061fac43e87268d7b1af4361805a954f3eac21a4a998b0e2a361a48575068e004c005808d151700340544a338e421c7c5198fc1161616945864a79904629ae40784348e73348c66e8d1304da11a439c819494d3348c7c28cdc949732dc03d8a479f1a3352519c7210e3e29a453585a314c928ae7cc8192941302c406e4a0595162a342d18a7a93eb1c7c38d89cb155127ce37e860493e302ac06e477f8e3e1c6c3bf49ed8e421c7c5688acf0b462b0a4efcb9b0be62e523bfc77f13be196c32c8aba93bf1c6c38f877f0872197457049d980260514049484990fa21224d7c343066a0a0c03d84389327168c54c499184da334a4c7cbb70d722ee24bec5870b0a25f24c6c83d0af925f611989738026051400580b7022925c622f836a92df2f4455285a916f925862ba85710739255e38e8439160e1adc584493d8d8a1afc02d492f828a0472491c92117461ae45d049218e3a1c6c59e8b410d6e2cfa48ec5f112ae01b450448f98bfa17d4029488b82ce2e9a443c71b068e0cd460c8c4d07ca133c617859d03de312437e80530bea2b8a438c7210e3628dc51985f3140921562be8f3506cd20865618b650be62d8240bca0312c1205610880a48fa314f438747bf8a86123a3bfcabd1eca2b7a1cdc429042e029a1ccc3990ade0e6a3bec41f0a2a15e23bdc71d054e190c356476785c61bc23b1c01301151d8600890208253056c021850f02511d7e0ab82df008204a2324c61906a2115c21f449f8532128c2ad892101d1016e38e871b0e3e2f5c1a48575068e1924054897302b6016c4c9829909461d84439876701d1016e2ba857100b60e7c2d0849f00261c6c38e83470692192405489730e3e2f5c49180530e22420c582800b052602cc5d9849b0c621a7443888730ebd016e24f80130e361c741a3805b0e3e2f5c49180530e420d0c5c285a30ec6264c8418b05001600440598bb30c62345c3bac1ad0b8d1d8e38e871b0aea0d1c1a486490152)))) (q (q (ReplayFast.packedGroup 6 0x15d4067806708063fac2c2871d0afe1c7c32689f5194e338c67681e707d22aca4fac5630ad613d42b8848f019e0fac5be8b0b03ce2d1a4c9c71f13ea2eec4c9497d8ac615ac7f481c3058e13d42b8848f019e1dfc0f38ca71616331241ecceb1a3631bc5398d0a8f1705a4111476d93ea2dc42d28a7c86c705cc2be904f0f0d05f60b29066819f161438e871b019e05f436f86dd05920b3410e8c25194600540b483630f7a1f3441e876d09d232b42e6857c8edb12ec3b68cb486c7328c0b482af0b0e16142bf871f0e3a088411b864d19723dd47c38c7c82fb033c2ce85870b0a15ac2b18343066a05f41418ac9002a0d8c24284410f160dec1fb8abd09ed1e2e1b7838086c7161c00a800b0ad6158c1b183f7078613d4398c1450e610d8e2c380150016166c58c859d066a0d0c1418363157a05141ba8731966202321b1c56b0ac613c42ce859b0e3e0cf419a82cf06c6348c68c8cd918ea2c7c09e82b5169a16945384363867a0cd4167856b0ac613c42ce83430506166c1b18cc51a3631e46898d0919ba132c1368a6686c7167419a83430506166c58f836300f62a5c555417d819e166c2c385750ae215ac2b1817d10161cc427b8a090f1625f46264a0982fa15ac2b180cf0e6213dc405859d0b36161c2ba8571189225f600a83f7090a0e7c1bd487f846e19323c5c5cb02fa15ac2b180cf0e6213dc40584bb0b360d1c19a86fd12fa30940f78c4302ce06fc0e181c5055e1b3c146887f183a219c0cd878b02dd25f600a897c8e630d1c19a873092fb0fdc2428380901715ac2b18347066a13d4398c2c7038625f40f7417d819e161c2c28f2d019e167457e859b0e3e1c6c0be8feb06de0fdc6268c43189230fc60c86fd099a014c5e685a316f505f6067859d15fa166c2c385850e3e0d1c1a1833d066a202c6268cc51a36348c63c8d131a12005458c81670b9a132c0058aab152e299c57d8225038205f4801819b153a1cc45044afb8b0a15fc38f871d0c9a347c3498afb1f5e2f2a405c0cf0b3a2bf458f880b197a31d468381670066172c2bf87210e3a3e4257ec347066a2a861638887838624bc0f7480b8dfa033c2cd8b1f110e2c644058aab1a15221e38d85750ac6100461b88871745202e37e85cb0b36161c38d80151632002c5558aa1196e202c57e8225038205f40cc8c9495fb1c6c48b805b0b0a15fc38f871d0c9a2bf47d78d1690171bf42e58585046a10e4157880b15892c7e582906b18d92c1626684c918d1299e390871f16422c7c2d28a6695571c7c38d8053179a16945504a978e421c7c32f865b176a2f1454e83710b4e2dda504c6931a3d255e4ab893d06c5202e38f871b0dfa19745e643638e3a10e44ab86b9164504f6390871d00a62f1c35c8b4a819f161c2c2857f0e3e1c7438d80cf0dbe1b7415782c9059a12ec10e8c25194605a409e859912c20d8c2748cb50026002c3b68221046e193465c8f75002231f23b6c5850afe1c7c38e87bb1046203c21984430c96112465c4363994e15fc390871d0aea158c1fe8cad07ca3e9c504413d8e36161438e86df05920b3410e8c59194e1b7425d82af0ae2158c1a18335050632f42cf813d09d2123c65a8469086a202c433801301ca1db45b4813517de00ac085413d994e161c2ba856307fa32b42e683e500660eec3fd884f0ede042c09a8a8c819f04f41b18b05019e0b1c13f8aaa948b2dfc3f640cf827a0d8c0678b05090e2912504d071170927be4e585f313de2a6a41bc9cb152e28ca067cb050b3215fc390871d019e33d46538ceb0b96059c2be85e3051a20cc0e28c8510f22cfa067c5630ad613d458285990e3e1c6c58c8b93198a31e441b845f019d20de0b385991a3625842c38585172a1a0c1188013001620dc6848feb07820f84361802b182a016450481be972b272c38f871b0d1227d413085f30be22e2a5c9c59912c2161c58c857f0e421c74522845f0d062aac009800b1f4e2e4a504c5870026002c7f5808914112e4e2c381bf17263fac1e0805907c21c7c5ca8b9714aa296c52b4b95996e31bc5ca8c04972f272c51985f3152e2a6c65a84cd18b12e560b3802b0d852e4e1a485750ac60d1c1fe808f009e02a2522c71f0e36033a4f7c7210e3a17cc35b896f148a27bc07b8c6e97173f2c7934b858e421c6c4104b498e3a1c6c5cc8b9b0d6e2e4a5a3cf511e4d263e38e871b131e24f45a486b7168d2dfe433884a96171c6c5854aa78e421c6c6838d0f07ca13245534b7d8ac615ac27a85850afe1c7c38e8d231a2611a45b98feb07c20dac3f5887d101210c4221864b0892347a5b9cb73208634225baccbd1a0e303468781670b9e13240168f6096e7348c6898c791a12132c7c04b6f9e521f7a5b4c58700160d1c1a1800f035a3e2241bd043106d2d166378d0315df173c0198a99899e0eea41bc0330d850d8e09e85750ac60d1c19a8c4d184a30bc1b1859903de100c62181c3058e306457784bb15320abc2e585991886059c390871f0e361a24130857d106a20dc43e88670fd61e5443f819503261b3c47c85f306ce2c362d48ba495df161c390871b078630dc1f284cf154f3cbc5664a9988be070c15785cb02ce1c8438f84bb0afa20d441b887d10ce1fac3ca887f06d60da436788f90be22b942d48190931f1c7438d898f16890d8e09e836318991cb605a80e086c7) (ReplayFast.packedGroup 6 0x6fc1b883810b36167465e8d1903ce295c1b78b2107d2341c1df8a590d8e408c48e805287030dc406780670aea158c3168381197a16642018a5b164232da1c0c62d06e2070c3ba80cf00ce161c390871f0e3a1c6c2ba8563206e0e04824840314b2282456a8b2115a62b3c58085990b8e33c46918d07070617ac35b80311f9d2c060678a090eea40dc38f871b0b3e33ac68d8d030bd61adc01883bb0fee21f43f5879506d63dbc566c45f04c21a221c0c775206e033c0b383710e421c7c1c085990b8e33c4691838307d6172c42a462d86e2033c2ba857116d632f42cc839d16190e061c0827f0b3d0e063ba871f0e362c042cf437186e218b45b2865706860cd41418775090a005c0e180cf00ce0d241639023159a0e025b2c775090a1dfa566c7750b0e16141ba8377167610f2316c3710cae033c033871b0aea158c1a183350c5a100c52d8ad515721bf414189f5198918b61b8865703861dd406780670b0e15d42b18343066a18b4141904908062ae45048a5989d60f0a316c775206e033c1b881c300ce161c2c2857f0e421c7c38e85750ad6158c1638b690b8e100c31682250c9a296427b8acd077d2ba6069843701852b362b890268c5b158c2ba80cf00ce100c3ba90370b0e16142bf871f0e3a1c6c3bf8ab914120fac1e18cf5086e1bf4325805b15ce2b6c3168cec95732ae41b9c71f0e362b5432d8ad086e3070c06787210e3e0dc42cd85c707060dcc5b58ca714b6328c1b381690fd621f43fb8835145e0b345a08cc4945f033c2c2871d0e360cf419a82cf18b21b745b2802f097632b42e683ba90e3196458a437386e2166c2b18575019e019c20181c30e360d241a389f5058e408c5b58a5b198a21c437e806b014e25b21b8c6570386033c033834906860cd45b48b7105062dac65b88f9159a2a3c51782cd06e60dc481180e4959b0dbc5748acc96e32da432b80cf13ea2dac65b8cc5151e1bf41b789ca96d7079c0674b698cae167a5b2c7750b0a1c7438d8b4989d21b7259fc36b0cca1fbc434c84f10d105ce0b281729103213c4404b3b801602cc06f4b2d8cbe28ca590c7210e3e293c56885a5159d2c5e38f871b15aa1964568480b8e3e1c6c65b8cbd198a1bf4029c05315ce169452e47758eea0d1c2cd8343036a1dd458b83731642202c22f8380951f1c7c38d88f903ce32dc65e8cc50dfa014c5d585a5151d2c8e65b8cbd196a32b466284c90dfa2aaa590c0cf00ce1dd419a834703de06fc2cd858706860dbc1bb8b17035e05dc0054b17819e019c3ba8335068e07bc405845f0b3a166c1a18ae902ce079c52b8d190efe0984141819513ea1e745b28d1a95d30d0c19a8cb7197a272c32f86fd14663314570cfe905052b76277821c90171dd41a3859b068606d457483e1019e019c3ba8335068e07bc0e182af0b3a166c2c38add06e223e41f48a571a0632dc68583c302ce12ec4058cd500f63e52405c9f510152b7657480cf00ce0cd41a381ef0e421c6c47c8add0be22b82574c775068e166c1a18adf019e019c3ba8335068e07bc0e1859d0b361c6c56689df06e228bc65b8d1903ce2b5437e8b2d1a3528be5c287210e3e28bc4e54acd819e019c19a834703de16742cd871b06860dbc1ba876d196e34640f3877f15c20a0c37e89f51a3528be5028acd13d9259e517806b12cd2b8e5748b9a928f01bc03a894694cf158c2b584f50ae2123c390871b03c6277c4be8b1f1e5d291e1308f8c8eeb1c6c38f8a6715c6117c3448261019e019c19a834703de070c15787750b32258458c8b1714ae291c65b4b1794ce166458c8961162e033a571c0cf00ce0cd41a381ef03861dd42c2871d0e362b8c36e82cd097641246538cb514b62fca571c0cf00ce0cd41a38a6703de158c2ba84030b321c7438d896116322c8452b8ceb1a36342c1f58ad515c62b4a52bc71f14ad2c860678599162f079c586c067066a0d1c0f785630aea100c390871f196e296c5c289cb140a2b362f98b0c940b1c8438f8a0494cf033c0338335068e07bc2b1857508061dd41a182830ae2123c38f871d0e3615ac0e182af14ce2b0c585899312fa0fac0b381e70efe2b545688ad319b2343c35b8acd1f6a2c5c2784a67819e019c19a834703de070c3ba82cd14ce412452d4b0b80ce0cd41a381ef0ac615d42018571091e2b0c1f589de960b196c691497d99ea25f46914993932632f257ecb8919b92bee0ee81c0953b33ac68c84691a15299e3ba85850e3a1c6c36e82cd097641246538a671979296e1f58ca694b3158c2ba80cf00ce100c2c3871d0e360f0c5048ad515a62b3455986b71a3d1dd60678067066a0d1c3ba81ef0ac615d420185990ad627d40e182c709ea3fac5048b1914b2158c2b584f50e421c7c5678ad1159a293c58f85a51a3529662b1856b09ea15d403384030e421c6c0f38ca7196a33141f58b051e5d295e52b8a5b14b2168c52647758eea33c406780670aea15ac2b18347066a27d4691840303de070c16384f51fd62a9a54bc2c7046929f638e871b0ad6158c5cd8b9916921ae427a82c71675264e653846919691db638f89930ed9299e7c08cb48eeb0a343ba4a0987d20fac67149f58b0a1c7438d8b6a8eeb0d1c0678067066a07bc3ba497d88d2344a3bac7210e3e0d1c1a181c31fd20b1c4be8261044a167c4fa83830ee927d62b1856b09ea)) (q (ReplayFast.packedGroup 6 0x1d662ba856307fa169c81b805306a2162c3138ac30c32059c2e587591a32341c1f2857d1f4a20d23acc33506860a0c38f871b0dfa26bc21c826d19ae333c34990928b6716cc824821d066a0d0c14185a706a2014c390871f0b1618640e181e30eb2242c2e58cdd1a46347c1368693087217ac592490b8342222a479c21d15860cd41a182830aea158c1fe88f31a1233746918d1b1a3e410c136869306e62cfa479c56b043a158c27b9049066a0d0c14181670d76255c03d857d106a21f43ca88f303c63f1a479d049038516ce2d3835100a616ca2d3c5750ae2169c1ca890b11e624642b88575072a242c24a81c292330cd41a182830ae2158c247834713bd23ce10e88f292170d3c2b58563068e0cd406784f1154223ce2b58563069e13c438d88f319e233d437e8b1f123123ce2b58563069e13c42ba83fd0ae2123c5b98b1f11e624041b0890a8b4f15c42b1848f068e0d0c19a8a530b4e0a0c39c89df03851ce619a8343050615c42b1848f02ce15ac19e821d09ea2b0c0e181e30eb2070448e8cdd16e631e46918a6912fa1ce41e0826d01f6403c4e3491d8ac615ac10e84f5066a0d0c14187210e3e1aec4c78957123a31d46878cd9056a13345a68b4b0b4a222a2d3c0530b161c7c38d856b0ac6033c30d8aa709ea169c52d4aa794a615c42b1848f068e0cd4533c1c3157607ba2d3ca5303820cd41a38a53019e070c0f781e30ac615ac27a8571091e299c1e183e1010e02242d3897d1fa62e2a2d3ca53019e070c19a834703de158c2b584f514ce0f0c044808707c2078c2b8848f0d76263c54e896101ca2c64130888b154a169c5a34a678ac615ac27a8571091e2dcc58f898f027a2a7458c81dd155617c437e8b7494a715c42b1848f068e0d0c19a8a530506412424a89df957a07ba24ad049059a15c42b1848f15860cd41a18283055e059c24a89df1fd612ec5638a6707d62af45644a6793be0d0c1a389d91592079c0da8b2093bf0cd41a182830ae2158c2478575157a409224ac5710ac6123c561833506860a0c2ba83fd13be3374691826d0929277e2b5856309e20cd41a18283154e1bf43bf843911f224744ef4a5380a6162c38f871b0ad6158c06782c70c3613d45298a5b99e233ac67a8c6119ce33b437e8693099a2f32529c7210e3a178c2b1856b019e0b1c27a80530b1608ac0dc8a5310fa1fac52d83c307c20d9c1b58b1907062a744be8b9714ad296e2b1856b09ea15c4247857507fa2dcc553877f11f2299a529c563019e15c424788351632296c68d897d12c2294a52dc16716811dd60b48774946f014c3604a0b8c3e0b1c505468d950e15f413088350d1a21f45544a35858e28be3108a0b84fe08d24fac34706860cf419a82af037208847ba82371f2e400a4c8c26108be1a324b6c71f0e361fac3ca836b159a3c9a4b5ccbd02d2329c38e871b0ae2158c2478cb513260dac3f5887d0f6e202421a8431097625ac11082af127a1b84662496b88861c7c38e82370c9e32e43498633177d259e38e871b059a2b74370491d88d22642438c2af1f291e7602986c1194632d462c8cb70e3e15d42b8856b0ac60cf419a82cf198a13d415a84cd027a2d342d18395165d1dd611e816c8eb3346c4388cd48e23208c3ac46c78372179a0bdc347068605ec0d743718c420a5e13f868682ef0dc44e540cf8e3a1c6c7a04053819e0d0c02983470b362b7a067c2970eea033c03385870aea158c1a38335080607bc0e181771412296c52c904882ef033c0338335068e07bc0e181bf0ac615d420180530eea161c2c2834313ea1b1c52c82cd0f3a1c44089844101ae05da3cec599019e019c19a834703de0a5c02981970e3a1c6c66c8967197a341c691816915aa2b4c0c885cb00621adc3ce83bb0f9a1ffa388c0cf066a0a5c1a185990506019c1a381ef0e421c7c38d83490aea2ae4053896d12d6196c58946c7866a0a5c1a189f50b320a0c0678067068e07bc0e185630aea100c8248ca7197a28bc1b98f4a852f014c1a38343052e166c0da42978ac615d4067806708060cd41a381ef0b0e0d240df81c3058e408c388829714120efc36380cf00ce0cd41a381ef0e421c6c505806d123a2562505c7210e36247450542978e22033c0338335068e07bc2b185750806014c0cb87210e362b5456788db052e27d42cc8cbd0bd62e9a4fac347161e014a14bc71113ea033c0338335068e07bc32b82970b42167a388c8f9019e0d1c02983430e22259c2cc81b492cf079c65e47118692033c0338335068e07bc0e182c7204606fc4fa85630aea100c3ba85870e3e1c6c2b5833d156613dc1df86c7201e1c44112896b12da1964574896692db28dc035896c92d728d4035896a9567033c0338335068e07bc0df877500a6161c2c2834308821c4406d8177801605dc0d64711819e019c19a834703de06fc0298585068626ec11843738e3e1c6c1b98f6308710dce32c865f16290a5e2b18575019e019c201871f15a21c4455c8373162e2afc565822501a62acc14b8986957f1c7438d8ad515a62afc58b86b9198a2e2c67a4a4b8e3e1c745c086b716ed281622f80e480a7033c0338347066a07bc029487196b6292a332c871171518b6349866487031c8450283810b5216945b043818e421c7c5d285a716c50dc6596876c80a71dd406780670b0e1c8438f871b0692) (q (ReplayFast.packedGroup 6 0x70a14bc97d16162b220c0c21d16e5036e0bd85a70b06059c1a38343067a0cd40678d231a362c641c0845f12c2272c1c583690fd61fc443e8823106a1e6c14b8a330eb63c9c06d819b03c6002c8018181037d0a5e0b3865b052e15f21c0c17b019e348c58c8d1b02ce25843b689cb0cbe196414b857d0e5220d214bc7210e3e0d1c1a1833d066a17ac551828d0336400a0bdc5a70b02059c029871f0e3605ec2d985cb0d0e1a14130845f052e332c3608ce706c315f441d8a87104624f453542978e3e169c2c080530e361a340bdc5a70b02014c38f871b02f61a1c342826108be059c1b0419582ce06520bdc29702f6070c0f185cb1216346437e89ae82f70a5c0bd9049092a13ac3ba41958fd61e541b588f903290d862e5836107020daa1b0c5cb02ce2e3a14bc71f0b4e1604029871b052e169c0b38361055e1af482381c30afa09840f188351e523c9a1b0c6c70eea12ec0b383611a32087e2e586fd043d0d860b3836108be172c3c3c57d106a21f43f58fa286c3169c58c86c70b061604390843d12c2272c3b6878706c217c40d08a808f0f110c1c3878592b60d9a3bac17b0b4e160c2c08feb078210fc22083e1078a110c22f836b0fd221e43ee835c8d8f169c2c185710ac60d1c19a848f0d8e0b1c53346c78ac605ec35985a70b0615ac27a8feb07820f841e286c70eb30e1c7ce855506b11b1e41e8d1882f71acc2d3858102ce014c38f871b0ad6158c2e5817b19c616cc343868504c2117c36386c1199613c46738785099221c444346c78e3e169c2c080530e3605ec346c2970b6733ac2ba8571068e0d0c67883498dfa0a340d78395139505ee2d3805302f616cc36089210b021c7c38d80530d0a1a1c36080d901b615ac2b186b309e2117c13085cb0aea0ff42c1816706920d1c1579049022e002c3468a0913e2023402680a88d1b014c2c0871f0e3624722d9c5a70b021c7c38d8053052e05ea1c0c8f9207105ee2d3817b0702164c479438182ce172c0bd857d106a21f43f5833506860a0c2ba856307fa1acc1a3838106d60d9c22f837307062af468c81ef1592079c4f643818aea158c1fe8a0915f22b2448581e313b105ee2d385830b020d1c19a8381046605ec2d981c312e607ba2d9c5750ac60ff4359856b09ee16cc57c89610eb11256824891909290e062ba856307fa1acc2d385830b0215ac16384f70d1a11044b0845f07022be41f28d070dfa2c644e543818b02059c1b587eb0fe221f441187f70f362d141c0819702f6064c35dc26104611a362b586b30ac613dc58f868d15f20f9468386fd16322aaa346c5710ac6123c2ba83fd0d661c7438d8a7d17462e8454e86b5131d169e029856b0ac6169c4ab86c10d1a0d3c2c5861d0d76346c36383c309ea26442d3805312ae1a341a7858b0c3a1aec68d86c719ea15d42b88347066a07bc62681e707d60e744f646c780a6162c30e8cf50c2a347c66e85750ac60d1c1a1833d066a0f8420186c70382070c0e281e312da21f43c4828d0eea400a363c0130c3a337430a8d1f02ce41240a2800b1662022c0f189f51f1e25b235dc5a700a61a341a7858b0c2a255c36081670d7633ac6738ced0b9615f441d88331072208c43c884f101e1e1c3dc86c7078612ec7cd46c7999615d42b1840300261b1c0e081c5051a32143bac19b0ee91b1e6658167055e3dd47c38c848d77169c029868d069e162c30e86c10ad6158c1a383350d8e070c0f786bb078613d44c8c14515191aee0e181e302ce0f844b6887d106a15f4390871d1f421aea363c5a700a61a341a789570d82059c38f871b055e41242e586c7078612ec0898a8d13be0fac61f8c29150e264457a49df82ce1c7c38d857d106a21f43f5896d06d6079c22f89de8d8f169c029895720921a341a7858b069e1c8438e85750ac6100c009814500161cc40558b31022e022c1de86c68e63037433d80de8d1b1cc42d3868d19ea294e10e89c7859a1d72346c7310aea158c1fe85a700a61b042b5868d0eba344c2788d090b9a221c68d8c790996410c4c74887868e0cd4443498f8e421c7c38d8ba3173e2e742d285f311151d7638e871b0eb91a3639885a700a6255c0b3871f0e360abc82482cd1a12337482185cd0d191cc63988ce30b4e014c3608ce7099233ac2b585630d6613c42ba83fd068e0d0c4c785b3027a17c414681af1555263e39889570ac61acc2ba83fd0e421c7419e8335059e271c504898f185d271e4e38cea93e330dc61f8c2909923e52398c9570b4e014c3608731124315ac2b186b309e215d41fe85b314120f946678c37125e15ac2b186b309e21c6c58f8c69027a0ad42f88b508b67248449e85b28e63158c02986b30aea0ff438f871b067a0cd415782cf13e2282447c83e5199e30dc7c6801304c21a1c398901693e31acc19e8335059e0abc2e581670e3e1c6c2be883510fa1fac4b6836b03c6079c22f89d913bf2ac461449c78aea158c1fe8571068e0d0c14681af073a0e024c7cfa713b1255e2d3837180a61c7c38d837092470d442c5491d8d0a117c5884759939617c455245b38e3a1c6c49145a78b4e16cc1a880530aea158c1a183350b16189c141875914b213ac2018013028a002c4f881168eb30cd41a185a700a60d442c586270506186481b871f0aea158c1fe87591a1233746918d1b1a3e410c13686931629) (ReplayFast.packedGroup 6 0xe4c53e4aa78e5629ac3fc885c954b1b8c36f83170fa12a8e15086ac9543188c21e4a9da0c605ba546c1e31e4d2a2622f8368950f06840c9445588aa10fa42ec38310b929f626c84e30af129d67bc89f294df188c14b40a181420172536c2590ca129ae54a835894d308dc7914a679e9e0eda52dcfd506d1294e35685c6946f185c2c7858a912b132c44a4a099e8e0d624fac41d07f927ce0cc816e93e32e3c137484b909605ca137c3e506d5099e13782670f3927b611e817293bf170c2df82ab137712a435649af897610d24c9c23d1e4526460cc888a931f1a4c31c485990b215f24bec36912e7297c218496d8f763c8a4b5c1450ec5096e12d818a92cf1b442c5496190561ed2024c0970091255e11b8220924308dc328491d87120da242ec85d06f924660d2816e91e7132c1be837f07c2117c44ac3bb1fe62102444cfb10f1d221e2188f931e451bde30b86f70dc521f604b872b0ea2012243cc23d10e73c8c438cf7b02e5219e224843090bf04ac032485d87c20eda42ccfb10861215e1a68988909f0f841dd484b846e08ca420c4cb086920fe1f3836a907b199c21a86fb09761b921b1c16506c520ee0298744893f056424f472582ae1c923bbc2db0eed20e638a8a6c906b059c7dc482f82ae4132411c1571fcd1d9e38a87668fb71c7c81747cd8e3e401a34ec7170d391a6e38b869a8e031c4c38046998e2e1a62376c7150dd905be0b2816e82e305940b8416d82ca05b204fc15b013d182e38c860a81d3056407446ef8e2a1bba379c7150de51bae38a86ea8de31c5437847ab8fb61eaa3c1c82f0f05000e3e680028f7b1f343de47738f9a1dca3a6c7cd0e991dc641187708ea7208c3a9474b90461d2a401c85910051ec642c87b08f4f21643d3481990e620623e3c8730f8d207e444881e9003222440047cb91121f2a40ec895103920ce427885e8edf213c3b7475190ce1d42418c87d10811d2643e8748905721e442e482990f220fa2bec83b0af9156e418855a904f20ac2ad48259052156a3ebc8270ab51f56412855a86571f5c19547378faa0caa001c73700051c9e3938002827f055409f481582d23dd2110c1690441064e0b38192831f059c0c7419182ce06420a1c15502851f4638d87d0901f058c40a412582b60492406c71920c11ff600b90348fe3014c84247eb895a409a3eec2a313751f6620f901e8f9f003c7ed47b985463ff23d6c8f914e902a60b180a88147058c05140a782c6029a052c163014904ce0af8132877f0d3c1df46138e42184a21ec351087910ee1a8843a86ff0d341bf437b869a0dea1bec34d06f910fe1a8843e87830d3c1e046b18e3e1ac2387c71b0e1d1abe38f86ae8d5b1c7c35646ab8e3e1aaa0a8c15d02a11c3638d870c8e171c6c38547098e361c22383c71b0e0d1be638e86f88737058c1cd479f90e61e7a3cec32b0ab640543ec47958f9e0caa3bac32b0fb61f623b6c14501191d7600a90288eb7059c7ad434988d20d2239cc57d1e56212a398c3511ff51ca63118ffa8d8f172c4f946c18c4e3fea35ec45f15791a3644a87ac8ccb0d9c32dcf330f1117e60b3875a8b4f10542ad882b10b2215c83043c3869e0f0c0bbc1770385036e06d80530e421c7c2d385b38b1a16fa2d3c5750ae20e5a220c2af032b07140e040db81b60654653422389760eea0cac223146e06521b8c2c70385088e0ca80db00a61c7c38e871b06e2088c30e875d0dba1a1c34282af0976098422f8ca3196a0d860b48f94869313245f942238ac615d41118403032a0dc406d8347066a33146518cb503de30942e583eb03860abc1a4845f17e612ec2648feb19590d260b4871f0e362ac2111c223069e06541b880db0f3a33146518cb50b9605140b4801300160d2422f83610e6202ac2be8117107612ec53c436182d2014c38f871b0d0e09841b0434982d21c7c38d86891576098453742238ad6158c278857507fa036c390871f196e331465a8cad09920f945ce8b9f0b4a2c6454441958e3a1c6c1118349032a188c5a44195832a036c662437387d63e021a4c223069e11041e184bb0ae2158c247834901b632dc6518993196a0dcc0b48435101a213c41c89610afa17dc575444187c20dce1a480db196e25ac6514349832a036c0678cc48447065406d8222852f0d4422042238aea158c1fe871d0e3615c41a18335197a32b466285cd07ca033c1418ca302d2088c24786230dba12ec276857d18b220ec0198f5e84470dcc38f871b15c5065606d85750ae20d1c1a18cb7069232f20c0c6cf1fe21ff20bdcf490775016602c800a82f30d3c2c54177858e13d206dc71d0e36169c2c0817b01b62d7c67a40db81b6014c0b385a702f6294c38f85810e361a1c130868508be065443e87b7101220d436085810e3e1c6c029868508be1a1c130858304fe33746898223086a15f415784bb0b9a34241e085dd0381036e0bd85a70b02059c1a1833501b60a0c0c090371a462bf421c829702ee117c0ca887d106a15f42fb85f9171505de0bd85a7206e346c2c18581068e0d0c22084eb12c241240bb81c102f206ba14bc4390e421c7c2ba856307fa342458990430cc906060c08297092b259c10e429781b615c42b1848f066a0d0c141817b0b4e160c14b8abd092a1ce20c0c5710ac6123c19a834301b60a0c0bd818112322af414b8381859a))))) (q (q (q (ReplayFast.packedGroup 6 0x6e42c086de82ef016c390871d0e361b740bf85811f4d01ee22f886680b7087402d80db069a014c38f871b0ad6158c146858b038606fc41d858d055e17741e084bb00f6326464a877f193614d484486851926098422f8361035e05dc640477f8976070c157871f0e361a4c0d78c9f0dfa247c10f41af892a31f203dc21d01b60d3402d80530b1606fc2ee83c109760efc1fb81c3055e163441d828d0e3e1c6c1a1833502ca01ec62281af0d0a34743bf821f15c2347a4b2c8810d9d1dfe3bf81e7197106be68b83f7188a0d1c1a1836d035e32e40f38a568c7f079c0c8407b82ca0d1c06d821d069a016c029858b037e17741df83f7078207142c6883b051a0d0c03d853509d606dc5a3816f1ea61e3c31f8965146700bc39a407b81b60d3402d80530b1606fc0e2858d107615c42b5845d168e05bc03d8449146501ee1a3828d068606b406d821d069a016c029858b037e17741df83f700f62942519c78d1ece1e440b28a3316b2344a519c1c3055e3fa44e5c81519a523e6224842e91e7112443cc39106b520de3f287ad87220d6210ec21d0c5f07740df421d949e23e414680db069a016c029858b0b1a0d1c1a181af0b261c8438e85750ad6158c1ef85e7038a20dc20088790f5a23cc31781e7043a313461b8c1917ca13dc26783cb170d18be6568c7d19721734317836291e70e041b887f1151e2b2241bc83700a6005482c837e906f005447c8347068606bc38e871b0aea15ac2b190590152022c56b848d01b2121455b84f3168e1b747a98629164623cc41b89cb160a28ca56bc015068e15d4054814501152ad622e80c291e7014c6818c0518de342c01688f2949f036c1a6805b00a6162c2c9858d051a15d41a38a4f002a06fc0e281dd156a0f845ad4ab5868e0d0c0d78ad71a0632dc55a8c0495af014c38f871b14ae2c841c1836d0d0a2adc56b8d07195a3414349819b1ea52b5e0b28ad715b3173447e4ad79ef23d140b7835903360f2c5f74ab7868e0d0c19e8335191a31f45f58ab58b9a059c01683cb14cd293e2ba85630802293a54dd05106b5293e1a38343035e15d42b8839f14ae340c65b8c43192a06641f48a4e952316542c5404d822a01340454a5582d215f24f7cabf0b5921e657287210e3e1c6c5844769899210d2374c6e90f3919ee4348f7c8c5317342e58d088787059c798407d998a348c1368cdc80b7036c00b805a80f715d42b883470686075c0d6873b073e01ec65b81e7188501ee390871f139617cc5d78a910b522d9a02dc28d00fa016c3b4807b01b61c7c38d83c320d21cec33d8b6500a618a4405d0590db712141bf467b8386187424a86db197a32dc7f5877f06da295a1e1c05b06860cd41e1861d05050f0e13087690b021c7439085e10bc6016c03d81c5078a036c02983c320520dfc1fb838310f227bc7b7879b0fca0d62024c02900910f0e33d84850c5101f61e187210e3a160403e85e2878723e402d876900f61c8438e85810bc6036c39d83c30c46187440584950ad615c422e871f196e32f465c8cb5184a1a4c22483f71721202e2b5857108ba1c7c1a1833d03ce075c6518c7d196e32f465c8cb504be08f4349844915ed0f0e06d873b00b6160438e87210bc21da41ec807b0bc607141e283c3051a202c1de83f721161c7c38d8a5504c21a241b68a9b03ce2fbc43ec02910f92a6e6268c25106e310a52ac9ef03ce21e66148c1d10f231124f7cca318fa21e465c480b80a615d42b8839f06f90f0e06d8629051a0d3438f871b06860cf419a825f03860b3c52c83f71592079c6518c7d196e331465e8cb9047a1a4c37e8b0280b7160438e87210bc21da41ec807b0bc6036c2ba85710ad60cf431086250c4e0f0c1de83f703ae070c1b8822b045204cc834873b00b60e7c19a856302a2202c0f38cb713de3312405cc4d172e310a02dc56b0ae2117406d871f0e3a1cec405805b14aa29742248ad715b218bc55a4a5d9a1e1bf46894a559a3e3d5452a405b8e36016c55b8a5d15b618cc7aa43c38ed2189c2b186250ad60f0a3b4c5810e3a1c847b985e080f71c8438e85810bc617842ba856b1ee2160438e87210bc20f6406d828d002e036c087861b0c2e070c30a834d00161da403d896f8aea15c41a38343210e06b439d839f14662da203dc335067a0b3c06d85750ae20d1c1a18261035a1cec06e839f00f605140898a57159217cc0f3896f15361adc6624b699a361bf468c45eb8bd615f25b2c48d0d112d8e3c48b619e52064a5afc8310b592d6e054808e95cf1d343f94ae591f21c8438f871b15ca17c45734b5187b20efa5a4c3590aaa0d9a5a3c199034a32da5a2c1a51a2d2d0615086ae85d30ba40994b3f8a2613da598c31902a12cb631184ed087d2c961c185c2963f00440c34b198126023458bc20b01512c561f283b6962723ac80e4b11888612ec21f4b0f84da064a586c45f1617110c21e4b0189da29ba57ec35100152be6176820706952bd65fe8bfb06952bae6368c6b06952ba634985ac95c7112431d4adf84da3c8a534c193032e29a256ec8690f3129a6534818895ab0374255848e95a709840c94ad188d20da2567c41b06f92b361298230959712ec2194ac788be10c2561c431157f0e0c22f837e95770a0c06e4ab98b360df2559c0151b8d2aa624287fd06fe10645544ab18fca0d72554c37f14de) (ReplayFast.packedGroup 6 0x26260088188927b1f941ad491f891a0a0a47ccb4f01ea27aa41dc00d00c11fc63aa80788eff3de40b84739899610ca390c03307751c7e39c86c68e3b0e0c1ad467b88920d6a02dc67b00b51c6e7be86b59ece3c8a330c00d0b062622314ca9d06b516ce0f181be8aeb003409580c68ad7059c7cc8f6e8ac70b1c08e45358dfa2b121a3c4eb07810a3635b8a2481b7115c21e409b8cb2415203ec6230b15016e37e866080a7026c03e8053051a0e44681405380b6036c48f80530722026a0bbc19b0321014e06d805307c20d341468cb702ee059c1a38a67005a1d0c602405381360e0c02d8053123e0df2146c09b0706014c390871f0b65026e03e87210e3a15d42b5809b0b1a178c7b885e08137026c1468c95068e0d647a2817702ca23f21a3c07d1a061c8438e83c50796179c0ee8c0482ef01f42e68d02819f3ea4219409b80fa014c390871f0e3a1c6c2ba856b0b42033c06d828d0a6a0d1c0bb856315f618a41ef85e10b021a1422f8f21013634246898c1508920f2c1ac8b29086118a62b18afb00fa033c1a38177051a15d42b583df0b422c9c68f8f210135158e06780db00b61c8438e81b90bc616043f8434781b614d42b5856309e2271c279434387c22e2a0bfcfb30441033e0bf877f019d0cf67e88190843b3f34423417f843a348c0bf8d1f0d2601f4314828d193e059454288310b5a066c662417f80fa15d42b5859314923dc47b640cf843a033c689817f127a347a0bfc21d019e348c3498d1306a223e42d0807d00b6036c82c817f001a1ad20bfc71f0aea15ac60a83df16b9033e2d0871f068e0d0c19e817f1a1e20ec6868693051a033c649825f19a608f40db81a514c520ee02d871d0e36185c524880b83721b7a0bfc8f900a61c7438d83510c4624f454886dd097613b441d880b193231c40b2803302fe0f144f6480b8e361c7431186dd09da24f41a886930e361c7436e84bb00a62a44390871f06860cf40bf80cf078a422c12f8a4b18a2317411e83591606202c57f4a4ba11600cc4f6c5cd1eb1272e3f3896f8f7a205241dc8f90b9a20ea49ec59320c923e603e821d1a12341c029877f19fa0d443118a91191a162c2c98d0511f21f941ac83c502fd241e1308237046123e6349884511eb06942d6477f885601f42ba856b0ac605fc0bb83df09e604f61668afa813704f404d421da0b6087235ac91f0015026e04d893d155504f6390871f0e3a04f449e86b716aa2d5c2d28a76827b1c7409e86b50b4a2a7c35c8a708d6b1c7c38e8bcb0d722d3210ec77f00fa016c390871f0e3a1c6c47c8d070d2623d45c08b830d721ad4599857d03721f9410e85e691f3173c3bf862b0d6601f402d87210e3e1c7438d856b0ac60d0c19e828d10761a4c47a8b81170615f435c8a4b0fca2ccc27b81b9058e179c12f83c515e218cc1aa483b851a1c8438e8c9b02ca15f43f28359078a0f2c2f381dd18191dfe2d0807d0efe34142e7883b02ca263447e87911e8a1c8438e8359078a2d142f381c502dd1dfe06d834d0b261acc03e805b00a61c7438d856b0ac629242c581b90c3213c447c893d0efd23e638e871b165e2dec35c8b7890770a3464c477f966e1adc59a457182ca2a6a24acf4506b501f603e80da866b25cc1b541af935e3faa03ec05b123e01f402981af0b2a15c419a837d20520efc7f5838308be0f142ee84bb06b207043f387e30fca0abc3de8fa911f2324c0b2857d0efe033c4e5433580b60d1c19a849490171f942f5477f8b96344a2b8c1af0b1a016c48f85708e77121414b457180a6202a0d7c28d0ad615c403e862b035e1174390871d0bc607142f083c500b6247c1a780530b161dfc39d835906ba0e0c224837d1a260ef40bb473b907601f438e87210bc20f142f181c5035e15ac2b8862b08ba0d3c029858b0efe1f9c3f187911f5205cc0b7823d032e1cec4b780cf19a61124483496f9232346a483cacb02ed20ee03e871d0e4217841e285e3038a06bc2b585710c5611741a78053067a0d1c2c5877f00b6247c1a183351926400c224817706ba0ef43f190291f522b1a3bfc71b0d66172c3bf86211076324c64d84490dfa0d74483905090771c7c38e871b02ca15f447e87e51ef20d740b984490c6218cc52e8bd68eff422c2be88fd0fca3de41ae8449192627b466941af8e421c742f181c50bc20f1403e805b123e0d3c029828d0b16188c313908b090a0dfc1c181af0b96414a0d7cc9f19ba08f41ac906302e5043e1fb8b5080fb01f4087805b035e036c1468c9902ca172c48f83e103c6014c7988b7f0d8e34743bf8383091a0dfa3bfc07d021e0a3464c85cb02ca23f47bc857d0fca1c8438e821d0bce17840e2858d168a05ba21ccfd506cd06be02d81af123e036a0d7c07d021e172c02983bf078a036c1be8383051a32640b29052821f036c41d871d0e42164c2f083d90efe185430c86b300b6247c087896f035e1bf421c496f8aea15ac2b183471fd613d40a280a90119247e1a38335002a07ba21cc77f0c2a186c66c81690e3a1c842c985e1078a29240e284389077016c1a3833501b612561fb81ee887321f462441af8dfa303203ec1af069e12543bf861b0c2a0d0c19a80db051a0a0c03e896f08711dfe2c9834f00a6162a24ac617107506be0d78d1e843b0f141ac41af892a32e20bfc05b0e421c7438d85e70bc2)) (q (ReplayFast.packedGroup 6 0x57c42a8071055e0452038c62115ea1874000866900d2312c5fb82610f163d9c2e58f7c80d3058c0ae807100e601a44a24bf78c3a05740b08c4b01c2117c5f985fb0bfa2b12334c62115ea05740b086691f1a09840704af597e200a461346698b02166422f8669086a20247998f2906d206441c181970b8921560b1815d187d00f60b1815d188a30fc5fb8c4518b230341a0833b068a0ccc00083e1007a2bd45fa84e91822172c1c48854807b2fdc1de802b17ee311462c85730aee0e5c619803c988b2fdc622802b00523132622cc0d17ee2f8c0178c4498bb187c7fd403d82c6057c01e895f006e276a62cc16302ba314600a83f70119313661d84eb182d30366068bf698933f440b74c4586820cec1a2833315ea13ac5f34c33985213ac1c48ce498530e2462f4bf79852058c0ae815f188a30cc014802f17ee31943e78c89022a2d941578ccd001a058c0af816100ba07144388237017d21c64388220988b30a4018802d17c62d5e0b1815f16ad310e006805e987f004c0464c3782c620ea617c389031d30a60b1815d002602342b2857707fa30a40198c2f082215942b68c6b027a13c2617c02d06820cec1a2833308222bd2614ccf9082305740b08410984b1a7c3264c1d8c3e162a60cc15f02c63f720c7c00d031d142607485090175305618f832117dd30360b183d9107530260e2817297fb186c1184bef8caa03320c7c0050682058c0ae833b068a0ccc0b08bed126e00445f58199129627e45f78bfd031e301613080dc97fb057c0b0879b0f261f947bc835b02e2110c5fdc23701852fbe002816302ba078c035808b17c524de1a08345002206b201ec16302be00ec01e893697cb0f642f386d707812f161c8869306b62f142d64a93801e2a4a5eec2510ec1096e0e9825a9493144c29c8a4897b7133421a46c387ce1b0a5ebc3eb1f392c562e68b148b0f0824106858697ab0d341a7841b07f92f4e1e383c910492f4614e820903692f3e14c869881b3189c06c8235061e05442408bce81b3189c18a80d902a22f3e29f8296979b13342194bcb869e1d0a5e4c4ad094a0dfa23cc68f0d0e11e43584bc78aba15a42004b2988622ca41ad4bc58fca21125d0c3f7077d2b3e5d08acf0c252f0e103834a978314ec2014bbf8256045246dc39f06fd230e18e854b02a1228622180c4913f1074054489d913e231c461889c913f236c44f80751141236e03588c311b52ef609980c28fa707543e94ba78a2e17825cbc59920011e062cb87808fa706fc0e08aa90fa5246e1c38358922b11245ad49038d721b1448a48df92362e5c46f85fd12052e5e2f985f111b52e4e5c981d7172e2e4c5aa8595174e2eb458f4bbb8a7a1b643854bb986360c440e1491b920a246c2fa88e2976f2414467806d11512ed6189900497670c6c5c744a7877e3fac1be90290a72129a5d8c29d03092ea61e58358973b075c2ca85e89663151459848c380de01b446147d3801e07543e98b9d1752062a5d7c4c908652eae00281c1037e061c0c58ba505ca2eaa5d4c2e517512eb60e081bf17570c345d4c20906952e9e5c98011174b062c1518186973b075400787d30546062a5cbcb9303a62e745cb825a9747025c0124ba1884a184a5cfc01103052e762ca8b92973712340714b9983a607025cbc01117252e562a3870c972705940b481671cb92e461c48358971f151c3874b898a76150414b4b87870e0d6a44ac46911292e162748a6e85cf070c17381be9707076c0e0412d857a04b408a40a58c5e02923bec6fd0ccd129e253877c97030fa41dd4b7d9fe610d25bdc6190e8919ae1508b410d6219ac3a24b7983b60afe15f81c096ef0034032483b83ba20ea5bac29d16d52dc65b881c296e707640e04b71837e2dae10782e706952da614e834a96cf07340df4b6582ba057c163811496af00347ee4b5596aa075c5ab4b5d8022057c0b08ff696b72d1c1ae4b59859213d25abc16502ce31ea5aac16502ce2d5463d4ac98b3a2b225aac16902ce00442ca818b04a232825a2c00d00b92cde5a28c2700522cda5a3cb2908652d160b1815d0ec632840dc81e302ba057c5a38bf100562d125a3c1c503aa29d463f4b45822a316a53ac199032229d43c94b3783ba2fc259ac15f02c20302599c62708792c9e2f185e505de148437c4b23883608343094b21870e16ac1b38b099faa2112582c57f0bd2178c581c4210c252bfe2528af98a8215e257bc62504652a662e78a9895e318941184ae58152082c0df4ae185422a8c358866b0cea3fea56dc4a90d5d26de243861f08791f3615587cc92a31e8c0e54047936e010c0238950936f26dc02289368b6b085c054421d834216b410e819283bf16d40ef4ad7801a02fa564c017091a40a232ac65501d12ade25b86b08b0f161c2c185c0955713a41e04aa9837e0c340e04a9f8a2a146c21f406580ca017c10880a680a7014c57c4a9d80a62aa253ec05314f91df6029877c8af3014c2bc434b80a60d2a547c613041a29e60e881be94ef117c53c4a63878a29761f083be94af0abc0e14a5183ce3e3247cc8f91481275e07b89d6949f00a439a4889911210ca525c35b13ff418c0b849fd832e06224f6c9ed06b927864f08a2d01ea2ce24cbc99713fe03ec4fe4a49886e13ca515c3ab1515289616681c093db059482849eb82ce28aa4e3c1a10321) (q (ReplayFast.packedGroup 6 0x2d3c00c801b0c7a29c4597862b02ea1ee437c81b70c4a077a31ecaad15da058c4ae8161131623bc5aa8341068a006400d8a71165e1cd40ba878f036e05b40ef863d192d049e1028415024d1bb62b283330e191bae20780430fae20041e7466d807a1bb4636862b02ba057c0b088b30cda02144f2815d02be2674184852d02c624d44bc85730682275c35b85030dd6221444688930b921c0432b86af0b4220344e985b9169b00644d846ed98da18ac01e85730682058c0ae815f02c203ec0808931115e25d433680850d8a14ac17e8a3d135a0b5c3768885111a224c2e487010cae1abc2d0880d135216e4583c019132928f60b0815f13c9279e0ae815f13ce03d451e4963807a15cc1a086af1306058c2dc85b7160e006400f8962960f05740af89b301ea27ea385c70b0ae60d04357816312ba05844c58a118b720064538470b8aee0d1434f86128cdb1594199870b0cda31d24c8c03d13222d3247cc03d02ba057c47c49e99f06064a0dec1d70379271607a89c2932305740af89e892cf00f40ae815f160e284407b89c4807b05740af8119007a2bec5f345d98bb2259a370c6e30dc218745c7403d932200f40e083c10bbe327c370403d82ba057c08c8c65079605740af811918ca00b45aa85cd14ce058c0ae83e1007926460e181e3132132f61f08f60807b0fa41f28c17007a317a4c8c15d02be04640e081d7189e315463b85cb132132e630f8483052d32de1ec83c096fb186c12a82328b7f163c34f85be9487163c34f85c08d7f2df41dc428d851a1afc35c8a42851b0a3450e4cb58aca15dc1fe848319f11426102850882770814251829905c632d409d85088407080c0744cb58a22105424f4cad82ba28740af8309060202146518b06994f15cc0ae8295052227ec50786470f99326e2b9834102ba225c44887010cae1ab4315864119352a8e2b283330cde1c3a37fc15d02be03d4651808502c6252420a82d50ae6054c3bd8aa315322904370862b1a421bbc44786ff1059328e2b283330ce21c3a64fc5650666209638788250e19326e3778a4093cb190c32080c2904b187437148198c8e2792237c825103211ba51fc16302ba25041028a1e93ab05740af8a2101ee27524ebc15d02be275a4bcc15d02be05844bc80f7130127a64f480f5147d2a6607a85111481260e0ae815f02c2260c07a897a944705740af86c50d7223e235bc15d02be1adc4ebc9d7144506062e68033056a133c54c86fd0301326663d87f306cd32565e485788def145437b4c938572070246dcc7911b5323628c8132990b124c297855a99030a9c32386b098ff08440544c7d805e000a63dc167000531e61bf8419205131d630a874498e31874372495b92b60d92637c3c1082e3faa636c6170dea1b8a634c8310f11106e20d861298c30fa47b04b69858e0044128822d046616041b881c10312081c18981d316d1311616381c0931f11244c74a59869e2962621c1ed03d60d2a61bc233053608d23b2c55f0ac240a43b2837a986705cc220822098170abc0e04b758b2a2eaa57fc30b03162dd483f4a5f882e188c54f862314de2bfc21f495986b20e941b3407388a611dc21d403d802a023201bc0370ada159401e842b09e613c40af815d059a045201bc03d02c605740af8161097600dc1de80731866110c6218a5f0052256461b8be316ca309c05f8237022a0abc0bf40cf819e1fba4acc037097600f40af8163077a310c0028c3712b1297e22183e114be05740b0845f08d20384605826104fe2fb45f88433101220447948af58f7a2fda4acc15d02be05845f18b65022a2bd41578958986730cc61bc073006e0f8401e815d02c212ec6228005186d30ce01b83bd02c6057c6218c32989b05740b0800501bd297e1b58a5f085d31161a78f3c986f26fc5f94c33806e01cc1f0803d097605740b08c3304c2038422f8bf298672f8c0af815d022a0abc5b28af502c200047ca845f01be304600280c0981b078c363407380e600dc1de8ba1186e2f8c5b2891e80e700dc1de8c37194a00dc0b1815d02be01cc5fa802b18be2d946638115055e1d8c0ae816103c6021c6028f8c923f0d040ae833302c2005c06e891f01bd2f8e5f18029005e2f9a5f1cbe30056305a01bc855006d2b162e5888a806f00dc5628c4100522d446004bf79e4e1e2c59bc1e314ad2b161df83c5007a05740af816109762d4459b8029005e2f9c5b28af507222b141ac4b37877e0f145f1802b182e2d9457a87ad02ba057c0b08ac58fce1f8c3de8fa90866110c0618115046e0abc11040718aee15cc01a839f0722063a01bc07116a200da4dfc45f01bd01a606e80e1002e123a01bc16302ba30fc0348037005200bc6058be716ca2fc40ae815f022a0abc7c28bec92b3037406f826108be0d8229ac5cb0a6900de034856506662f8c623802b182e13bc3858c4b006e20d61a2833303dd00de0b1815f0dfa26fc01b895880d300f425d81e300d22f8c623802b182e13bc0e181bf16ca312c1578b37106a172c37e8ac508be11a48198c2a906b166c610883500e501c61a781230b323fec25d803d0c4215b42b2842b0c3a13d4038842b0ae615b40b1815f08ba0cec1a081610f9e19a612f80c280e32b24038407397ea00a4615407182c605740388bf5005230fc615407182c605740388bed005230fc610407182ba) (ReplayFast.packedGroup 6 0x26f403388348177057c02189d102c225ec0b1893b003226cc05d82d305a226e43ee89c2817705840af804312f603340b1893b003226cc00d89dd0252264414c871713a200f40ae89a716aa03f439a82fb117a0d040a98345065602ec3c1901302ea0a2c36881df03690a2e0af804313a205744d382fb007a021429b814282eb05840af804312f626cc4ee812913220a64251884502ba00f45aa833b0ada1be431586ed0d3a021409dc5eb0b5504a60b0815f0ae627943e640cd82be010c4e8803d02ba269c07e88f9019a14340b0815f12f6058c49d812196aa006c53540cd91f204843598565066605740af803d11f2010c06689d08243057c02189d105ae1c54090815d134e0bec0b0897b007a15cc1a081530de22214447889111261dd41458299052227244c889c31946021429b8701105a195c24e88190d5904860af804313a205744d382fb02c225ec0b1893b007a054c1a285590aa6103c20a840913c2279c4f185d70ba623e44da81210de222443ba8295053226cc4c885b90835048601e856502ba057c19986b3019b1ae43868084808700f406680f502ba058c4a489830252010c09082b302762a6447c8767003628a444685c905f2281c17b8a13003227ec5e885a10b7620344f3413b807a03344c180f50252010c090815d02be0bf404282f9140e0bdc509816312920b5409d89e702ea265c2ed815d11961594199828d8e1a1c3c33f900082eb105402081cb0f46214c30580190b422f444fd413b82ba232c2b28577068a0ccc2e886130e1a2e5c387404382c6057401e80cd01ea25240af87190e2a279c52085d30baa28b4031804317b104a60b1815d007a033407a89490aca057c19981fd040a265c4f385d5104a058c0ae803d019a03d44a4820513ce057c0fe89970bae28b42ea8a9911f20b541468767111e1cf4094412182ba00f406680f505aa260c0a9815f067615b4090854f0aa2125c24e84a3094228ec51c899114522a8c65380850eea326c3598a230c821be2090c15d007a033407a898302be048414582990522284c4c88a0f1946021409d88f91532288c3b3888f110a224c0ba8531147619dc4b186ff13cd05d60b1815d007a033407a894902a620b420a870113ce195c4b1413b8ae60cec2b6877b0c8631c437c412182c6057401e80cd01ea252416a89830ae6054c0af85770e6e4074401801b145204ec09081750f3a2a6428789e10ba6279c1cf85a1024d05d601e80cd01ea05740ba8a28836f16ec30941758a9a019c0ae803d019a03d44658163129215940af857706660fb4518840108060e841b6836f147614c4042870d0e1e187437185d9145a010c1e7412182a6033416a901d02761dd4448873709a6058c0ae803d01ea25242b2815f0666048404f854d0082010c4cb89e10bbe23e437886b30e1a0a3209dc16302ba00f406680f512920b540af840f082a27844f385d7132e01044a840cd807a058c0ae815302be15dc1a28161143a262c4ae8175019a0b6c0db89910e2e128c09d8c6d0dda02141848509064e2d2a090c7370f3a134c090809e827705844c581b71322128c38b82db02ea058c4ae815d143a23bc01e815302be0cec2b68329169604ec2848b4f06120c1418086f9010a2b044b386d10032006c5388b2f03be2f42194c15d143a23bc01e856502be15dc1a2833306520c2404286130e1a1c3c2abc5990a2318747fd432982c2262c0db899109460b6c066817502c625740a98577068a0c9e19385a10c250c9e38b88390d3a2d3c43b85d50eea07f455641b785b603340ba816312ba05844c5803d0ae60d040a98cad064e2f8435885a1024e06dc5a54327807a32b416d80cd02ea058c4ae8161131605740a9815f18da1bb404287130e162d2c10285090eea154424e889116861bcc3208b4e85b703340ba816312ba05844c5815d143a00f40a9815f06520a2c14c829112ce26445768ca3010a14dc16d86430c8e23e45a18511093a1bcc392888f0082010c4168aad13c210542eb8b4a85b705844c5829913220a2c4b388ef0ae62b82066c161131623bc2b9862b019a0a2c14c896715c22642066c16312ba033455681fd02ea05844c5803d02a60b6c2ab855109461d7c4c8873d195a0caa16dc33b0ada18ac16d8b4f0df2058c4ae8161131623bc2b9857700362cbc193850b16860064538839f08ba188c0ef432782c625740b0898b019a2ab432a875e85b7058c4ae80cd155a01040fe81611316144416d899109460a6460a882285b718ac0b1895d019a2ab40fe82db169605844c58573068206de50886b0819b18ac0ba816312ba05844c585730682033447c8511036e0c9c100820514e22d2c3ed85d713222ce4251804317dd06de06688f90a22058c4ae815d143a15942bb82db1696175c59c840f008618f42698803013e0f3c033806d036d18f60b1895d019a23e416d8b4b0bae2ce40ba877902510b6e288871502ea058c4ae81611316057450e803d0ae60d040a9815f027610544c886b1195a1684406885b0b921dd400c828b14e2259c3e68ca3165e02142508537104d03360ba816312ba17542ef8b4b1672010c28782db0ef2033216dc16312ba10542b2857709a6200c09283cf00ce0fa40dbc3a108022cf20bac03d02ba2874079816312ba05844c588ef06820cec2b6834505be0b6c1718aad15da)))) (q (q (ReplayFast.packedGroup 6 0x3f628b86f8819b0bac36a86f881771b6429e870c8137159419985990e1d021614c869a808716647fd403d8aca05740af8333007a0334042882502ba057c01e80cd010a010c04d810101f603f405d8527134a03fc45786ed0da2162c2ed81c081ff1594199867d0e1d03f635986ec817705740af803d019a021405d8043013603ec0b0810112ea128c0b189310e2e15940a9833301fe0c7c17b899b024203f44d686f1111e20b420489a30dc21c3207ec0bb0e2e00f4021809b01f604040ae816102be25d425180ff063e033404282f71336048407e87ab0646058c49888af0aca0ccc09389a10252265c2ed828c825301140e541278bbe0702090c15d02be22bc2818501135a26842b283330e1a1c3c33f85d881ff05740af803d019a021405d8043013603ec0b0810112ea0a642518163126222bc38b85730aca054c2bb833301fe04844cb82d301fa140c28089ad1342174c4d481270b42168c4cf870d0e1e17642ce839481fb22440ae815302be156c37880fd135904860af816302ba24c40a981210ab6103c20a89a10bae26a2090c15d02be04a207fc0bb007a010c04d80fb02ba05840af810112ea0a640b189310e2e054c090899701fe04a62818501135a177c4d040ff807a057c0ae8043013604040a980bb0e2e03ec0b1893102c225d414c8121132e128c1a0834501fe26b407e88270b9217544d482050b4e05d43ce85a1132a0b4480d899882430b4c0fe877481ff02ec01e8043013603ec0ae816102be04044ba82990946058c498871702a60b5c3788775111e08140fe882d1352265c20785d71341033605d803d0086026c07d815d02c2057c08089750532128c0b189310e2e054c362852b05fa03344d6850305ae1bc44478891105a1dd4207841503fa26844d485d7132d033604d82fd008614ac36280bb007a03ec0ae816102be04044ba829902c624c438b857302a615dc06685011342174c2ef89a9132e081416981270eea16842d18897133e1c042f88659072a268c1b689a4819b00f4021809b01f6040407e82fd0a561b1405d815d02c2057c4ba84a302061c5c5aa8153019a267c3ea8893103a1c0432b8659134a03fc21584d10b9a2a2a07fc15d02be2d542b98565091e0db44d185f7151503f60af816302ba24c420784151342174c4d440cd8136010c01e80fb02ba05840af810112ea058c00d89308137010c01e816302ba25e407e80f71282006c021815d02be00f4066859318da03f407b88c50dda021429581631282141431580bb12f2128c38b8b5502a6285407f840f0dd620b426784cb07460ea443a8d1114322f3c30c809b0b160dbc67940ff808600f407e80f916aa29aa07ec03d008625e45aa816302ba057c49a899d01fe006c07e850114d503f6021803d02ba057c4ce8b5502c624d44bc80ff0e6a006c00c80cd18da1bb404283090a5a18ac05d829909461c5c0a980fd024221d443b882d0eea103c20a89cf13a6175c2e989b48243211414c84a316aa04ec34e40fd82be058c49a803d008625e400d89cd003226c410289d30b7603f2066c043007a033407b80ff12f204a4280815f02c6048449a412982c6057c021803d019a03dc49a812913a614b405d897909461c5c0a980190b4e26c42d080fc8253057c021803d019a03dc4bc81291362058c0af89350ae615dc00d89cd0b760e7a094c03d008603dc0af8163126a00644bc40cd807a010c4bc816302ba2504066812882eb169440640cd82ba23140b18941007a057c2bb8345019a28fc0fe89970bae285c207820102ea184a066c04302ba057c4ce850502c6250405d803d12f20a64251871702a60334042852b003628540db81df0402103c20a8409142e287c50c85d70ba62c8c4cb89d714020b7c37883071625080601e804302ba057c042852b133a141405d89790e2e127a0efc33b0ada1acc37c86b6836f05740b1894102a616842dd81b6819b010c0ae815f133a14144628163128202ec01e897909461c5c0a980cd01fa16840ba81b78b4e287a0bac565066616c438785110e1903f61a08345036903360ae88c5007a010c2b28333098e131429485271432286c387870d196a19e433e80cd0dc502ee021803d0ae6058c0ae8161017603dc07d8941130228840ba80fd0f9a006c50a40fd82ea010c01e80bb01ee057407d8a210aee0d1407e8a3f0b72184a07ec62b017600f402180fb01ee05745108a3d13ae0b8c28286f3111a1724442889302be31b437680850d6e14ac0ba8163128215cc1a081b706421c0432b86af0b4216e407e860b143d06de31580bb007a010c07d80f702ba288451e89d705c61414379889102be31b437680850e2605d40a98775036e0c0c4b341b782ba23140b0898102c625042b98341003628542de86af0cea19aa0bac043007a02ec07b815d01f605844c08163128204a600c89f681fb10542098a1f0b6e285205dc043007a02ec07e897902c6057c5a6893481fb010c01e816302ba057c0b0810112622c1c4ba40bb807a010c05d85730cda1f3407e816302be25e449a801b139903f6021803d02c605740af8161020224c44ba801b133d02ee0ae815f13aa04044d54043808602ec01e815f13a2058c49d820513ce057c0b1893b040226cc0b0897b0aee0d1400d81b713b903362ec83c08177057c021815d134e058c49d80bb00d6) (ReplayFast.packedGroup 6 0x1d2c3c74195855e06540b9439b877e14ec27a40cf85360b9412f40638aea033c2ac85a50886018c0ee8afb0c5e2aa415f82c904be0cfc0f740638b0210f421f853903ba2bec17280fd00c613dc08882c704be003415280c080c72a7c28c85e70736018a2d2c581088610f422f82370b4a16f46e1858d1bc6066c0b8873d0f1116f62c08443087a117c21f84e90b4a059411b858d16a20f842de836b0fd23ccc7bc8a8502e2066c2e58dfc8b7b2d441f0858d02ca37241c383651e661bfc54245a59b5e36cc0b3858d1b721bcc3c345598aea08dc2ac8db31b8616346f1819b0722292a2acc575046e1c94320858d0b7a140c0b28dc90ab20e1c57d835b055e0b243f3896f1b8111fe124834a819f15d411b80cf0cc211fc0b2858d0b4a0f845a885bd0892371c6fa8deb03360e1c0b887890f1e3de479987e512b223f22dec5bd1b95169633284491b8e16946fa46659b9637e42d2c19b070e19940b843939e4621cc3db81c51e522a340df40cf8aea08dc2c680cf072636cc6e18de11bbe378c0b2819b02fa05c43c78f791f6223f41d484328727033c2c68237072616946e3854f1be916962c682370a0605946e585590a9b077457d8a25055e0b242d24393872636ba067c58d046e32dc25d80cf0a9a371c6fa854f1bc1153611b854d1b86378c0cd888902e115361c487cc819f32dc25d8db71b66033c2a648359f2610c2417c31300a520961c48a4a90471fcc3f38958903b1fcc1b44131801a04c40ec805c88ff37942248de087af0c2c1a543d387a60f5a239c3f508fe1d92080c5810afe11ca07dc81d0202266407d8a0e820304044e2481d93822bb407b8a0c90331b5c40c447388e62f2421e481985d61be2406c1a51789201e7f58c6f15f120063f3835a8fb705840af80be814f082c05346b582e21ad43c641e183c2073c1a547cd968e0d6a3bcc2af15f516a67bc8f45105605c41ad85a90c71134626884328ecf258431d465582e6110440a45b189a20d722bac5b10caa15d2385c20b03dd19b62c086ec8cab110c32a40d181a21a722bac75f088619840b2866d1bde17342ba8dab0d6f00cc545466d82ca110c2248deb0b9a26342ba8da71bd6059437546619b7611246db45b982ca26343c886608b6316e43af86410b6217342e58def1be6163457d867d0d6e0abc4e58dd28b631d7c320866d02ca26347e685b10ab7156c31745b18ebe190433681650afa1f942c686b7131a1e444f683c513e61bac2d846b790f237b2330c19913e616cc44546419b5e36d40b385cd0afa1f942c688791b7116e638581670ebe1d9c2dc8deb0b9a15f43f2858d06b60e446fa45b98cc21de40b3898d0f2216342dc86b71bc603fc0cd8dd102e208f46f245b98b1a19042dc477b88d221623bcc5cd1bbe16342dc47678b060e4c3688db28727059c6da85cd0afa3f541f283670b1a0e1c6dc437f802e0e4c23d837e8ebf1c942c68b5107de32dc1ec8afb03ba18bc5478aa903de179c5f2833901f91cf63178f290ab51c961ec8b51196e14ec201841d10751bce2e586f31b7d1c2e6d7870b0cd91c6e34886388cdb37142e681650b1a19b46e4470b9b8e1bfc26947018a26146c1e046ff8b96373c379cafb03ba18bc1628be5041a07ba376c48508791bae01980028da3005c3a146b79b86379435b8de68d8b08f456f46c388ee114c21e46b783322f142c68de28b7b16f46f7469d801a031232ac581087a160c00686548cff11dc21e45bd8b1a16f46fc41af86d60f840d745b99bda16fc2dc41df870e077a33ec2c9040915561ad855506d119e60cc89f3032216ce0e285b289a705942694675890a2c2a336c57d0cd71f9443c46598fd220a40d085ac8cab2c74062464789d22aac52f8fea8c87144c2bc464182ca27b45158fac8c7b201c7a288788c173de43da88148bd7302c79243ab875610ca2edc2c70465176624685d3802e0dfa2e8c4830879172616686e48b7b066c1c385bd0b7f078c31745bd911606443cd8fd50fca25622ddc1710c6216b22d8c5b11b5116e61c381770b6f2dbc1ad45b5888626da2d8c1c505b514a611e85288b4f31ec4c645a59b8a37046cf823d099605fa2d1c3a9075a127a2adc1e302ed15666e28dcf1b92173c2a9c3871535154626485cf1f59153e0cd8387149515362c68b511b720f847ce452d9f9a2db4295cb371e4d14a60b981c50382143e157840e8a1b0984345450988be0984348868a8a0b2aa416745038712066452542bf83b20afa1b0c2b5099a0d821ebc3d70af113ee27a803c89f320445e644d39f5a27b4268c4bb078a0f02250c2c915f5127e81f8432892f1734630447982d21c6a02dc5cb00b510560b490408827167423c441180621b0a207c1651eed0136002804c87db166c54e41b78b2a06da094c1fd02510e8e2038c8486df05a463e432b80662252194c59715fd0c9e0b2873485c70b8c392432398fe2b92190c715105d02162518084863f16642df42fd8b32290a0d9c627052d06c60d9833f03610bee0eb8b7485b7003442f40bb862202ea16bc4af19010b5600b84108567151c5ea4295855a2ada148c4290b690a361888bba8517189c11a42058c4e08ca100c44903bf2b442348972836f075c0c28175837e2f44118415387d6079c5c5413b8572310a093c507079d048627d855d09f103fe310827f0461)) (q (ReplayFast.packedGroup 6 0x2f4612e907e930711244c14bcf83ae266a5ddc59d1d352ece1c481990bf105ee018817a87db005c1f64adb8b262b6a511c58114452e3e1d08a0096eb0d3c8004a9b869e3fd2171c71505c528a62c78a288bb3163c54d425b8022096a03ec35100f90dfe2cd837e848b16742ec419f869e3d5a0cec19f033a09125b1c11d063207ba5a7c59d18e92d3607388a096970d3c0054b47869a3d5a5a1c6f50db92cf65438b6f10f12ce62c98ffe966f0e440d28ba2965f066c4f249c5801e271258ec1c5055e06ea589ca6306b12c1e2c8858a911311244444aff869a3fea284c449047a18e421885091e45143622f850c89a320443f384d090e73c8c43987bb038a2be63f28f9f0bd12bd62c6834f172d2bce0eb81c10bca178c1ea80cc95db0d34091475d87ee1d72572c0150e85265e00a8996945318546124a15942a28a2570c6f50bd12b767ea888c95b71bd40ee85e894533ccc79483671452064256cc44912f9040e081843492c711a413689630ebd2b2e2be83ab15152b0e2e68e7a9583397c65287d31ab517de2fb8666956f0e0c34885c4939708dc10d89ca906b11a441a8a60955b1c4c38a86ca955717346f94aa3870e2a7e49e8874953b11a429a4a2394462bec65b85170199288e0ee8a229537185434f864a93833d9c440822113821b3254cc6210b3205e22d9cfcd0b650d261f28348952b172c75e4a8d8b9639e2538c5cb1d6117262e4838094bf1bd42f04a5d8b963a3a521c6fd0d9129060e28a2c947f059c0b28e02947b076c15e81c094770f142f44a3989961c82518cadd0ef9150e2a18706945b06fc0f58b04945707144cdc99b038128a60cb8b2494470f642f44a2183ba2bec65b83d90dae17a250fcafb0c5e0abc0f18f84943b166c78a452b8a56298250dc31d0e1d2866224823d0dfe265250bc1dd07b217924ebc5cb13ad285630386028e671ccc7b749c98dea27246364a138dea194a435c4c90efa21ac21a4a118daa17a2507c1d7171927de2be8fb11082132c01989f6941b00cc0178dea940f00bc69a4a018b9a172c72349fd87de0fd426f857890ef08dc43b8650931711244c549fb9fae11c24fbc45f197a40a24f8c4491f5913ee199856d06760b3c27d44df87aa137c1e044978062125a4f3c4cb1d8d27965b1816e813b027434c49e38cc23fa449ac1c503c624d22d9c19b0b6527862a1870c907f0f846064685907e1a124eec447088a1e72490c6911241275e7be89d590d21df24e9c031005a34a24e8c6150d3e19424e7c1d51719273634f86848a5b059c29649cb93fa064a4e4c6dd06221c3a4e2c7d303aa16f24e1c6530c960a9c56d489182ce22424e0c6e7046e194a4d6c165033626b24dec5810afe1234345466982c215b419d815f068215cc22e8668933318bc4cc8afa87b70e4453543d387b60f4a4dcc5931b1d26d62c98eca936717344c649b18b2616346fc49af8b26163478349ad8e6618fa4d5c3fb07e615e242ec7e51eba21741ac43ab8fca3ec41d5835c9353059454549a789de0f024d2c5931d8517265d984ef0b911c7e2e5871e9113260c44449a3805634ba4d0c79b0325267e0b381651cbd26763f28888933706fc4ccc2af15e521ae7d8886a932f0fdc62c84a6932b20443f3898a93231f947d8898b95860d6a477c02f11dd260e3f28fb109a313441ae483f8d160c5c5ca417b87ce05ec41f49819006209a1d7c3af086925ee2ca85930b1a3a6242cc44910b1259e4b385910b2e3c4a4bcc5930b1a3b3a4bac5930b1a3c724b9c58d1c8125c62c685931e251ce6224873892df1ffc58a49679d16163c74449639f9a2bd24b0c02f1a7d25762c9858d1b2525261f08970928316342c98e50927700a46ce4935833631240bb49318056000a47cc79b0f762fda477c1691efe000c1e2881115960f02465c58d1ac11d56015873480ef1d5403b48c589d23faa296c52d1319222611e8888872708f41c948b389de3faa457d0511235225e0cc889596c605c2449c389169122460178a8a911b0f1452e836691131e3c3dd8c32910b0e1c3f987e706ce298c48d48778d2216b243ac19b0f1e1e6c2d9c16f0b6605da42dc3c5135e0f02429c23702e11d7e3f98811035d1bfe3c887bd186519d673981a11cb916ee0d285ba8cdb0e241b346618592070224fc4cb0066127a320ca9510f116c63f285b08b533fac1df84bb078a2d6a2bac78f181115360e781c087bb110c52543d387ba15e2038c53b167d018e03185810a9a19d42ba80630a9a01c411b86410b5205942c68199149605c443a8f7915b101c62c683d916a20f4c1f7815f188201c403245a982ca163411b8c211b9637241e985a91b8a1ed447e85cf1b9e2bec15782c9044237021e9cb51196e135c33683f508a60f4a2a6c5750b1a08dc3af854d0cc21bfc0b2885b033605c47bc88fd0b9a214a2a6c5750ebe163411b86410a9a05942c682370332292c0be81710f1e3de47d888fd10ea0ea41c8858d086637d243ac3911bd915360b28dcb1b8e37146e485a911fa173c2a68dce8c831d7c320485f8b9a15f242dcdf5089237e21e9c3d30af20fbc1df48539bde11246f548398b020b0411a831303851f3615c82ed03811cf67f583bf0a72145427a46ff9b9611246e346f3854e1ac2332c5cd13e1171e1c881a5149516f60af816300b9169630385c68ab3) (q (ReplayFast.packedGroup 6 0x9fc344868f04aa1664358416982ca059c1f5806d1cbe22a4564808281ab233c46385f11199028e0df8055052100d60e1803501aa05940b381a70d6636bc5c9816903de0c4c18d82350c42020c57d8d470146025c454416982d2070a0d3c1c301aa05940b38b9316aa39ac8048af706260a6c0acc0530cc103565c980d5045a0c4c0e081cd037903561288b92806b070c01a80d5027f2e4c5aa813f1886004c092413f8f9a2e4a092c275054a037206ac1eb03da2e4c5aa822d04662bdc80c8125038206f413a80831886233c47882f1022a0564460408382ca059c09f4035838600640d3808901062e4c5aa81f91886051429f80d504ea0a94145803520121cf407141f981122e4c29f81450f9a03561028af701aa07d627a8515077d07a613a8249045906f65c98b5517320d2c12382750459069e0e1831903de05a610381c081ab081457b8120806b0a2c11a86250241006601a80191132004c7c3404583722e7a01acb93006a09fc5c9804505920b040b2816701aa39a2022c035172605940b3804506260c5c13e80ad02d101165c981a70466011401a8b550536014c0e0404582ca059c01a8b931fd2035413f8e68806b2e4c0de8fe9006a05940b380450c42070c73482c101a901165c9804504610726313823081ab195c0b381651cd61c2406a41bd808a00d400c8b9303da08c40d3c16502ce2e4c3108625024a05a67348e6b01ab1bf448b404581aa011400c8b9316aa1f34621415981ea28fa0a1c2c10385011601a8019008a0a8c5c98b5503860b045b8404591ce237417f8067172605940b4816711a607d414481e90f5e1e7c3e381a704e609245c982550cae16840b281670d56399c3498910806b2e4c12888e70032019c5c98b55048206ec160803502b222ac0a187af008a237462181b905520be2022cb5502ce07a402281f10695050e47381bb006a1f1c0e488e7037605a447282870f822e4c160824116aa05941a581cd0285056647381bb006a2e4c16088e5050e090400c806716aa059c0ac81bd18860d2c46e81f1039a07a446c82f90d1a0b6410a87950e32243a0dec8e7037600d447282870032019c0b28169037a1f243e287b12016011446e81b90287050c46c4045867e059c0f481f503f207dc469890f114a06ac2148612806b2e4c16482c106060c0448b88c90a961c3200ccb93008a0b7c00c824d048100660228b9304a20b7c0dd803516aa2e4c160834b008a00640dc82470b2a3e5a17cc1850b0208c216fc03500320c4c5aa8b93008a0a14147c27506950a1615c8b9884830ae411641bb845a2e4a0a1c2d90481049631086250e1103561248b92808b011400c803503dd029613a8b92808b00645c9816502ce0cb4160831906260c6c4768563119228fc48b80f5117640240dd89031cd5006646e801903f207dc48780a51149006646e80d5006a2e4c5aa8167008a229409288c900d607a43d787c702860ae4160834b0392239c14e829f11a6006445541c9850a06f60b4816704e106ee2928afb0265050e46e8045114a0494464806b02ca059c0de8dae824b237402288a50386035401a8b9316aa05a40b382c705720b041a58151050a09d42a488e711fe09c403787c90f6207a206acb93060e0be4182891711da232416388c2814b00d40524045806a02b402288dc815b3fa45c94045808a029448740458be617d448b88ff17722e5201ac035114a085c48780ad11ba0cc45c985f30bea245c47f8fe9172900d605688dd067207c45c9816701aa234c107821511b206ec4878143119201ac18281e90f66050409280350082011445d88fb0a4604ca06ac0ad11ba07c45c9816502ce07246d781cd11b206ec0a188c9184603520e4c0ad11ba2e4c03588c906e2050a06ac0d500320b7c4554143815a237419888c302a2245c2a485fd11fd03560ad816700d60c140f480190f661a3445587830f2a050c144853311ce034c48440ad86622e4c10380d5015a245c330870c827f39a437e8e6a815b0cc406a820704160824469820d121e1c642a28151119214dc18488a502b623640f88165003222ac16f80ad11ca0a3c3ca873721221e9c0a18097039102b646c81f1114a006445582df015a14dc184815b1726059402081c90f421e8c848901d027e0a2407a88e7044a23b216fc2d905be2394056c0ad117515166228b9281ab2e4c06a85630a92151206ac20b114a0824469820711322e4c2ae8b4501aa23243a1800d00c21f4c12881828fa70f140b281671b5e01b400b899f003a2d222aec55d11b20ce45c9816502ce04cc45d80411a8e09445cf40d58aba0ce406a81328a8b3fac47f8b9316aa2da40b281671cc20fa46d740d58a8a24245c981b30a96245c2a488ff1fd622640b281670fa6309432f88e701aa002c0078765182a398a3e9c03517262d540b281670c422b2413f868f0afe1f4c56083eb1b5d30960b38dcd07d23b120ddc2c703753056234899e814b10a40524329865208ca03fc619087d019602f841d00fe01922a9c1650aa5302e2c28bf7878210fc14b851b094b129440343b9805a0f2c1dc4bef8d5212dc07180df062a0a0a364c4c90b9e1b22150c29b054219325f2c449165127fe4ff83588e371c6c2e24be188be1a3a399c16700521cca5b1c20716c52f660e28c4497ab112426845c98b9222ca3c0c59d0f01) (ReplayFast.packedGroup 6 0x15dc19981790dba1c3c19ec59d08050ca6008825d0fb50c262b983410aee0c22181c16302ba0c0a18ac00114d50c262cd8599072e294a183c0011efd0c161c8838919d10c0e501830312a601d44a1430382c6057440b4301802e2e6a17cc62104610aae155820f03690bc630d8acc85df20ac57142df8f961f12152c38b0b5a2c241b4428d84c20a32147c3870aa90a3612881c884e714f40d94253895612c421e424d89521bca120c31501c507fe17786f883f3004c07141f5850e086c12141d383a63c142678e3483a7132c2648e3c839b1f5c40f84d4830f16540c341bd8afe17820ddc34f0b06178c2f4852308420f7a0d4c4cb0209069e52789a082d3186c129832882cb066c0b283870eb22c841b387850fd23ccc2838f7902e20b6464c803f02d20eb45424169881a07fc1e788050f56072a0b3c29b07ad056614d8661105e3fa20a1c6f518da1b7c29e851309e504fe13b8249046103563a587e5004e2d341ad40c5817e031428f8132815b186c11940878b36162a01ac199067a05c2000c087006a000425d8b93059218943728b5501aa02b4117831703822f0c0e140ad806a02b406a8035000212ec5c982c90c4a1b945aa831b02b1035601a8b930592189461b40a5814a384c70584c91c11029680684cf099a3a1a043cb9305722e0a027cc95080500d6043804f000212ec5c98b5502ca059c51f8e6b099e133473080351cc5021e00084bb17262d542b1808701aa029418a813f00a6311209fc371172503565c98249010f2e4c16380010976046c2b18b55045a0c541b881c1040e0bc4147404f97262d545b480871726091c0eb804f053a2e7a027c1d7010e013c5c98247000212ec0b381c905f201540d58feb037e2c8c595404f810e0cdc027813f0df1013e5c980870c36091c0eb81b70356013a043cb9316aa021c06a8fef05720b041a581cd027e1be430d8253009e06a40db413f800212ec5c981670a4214741e0804500a903565c98b5516d102965c980010976158c1638b55045a0dc40e0831900a5021e5c98b55010e07340e9834b058202941898251037502960a18b92810f2e4c1428b9316aa2cac0df820d06960b040e0405580aa3b3470d84cf1d7d015602a84cd0992386202ac9e71c450116313843e806b189c5fb40198e021292000cb93003200d416382c900aa00040228083173a00045c9803505820ae45aa808706960734164801901fa2eb40274087800201545c9803505920ae41638019048e021c28b80fd09ea165c0eb8bb10391021e5c98001003200d416382c900aa01145ce80838a2a0ef427b4045800201545c9803505920b0415c82c700322d5405180830696091c0e4829d008a2e4c01a82c105722d54041834b00320b1c16480550146000412381c9053e06fc0ea8c8d017e00440004083810e2e4c01a8001039a006416482b90105021e5b3800081070824106804f01fa2caa027c2530b2e0612000c055172600d416482c1058e00640b28167000236bc0a8804f014602ec043806b0105021e4678905176e01d438588e2809f021c0008055006a00645c980bb009e100c310848d0b3a024613f868e810f006401a8b93058e0b2402a8001058205442b484f5009e01ae4db848704fe1cb407f404f82ce05947348019006a0a341f08b9305820b1c02a800102a236bc1648e6b055e15ec04188cf11361b3c43d88490d8e078c03588a9083a06fc201880f002e013c005400182ce05945c98035059239ac157857b0122078c05283e1000239a404186c70d9e22044264001812202940438b93006a0ae45aa8c430002188413b81250461029600c803517260b1c02a82c901462e4c048803505722d546218001027e05a2051c1f5024102460008055172600d416482c70032004c3b18093083a02445a581bf009e31fa048cb3f02420ff431386ec8003059c0b28b93006a0b2473582c7147e0abc000857b026a042c3b888830d9e024413f8082812300d4157816702ca2e4c1648e6b0af60b1c51f8001026a042c3b888830d9e028c052809101fe020a052c6fb17260b2415c8b551886020c31080ff054e1a1a051c16702ca2e4c01a82c91cd60abc2bd82c7147e000409a810b0ee2220c36686e70d9e161411880910372020c2cc8a2c81232e4c01a82c105722d540df81d108fd015606a8035003214ec29e853f0a720154048855f17260b241608b55037e028c02a8b93014a05a613a81c881ab2e4c02a80a5039200d400c853b0a7a0b0415c8b550372237c109828e814b00d400c853b0a7a2e4c16082b9014a06e45c98b5511be084c23f40a59726092401a80190a7614f429f853900aa02442af8b9305920b045aa81bf014704ec06a4091972609445c982c105722d540e481d7173e0a741a58209042a237a02ac05503ae01540518b93006a091c048823100aa2d545c9803505920b1c00c8121069e16045d58f86814700d45c9805501220b0415c8b55069607345d6825105f102465c982c105722d541128091053a2dac5d640918b2a262202acb93006a0b241638019024214e429f853d0a762d5402a80910276004c05280e481230efc04880a311bd01565c98035003214ec1df85390a7e14f42af856105920b040b281671b5e035444e81bf00aa203a06ac16502ce36bc5c981ef067e083410580d502d22414041862101fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc62d417b813605ec6138377923e0ff20bdc7b10976026c666802d0aca058c0ae815f0aee058403387c518b6045439782cd05aa336c66383ff0b9e0f9c0bd83bb01c21fdc1308f331e5232840c9809706ee0d9a3e2c7b10976026c666802d0aca05742b6816101e213cc16a8cc707ce17340bd83bb01c21fdc1308f291ede32823dcc3e90f67173451c47b181361d5462d8ccd0aca15dc48f8cc707fa309c1ff83e7012e058c0ae815f1272251407b896887fb15942bb83fd10a91ebe26583048f4308943ed47959e5214ca39acb5d1766306a36ecb5d0a06306a341cc4708d230aa340c19902d919de7d484d486ef007c49543438026058c0ae876306860232184cf33075905ee22f809b05aa05ec66340bd8ae615dc1af80bc860b1eac21a40bd872e30ba04dc0bd05aa026c65283050612004c61587b1017a0b5404d8ca5060a1a041bb4309817a08641a0815d0666058433b80de860b026c05e815d02c20984136879501c101b60b1815d129601b44fc409b868202f416a8309060a026c01b821902ba0ccc0b0868308be038414189b70886000c400437786ee3c8a341c0bd05aa0c24182809b006e1e7a023c16302be011c4ed895f00822aba184c0bd01360c240ae8161000a0374626843704c200dc0af80c3046e0cf6206896c8613026c05e815d02be058418480bd04320d041998283136e166430f835104320d0419d84570fb62c1c12f43098e6a038204dc0bd06a2086419d8345066600f43aa82cf0c4629bc24387a10d061a0419e809b0dba07bc0df86490fb61ee4184433d86820cec2c58a3706791a0e05e83330676086401e8755059e188c53782d5060a10fc221845f06d21fa47a286828f4308641a0815d066605840098aba8d070c141ad433d8b220cf2340c0bd04320d040ae833302c20014626867781ba121c141466980f23fb40c844fb83320e760d381708653112441240bd817a19a2181c2990e821a6205ec2190ae615940ae816109f60ca40ae815f022a0b3433b8013017a164c181437583320642181c009024615cc1af8577073a18542b283330b160dd43868305060519de194861502ba058406e80df0d06164c0bc872e8be32d8429943038aee0d143098341036a0ccc0f783031842310441081a1150217c45414329843215cc2b2815d02c20ca427dc67700d10ca605e835f0ae615941a08577068a0ccc194839509f6004c18281b50c26100c0f78303184231040d08a81149a17d453d44fb8b2605740b0821909f6037406f868316ea05740b0821909f6037406f86810c2e15942b684f316850ca634f85990b1e02f41af8573068215dc1a283970b8a0ca40d6467786820ccc14140bd8432247c334832902ba057c0b08c83017a03040618005046e037413086b50332329205ec6690652320c31587a10ae615940ae857702c2110c05e87db000a313406e845f091e0e5c341867716520c141c88937135e171205ec44302c6057c11b80bd0f5e004c6528c2b033205f40b883c50f1e017c3958bf48f631edc7948f6e8f5f05740b080dd01be098422f88868f57000c40847a18f423392334c2190ae615b422e815f02c20304008866889f7159427d47a18432247a3cfc00310391e5616a848719dd1e1e2b2815d02be15b401e811509e51e0e0ae816104fe03723bdc69304391d6643484d48687078c1a1475582ba057c08b45d586ce000c3f943098dea1754184475187ce0d9a39ac43701811cbe2b2815d02be15b408b8115059a13c20d3c40d0f1d000600081a68e570004527472780021dea332c0010cc91c8e00088588e3f0004565470b800224c2384c00113ad1bce00087548b4f00042d346ed800227da2a8c0010aa11ade00086b687b700041ed46eb800226ca372c00113e11b3e000885e8d5f000445746ab80022c6a346c001146519060008c7c8bfb0004320449f8002127a2f9c0010dd5177600087868b4700042d1457d80022a2a208c0010821125e00084968af700047d6456980023d822aec0010e3d016e000805a8aab00047ac421f8002087a2a2c001154d14de0008a668a670004393452580021c8a290c0010e55147e000872e8a3b00044c644d580023df2255c00111f912960008f3088ff00042be43ad80022a12001c001000508a60e281d7075a08a401b83bd03ba0f1423f84a5081a1e3c4f98001184221f45f644a58002058c0ae808d000a3dfc2218b3488ff00041a0816302ba0cec1a2833317d621f461f8c1a881b000439a43d787120c521d6c5770ada3dc2114c1dd04510dde11b87da867b097c3ed4229807a06e40eb81c50bba177c19e8013067a3fac1f083c504520ddc1eb83ad079e31043ac8c2a879f000443e43ad98021d645fa4229807a05740af8117069e162c1d6833b066608a416743758aca15dc1bb8402867b3fac0ae815f022e00f41e2856502c60cec2bb833301162d2c1d682cf045205e41e7833d06e90f3e199833b007a05740af8117059e0d3c7df8255008a0f3a1bac57307ae0d043578577073e00f411483e102be15b40b080c30c9a110c22e81b308be0dd4182818f06ae1f7c3f08f330ea20d940248c2a87af15942bb859b08050f3e199833b059e15cc0ae815f0ada058422e80c3044a0372114c57302be15b40b0861b0452189c55a43ad807a0b241d686170c4619a21d6cfeb0aca) (ReplayFast.packedGroup 6 0x6c17d43fd8036310a1f6c01b16e10dde00d8b6a86db006c25340538036014a1abc01b07d90d2e00d8a7c868b006c8184343803615e21a0c01b06950cee01880028203006c2bf90290a7631e421e81010c850cce32284af052a1ac413c80e285ab172c1d6422b8b9e132435f414b82962c620dac35d030f3d14255416d8b9a132c2aa41638b9a15a20b0c3e515dd057e1c38314819b03342f1415d8b262b820a9c79110a503e62c68a9881ef1e4428e40f5899615ea079c61d0d1502f61a6859b00d1026e0eb818680db103443a40698c4a3fea023c02d081900f61a88556806f18941648234803f0b24145401b8036026c00f8cb1008e2d9462a815d02c20e24652834d002e037c3a1845f17da00ac3858305102202f200fc04705aa0e24652401b81362d9400f801b006e06645ae8c4e8037011c04d8b650aca058c2bb83450666058416a8c5f00da305c20181ef07d6079c4c3801b12a900de00f804701362d94614809b16ca011c1c1815d02c2005c12280df01ba31cc22f826103261e6c3cc8fb110d2199c01b84bb007a0b2437e8c76806f026c5b2843518d5007e023815d02c200dc16a801701ba098400f80f501ee01a400d80f312fd03de0b1815f02c224cc00d897681eb05740b0809b002e037416a834d16ca15941a0856d068a06b40da859b0b223fd427a803d0456162a034c03705aa007c0ae81610136005c06e82610682058c1a280f300d224fa079c0f30be1007e023809b16ca15940b1815d02be15b40b0801d003e249449380f701ea24b45ac8928806f026c01b80f916ba320a07cc389008d01a65ae81ac806f011c1a0815f068a05840b58199035a01a401b8153003625dc07c898482a700dc0b1815f126603e44a6406983321034034406d82ba05842474069813615cc2b2815d02c21e3c3cd8193032209840f181bf038a05b411b80ff039201a2023cb5701362d740368b65008e019c5f1815317ea32946418097033208a20a9c09b16ca011c0338be316ba05740b0801701ba09840a98bed17d206642f84229804a1d1c2924153808e025c0ae81610136005c06e826101be117c16a815316ca019c5f18b5d0452063c658851f060a3ea405ec4bb017a0dda0c7c199031d08a60b0815d0136005c06f845f05aa324418284bb099a00f41648c9c831f40ec0c94153808e026c5ae806d16ca05740b08c5518be2f9c6278017012e066406e802504c21d2c4d0404780da026c5b2815318be011c60b415380da058c0ae816102a6004c3b180dd03c609840238bf516a63292023c013069a011a0a9c09b16ba01b45b2815d02c230ac5f18c211836005c0cc80dd081a09844d040bd859200f2023c00b02ba058400b80df05aa058c2bb856d10aa1d8c1b6818f18b21e1c0dc83df008d01b60a980bd02ba0584036826101c2117c1b486410fe502f60ae816100da098406e8013000a30841148b3480db0cec04d80bd06be058c0ae806d196232ec1a18c2110aa1d8c1fe83e103c61e142ae8443198213a4022434382a600bc1a1845f0f3d0d0e036809b067632c4599844307d61e12036c33b013605740b0834308be313406f801300da30ec59982298886026c3ed82370db901b61a1845f06ae1fcc1b383e702c205740708c4d06be15cc2bb839707c2026c1a0834516ba1f6c0d6822500da07040cc8c8904520efa1abc16102ba026c0708c4d1f9a0d5a1a1c34301361cd41b487f30c82054a247c013137e0d0a1abcf2703c61e840e1415381360cec5b28c6b02ba05840a9845f01c2037c59982610026110c60b848f0f363f543f2836707c20f9c63283bf078a0d5a247c09b16ca3dbc62a4153891e026c5b28c550686054c60b448f81362d9462a8343182e0da424787ed0eae1fa47bc8747067631ac0ae816104c2072406e8237000a16f45f38097004a06341f58078868705740b08342891f026c5b28c5502ba05842478c170687004c6028342891f1fcc7e687e91ef2026c5b28c5502c6057c0338be30f9e19e4627433b817a0d7c04d8b650ae615940b1815d02be0584215848f00d2037c13080130676315460b8c7308d22b442fc87f303323f346278f270f9e251c5f18c98867705840ae857306be159405e842b091e037c009833b08d21a0c65d802f07d6326219dc16102ba026c2b9835f0aca02f4215848f01be004c034826106d21fbc3f98fa910d23f34397862505923fa441e81e31e4e32ea05ec15d013601ac05e87f30f06004c5b2834106760d14199868115d6190461d468182ba026c035816104fe038422f8621046a0b2405e87ef1f520ddc3f48f791e661fcc3c18013000a03fc11b8b650e5e16f45f185328b7b026c5b2816302be1f3c2de8c4f038a1a02397cbdb0c82312a1bbc09b16ca31546588bdb198102f604d815d04fe058454480e08137026c48f8cc7017a0ddc7f583c107ff0f841e2889286ef00dc25d809b06ee334448f8cc702be05841c4800310221f9c21a845f06b6313439f4377813602f419d833307fe00dc27584e906ee14cc16782611e52070c0f18f2719410ffe04d891f198e0e2405e833b066600f43aa8feb059e0f845c2862308be10fc221895a86ef05740af816101c2037421b8c1082f71e540c840bd813605ec5f88377198e02f460c4377813633341bb8c27006205740b082d5002e334406f872f08be)) (q (ReplayFast.packedGroup 6 0x192c153810c8427084c309410d85da07441a082c50dbe04340e14215869a409a086c31b00a502663ba83a28083185c2c986f50c9605742f1842105c60d3c1a88225062e152c18e80410dc61bdc1a186a10fa10106112815d05c60d3c1a88317063a152c2c986f50bc60acc30b864b08420d34337800912560a9c31586b305ca1b641a0860f042a083410b83951436023c3508151068603c408684fd00820c8445e88b7116222fc45a842d09320b8404c4321864223dc46a801d114d010646b890d1146010445c43178dea185c36f88990a2a14fc08984f2844b185c2c986f50c9605742f1842105c60d341a8866f001224ac21086f50c2e039411286df09ba059a112c3170ce20894387466f895212cc44c866f0f7d12ce28a853906850e56259839485c7164c37a85e30c2e192c3a085af1ff5010602082e28e8305742c986f50bc61c0e2108a8e844b164c37a86170ac2089429e86df02ce07442f184dd8c1e2a3a112c2a7113231b418b8703044a0a0a251c53b09ba0fbc1a14085810a128c3a0495587d6172c184836a92a716742418378929b296c23f42d784fe28bc24380bb81760b5a493c3e51e990b5e0e4862703662ccc493868f0b320b5a4a5c01f0be3056433e42cb858e0dc416581c0886f005c63c40b1845a02c42f8424f8996125a125c24b049e0d02174c255015a036c22b864901861a7421b851905d125263f388208ecf08f43b38814928f1f947d8898a928b187c14b4943870e1abc56e847e927f0e241f285d4927b16544e2493b88863e2a49cc02d0af924de163822c91fb098447e4935805a0f2c29b405d8256017246fc8df0d8d1e1e3a38f791e8a009c073878690271bd440949339cca0e1c72f49319cce0694767482b847a12ac4158636925b00b42aa492b8c2e164c509492983362252493c28b01761a2244cc6171685013e246859d0c3e013c4db42ab84ba2e3444c82ab0ca124961c3879e82031604080491f8d161a1c18889e0922f04ac56b4437886e044406149118b02243e1c388211f4511ce1f883be809f005c5e488db18f21ff426d873b0eba11cc26b804e92130e941d643bb871225641b283bb08be12ec1ad8443087506a60ab8155035115e62e78578920b0e0c56385d29207005c7c348a5883a229247fc25501fd23f611b8bfc91f709545fe48f188921542476c2512031239e3d0831902291b761c386dc91cb0e1c56848e393b2252455e48df948a0daa46ec0310b9a2e0203bc029012e01dc29948d98c4a22ba09ac13514091916124864491a70014467c59d0906233614b88c9887a231e8148c790a76144c5e483429187172c23f416785ca059a460c53b082e0d0a1f6c209067e0cc41f648bb88922f9411e835b132a1f8c3de88331e46197431c4087869a021a1bbc30b0316062414e8376916716644e648af859222ae119868304691aa630b86a908b229b2454c62f142e2c8c5a844758c3e10fc21e84d708ea0d0a452c081014d22863498b5f075922761f485cd07964112341c29b0d06070a12fc29b05060cb412f4227844a089c552489b8b9e133c2aa425b84f60b04116420f8022096c0c4818b041e0d02037c06f032122660088bd0910f075c04d81c1037e062c5d282090f41220e5128935070121f62f685aa90f7005c2e980df10bf03b41cf485995ce009a42ac389072238da429c78f02e121361c8882e907b0e440d2817118d216b2417c26d0ef520962c0857f090e1a2a1eec391034a0f72410c45f16160d6a06bc0d70239046e59684ed059a02e408d437d802e0df221cc3e508721b3a40fc391034a27fa40ec19b02e1205e7ea87e5101f2c4c1b348079cfa08f47804805950e08743cd86311279019600280648fb7160427587db052d2006586862c8fa712143e947f78c7220ac255410182020a5a3f0c3cb0aa91f6e2c084eb003210fa037c06f0049019609580648fa7160414b801702011f3e34e8bbc8f9b00ac28f42f583660064022406b9416036403542cb846630dc02941ff8c4a0b2c0ac85da818f03f40ff82f5018d06b615481ac8f9714ec20047c986160dda178c2eb0681006e00d82f08f8f00b418347c5858a0d023b2c2cf061a18ba06dc61901b50fee1cb83fb0ec91a6600987428937126c34c47b1885a149c23747af89121d92377c51b0a47107c1a1409981321bba099c5930ca5015e291805702651e86172830d06811e1e002817106b608dc45046e1916613bc16686e08f070c245684755805624ea044c14d028a02240e182e7059d1cfe2b68c6f090a005c1fb83f508761c04027473592ca1352397c14501b919d633a8199034a3aaa0fac2d103e91a6631882930d311ca607580dc8dbb0c241b346db875a3ccc2d383a706cd05ee0cc817a848309040a846bf952e176c163837104921a0e0e0831300a51a0629d87648ccf004c0a280de8c8f005c36d4645858e070c0298c4489b7166c00b87fd0e7612141ab837f0a7601c463c84db068515ae2e5856a80e310f403882968c870d4439445f1a02e08d22dec337054603122bcc4c90ad115de1c38354800f001c2c5416983422f1200dc01b02d1006600d80188ae7006c403456d8036302a0acc01b02b1059e00d8166809f006c02743d380360f4a2b2c01b13f913a600d89aa894f006c32341e18036078209dc01b0275123e00d8b6885f7) (q (ReplayFast.packedGroup 6 0x66c2c087931e523de40b8823704660b2416a8d808c6317d431d875b0f2620a47bc879b0fca3f340cd8593070e05c41ad85ab0b5a1c643188c07116e147231dc5f50512151414988cb0b1a20e46c28655064a112424f863a8cab163441c8d850b1a0a24149863b129619546cb48398a8a0a2414988b9064a2f540cc8838917316342c084a705ea365c25d88ab055e0ae42e5821f0a3a36547e68f270faa22ce0f18a788beb17d446582610b020a241498231046e16346bd88b311722ccc22185029173163413088b9003e365a45cc4870b02098411a82310b1a36546bd8237055e140c2c08443087e22d625d821e916716346bd82610b020a241498231046e151419287158892140a2fac2610bea356c2c082891ab208d41648d67070e0a246ac82cb1a7219546ae88171185195601985cf135117d613082890b02066c32a85f50f121f7c0b8816f123608dc0b283c504620f841df89091ad519562c08d69046a08c416482371b0205c47bc85cb095517d6794819110623ccc1c383670bea16aa144c6550b2616341448715116622d46b148b78fce1fcc1c3836706d2246c4ac835b0a5e101409385070922260245ac26104da366414a8d7d070e21d47ea87e5081a205c1b3891b074e361a459c58d051219542c98d630e2a22c65158b2e8faf00c41f385d48cab1c542c68289034a163414487150caa0e4411e81710f1e1f9435a85930b1a292c33d844304c21f5c6bc8d5f04da0a546c847d78fa626dc6ad826d1afd195638a823d0b1a0a241c387d70cf60d6c22188b304c222c411e85810336357c21e845f1f461fa43f78f791ece1952459c23d0b02264c35a87b703363ccc40c8d5e916305c43c48f33106216b434886931f7a16042bf868b087a364240ccfbd08791f5e4ce87158b1a0a242c985830afe16045488d531a8e0e442c0857f034220bc6aa87150f3621140c985ad04c21a444de868b104a352c22f8ad91a9d1c561c885811faa1f9443c867b0886353c488843d0906352a14ac301052a26f2378c38304891a6e3f989108c770b2c6a0444b88d21d7a169c2891ade1604455428985a60a2217bc94708fd0b4e1c285450f7a0b4c6c288891b1a129c6cb85cb0a390b4e3de86ea85130e142a2823d04420a243c882d30dd63612169c3850a8a222422542898a8a0e144c9823d04420bdc6018bff02e605c40fd82d30512254480e463592ba0e1431a8d410fb60b2c19288891add18d62bf89971a6600bc320840d0a8a2f5419284a71186365a225cd8d0fb6129c6a082b51b2d04062418100870b160c2c0857f0b1a2a446a843258b1a3632149c58d1add055e225838506b5055638a83c717a61f5c80988eb05ba0a4c34d410582aa055c0824293864a0a4c378863a85bb18e431a82dd0de11c5638a87170c69151640c89b10a8a26bc0328971114f00c41f38897871217522a2c0170b0615143a1895c8a8b01944b883cb112e005c2a248a38e56203a2a2c06512e20f2c2a28897912e26ba2a2c06512e20f2c0328971103226c4018857f0b9a151244bc06512e220644d8803107ce10441838003112e1ffc4ba889b885a0ed244bc0310b0210445868306911b00c4206481992f220644d7801500ca25c42c1800b001a2574016888712f5206640c838900ca25c43f987e712b21472032c97912f60194443c5250a6621667bc8f290cf1203e3c7879b0cf1019640c87e70fe615fc0328941005e203a032c8190fce1fcc2bf806512ba00a4407c9b1132e203c4d7406590321f9c2c1874300ca0f141ac8389002e26ba032c58300ca0efa0d3c1a713e5203e1c4880e90733f343c8858102e2241c0c948199f9a1e444bd867912f10b2e2c0883905950d567ea87e5111a0d52178c30d05e1201600980928d77160411b86bb1009194e2c986530bd2110c7cf460b8c1618b2032c0650e851fae1c88ba28fab0b0409f83408eb31a4c3ac86628fa331bc1e083d506851f2613688f887f30fe41a1452b84da14aa040c08100c107f601c81fd17bd1efe6cf80331b891ec619386ce86770cec375472d84da1cb2301c8490c051d0633b83270f1d16ce3c885b28e5b27a44c9470d84da225a37bcbb90e190d1626483448ddf068431f46d989ae0d0a316c23d0ced12be3268653095e2d0226ec69313de18b21fdc4dd0fd600541fd418b8022164412888ed17ba0be414e818a85fb1a7c2c7859905fa0e5e2e28425072d15de1c38577161a0da233bc1a502e1031e28b80c68ce30cc447343fb8ac20fea18ec491063905b6019816c8287050c02042d185a20722337c5cd124d192e019889a829715840a546138b96290a0d4c03303510246310809080bb003402e454b8c2a22ca29ec595110d13fe17d8b4a810714ec04144fd8b1e274214ec29d0f9113ce30f88d289bb12b437744998a2e2062210c54b143506760cc819c882f185c4e443a385f6002a16fc38b034221647d142d180262ccc06c872c856f082c55481ee84e30bdc168821b04e20b7c15b4271843609c21cac319062603721a2c67708690a3e224828e86431164020431d89fe1ec214cc6f50c99021614c8084862f103452a430f93f61f52176c31b061a1b7a171c53f061e044c0a842e183a20d02159c6e30a7a1b7a113c41711820d1444c422589ca3faa10bc227154a0c2c14140419256010430b85930dea) (ReplayFast.packedGroup 6 0xa3471381c9046e3e8c3f48f79103a094470440459c32011471f818d1c4e0a3422f84f71c660e242fc81970022026a146c26d090e39120c6c45f1c7e0634146859912b23912146ce3f0c4e1644491418d851a38fa022ce19008a390c70487090b3239144ad8e4508be38fc4ac80451c8a13dc719845f1c7e09840e482a70696391c50086fd129a0eb440083831092065c0c685a50c010d2e1a58e3e8e131c243988e4492bb168430f835112e6162a398ce3f0c3e1cc471f47099c12386438480451c8638244adce27105f09b41c947099c32117c4178e3f0e12190c723482f88be13dc7198e3f04c2072411b865b923a196c1c24045905e1664722845f1c7e115c0228e2704da1c240208e46808b38fc022826112b31c244a58e46808b011425d828b055e087c00f8e4692a3097427e492b86122472417c58f1c7e186449144f789ee390471f8e19125620bc2ce8e4501b6390c4a8884d1c4d25467218b33088605a2102c2510409231e3ca8f6e905f390406d8e4312a2005c2e98383105e39144db88c7197120be4178e269193186400b88c9089d254659981b30886231c00a8da51283079c476492b890a38fa00dc011003523b643c8b6f138d2336313870d890a005c4664517888623b227bce3f09ee389c31385a112e6021a27bce3f09ee145c70447058b22021a28bc01706a23e1a27bce3f090a38fc27b804f1c8913de27b823d0e1a386227bce3f01b6390a1bbc51709ed08160e48377040917162c78086863f110c25d88f685470d3c09141678b32190c2c68b750c3a1bd434f831f028628a42e2860f02ce0b9415186870e0a0d02493c3870bba25f456c85cf0886383c0208e1288730e2c21c45778742164c7078e130b9e15dc70580a50dc915de2e786dd08fe1f941d68f330b0215dc1d389078b9e15f2080c101090632e400a8e031b3a241c0d089091c122e14709890d83ce2b12484c4bb092d241e2c68e0c920b0b2451743af875e11fa2dbc193070e16da47bc48508751c5e2e784c912591a861f28934895312a43508bee813b1c5c11e823b013923d67e5819291db0e0c2b848eb8886127a473c61f087e00644a248d787163d444e345479132151c20b45139492144c7fc80e48fef11243fb48d59ef23f3433c48cb802e2d2a2f3c5e91196179a469c33903dd12d625a82418482037a23ac61f08ea138421f48cb8b1a2c8a1fcc2b504410fc61f883f885e717942f082f301f923063e9858a917f1f4c03e43798ac20de245ec01706f51db6009876c9173161421e83fb895a0fea459c01506f5210e31388aa814f108c05342a7854e26ea41cc00d168d20962cd8a368f870efc25183c08f431b643adc565077d1b661ea83d1096615ca1f7c3bf07820fbc2c144558c46136422a46bb8b1a166c30689de8a2b2e8428a846c8d2f1e44316434b84c2007a14bc62306860d2c24082968d071cec242858520651966275856c8c7b094417c439f8b2227121bcc55f0a720e7c1bc458389c21b62291c3d507a20d0a244c18706b1104e0d085aa870b06640b843338892354a16ac37d2066122429142cb8fa612143fe807d02f201c2067c0cf0d050a4e2c08b8880a707ac0f680530f420702144c02f1a5109f60a9827d0b0615fc2c08a910526353c22483850c7a054c13e85830afe160454882931a9e11241448d49059634dc5e688d91aad0936126868685a71b9c571429382a6160c2bf85811522351c14481530b0615fc2c08a911a9216341498d5500d626dc243882500260cca149c153070a160c2bf858115221f4c6a5838704fa1a4c1498443087a117c32c8fa28527054c13e8169070909f60a985930b0616042bf8a911aa5054e14482d50526164c0a982d304fa35c2192c44310f109f62c98d6303360c94209826104fa064c4f2879b038a10341658c93037e350c1a081eb140d104e2c985a11ac6066c2c082350462104c172823706220d040b887891e5222cc0bb43258b0204fa169c2d5052616842c9815305120c94169463b8f223f3431d46958fbe1f9c79487910c7716040cd875b0ba3241c0b842d385a6069443c87df1e52164c2d0829515a63562169c581088611242e88d6c82a7164c14982d50512054c6b982d30fa635b2169cd71089220320a9c293034a054a101c7e51f6224141ad41538b260a4c144858105a636641c88d6302a61a5c34a820304c208c411b81710f123de47948831095605dc121c5ef0b55080e1c88a8713ca22543cd82d90e96090c01382030f85054e2c0821d0b5a0984423815304610b4e1698593052611245e2863b1ac90b4e16982931372364434986bb1abd20864148f79072206942dd8bc48d770e4435d883c900312ac28e8f791f9a05c40c9823704c20722358c5cf0a3918ee6cc83910d76171a31ac3ef10710c9613f82948527151416a858d05a60c9422482931b2e18d42a88d848527163414942d38fa60b52149c28905260b2416946318cee196c7d145f58b023f543f2882106d10a960d282a485ab0b542fa863b051235642c98d630c62357c6ad83870d62359434988f50b02211442187e510d220041ad46b1851235642c985a10b0204fc36186b1104920e61e883be904b09fc41246319ab60e1c22485a102d606c41cc81a5178a299413f8d6485ab18ec2fa82890c6235a416a875a8cab0ae453c834085ab)))) (q (q (ReplayFast.packedGroup 6 0x38a40cd8387047a063219ec07d085a0cf40cd83870bea1e6c4228b0f15d238b219ece511c5609b411e8999067a00b46a0442d9c6e38e42168e248b2f38dc71c8e25047a20722a7c5f50f1d140e59c804106a2110c71a8e490a9e066c11b85b717fa09b471444f79c1638341a88b391c1e007c4268e04871f0ca401b86431c520e3c4178e4a871f01042218045071e130e2e689ec871f0f141e58adb1a7d0dde11e826d08f10ca63218e0a834f0d341948377034e38447108e53006e38bc1c784bd833612de00b818a834f0d340d38e1d1c0600dc70a83a31672387a1d1c449047a263c1018860834f01141d18037096e066c1a68b39097a09b435a823d034d12f67168169889205a225bc34d1672394424d844904061eea24dce2b0d8a39421d1c34d1c1a00dc702884d1672383a1bbc377117e39321c7cb391cad0dde1a6838f06ee386a1c7c34d16720e3c1d18037085f20bc45f8e28885b09b411e819b0d690e8e1a683771c950e3e1a68e0b06ef188c4604329808a0ca41bb83a31c22395c224834d0b9a27b41e283cb1a8a16341c78ffa87470114194828b06ed0bbe136823d0d8a21cc3da86e705dd0e5e3dd83ab08190e361e5830685170d347fd86250b1a17341c684d51ece0e5c70a8e1f047a0a2c4c943978b9a13547b38625034e11244f683c507960e3c3628d3a871f07745088afa834f17347168f69055e2bec0e08d43038a00b40d3438d9c1e1124101847e86ef0ddc1ab8e4c86ef0ca41a683571ff6386c7058e4b0c4a0d2e4178e2886530d3451b42f9833209b44f542f7833227aa168c1df0557110c020425b81ba2cc4071420f8a3a12ac2b887911052110c43b8170831f0d345a7418b889208f44c888528253264423f40c988fe3f5405ac46912390276128825b041d01ee09d82c10ca9011670c8045016a01ec04e81291c8611240648e41167a09840c7818b1c65032602284490b2216640c58e33071225f433d845f0fbe1f9c3f187491e521ef441982ab000e03241308a6885571624146c011074503262cc80c90d16002434880e30c72039c11b8761032e009a10ec34d1f0d062e1a689028253027403d80b51c3218540948e41031638cc10e8b3d04c2063a10ec5970555063e0d08391008a21e44be87850fbe117c3a48f29004e01bc07381f91b49062e1a687808253165c30a80450b321a7c094818b1c660e244be845f0d1609841ad87df0fce3ca43de8f230f16001c4e5418b8b2e185404341298886254204ec04500f602d470c8e09033202747218449047a0ca452586f11c6502767048e19033201ec05a8657031639040d88391013a1ad459e8a87165e08740c7823b0f36126c3f2886f06b21e8c094409d831639041c886150332011432b842b18c609841348263047e38cc1cc809d08860a342168a7f0082048204ec3910332140c43c88ed165218a43ef846103e620c404e85ac847f167424680170602236c25b868a831706640c586b5046e13f42218aed1c66064c5b782a483171a7c2cc8615008a0984345845f091a38cc1c4865b165208dc22184fc80f702d470c80451c4e08fc721844900f638241688261167a062c72042d180f618f4704407b84fe066402284490c420be411b838506521e3c3c68e331f6220cc2ce86390d2201ec345423f816a23fc71340b59c32391405a8e09047e0b4471342ab88860aaa168c26d179d08fe05a8e09008a08fc721844902d239041338e330b36005c382862514020bdc022428b8e4619743fb423f816a006c70440b5833202d4102c26d1456279205ace27033201141028e43051618941338e33047e02d40c942678712080211fc28b0c4a391c2c2804518c6319c5008449033211fc255888b0ae23ec47bc8383071e0e344f983850ba607cc11f845f085e12f42618266851706640228449178a25cc0cc804508922f1472082d1046e08c413081930f361f94152828a85a306640228449178a3904281828b810e38ca102ce270176186c022842b14020b240a140bb83320eb42558f291ef2064c47e8384808b386471f8045136e110c27b8e330712187c05d83510f0a0d6c3f2847f019239042fd88ec8193164406440b59e5228041d640459c8a08140228e3f1c3209b41458e41016a2cf472184430c3210f2145c2051c8a386413684f71c660e2414584430f0a0d6c3ef87e51e5211fc2fd8f26851702ec008834b1c7e164470c84f71c660e241028e45008a0d4421e843b1542031c2c2828b05a2065c587879b0fca03541ac87dd14750b462c8876104ae1ab41bb428b8ace157c5134205817638fc7138595040902d627b8e33071602d43bd42058022081205dce3f05a2187c022843d08860a2c72080bb1c12011471f80db1c860e4e11e85c681770b44704804509ee38cc71f8e271666110c70c80bb04c20a2c720819b0b6d0a2e71f82d10b32257205dc1b301760a2a16bc2d703650dde1cb85c085a3391470482d11c310d2e71f804501b50b460cc80b503261e6c3f2834b05a2389a1a5c0451c7e036c1c98e4285a3011427b8e331c7e2ccc153c443054b0e241ad40b5808a38fc130826d1c4e0b4459981c9016a038a146c593054a2484318418d95d231a40b8409b8c32270c21f804106ed011604d80451c82386422f84f71c660e440d085f8813713dc719845f1c32011472082611c7e) (ReplayFast.packedGroup 6 0x39240cd861d18ea162c72581011c5208f435a826105290406724803705920984100901880fb011400f83b10202105403e835118ea011422689e302c910b61c3842c82cb066c2e6846b070e0f942fa81650f1e05ba235c0f70b2d113672885cd12960e8c715442f8d2a1a6a16bc48705ad105600f861d0e19040670683510c3a162c08083e38872381a1d8c01f008a190c1d8838f9c6a16342e683e5075a24d41c785bf1a7d0ec630e8afe87530e242a78384874708f428e840f0f2206521cbc351172d0e3e4248a1486971fa446a87f2851f3814145c26d034227aa135c51d0f2206642e882f682af17342dc40bb86a21b0200fc01f008a055c1458e5b1c2238842e7828f1c7609ac72d85cf099211fc7ae83b91a8a003426a858d017638bc2bd86e5111a110c72b8dad1e7a2bec2c48345855e270205dce211cb6173c2558f45071202ec33d8e56851f396c26485cf08fe3d741dc8d45001a22345a38dac8517007c0ab842b008a0a2c71180550b9e0d2470b834d08fe3d741dc8d39001a2d1c6cf80310dca387c19e8e15082a000c22f87ff109e40ca145c28b003e0a3a19ec61b0e890a861e5802d10b90a3e0228b8f0b710a2e00f8157085601147018e13014a173c1458e0708d20d12145ce130b9e0d340fd8e0f08fe3d741dc8d370e8a186c50f8e0483f7173c37241598dca383a0abc01f008a055c72d8e111c4239342e781591c7607ec135ce5304cb0e1c36d86ae83f739342e78e2106a207ec7084159808a396c2e78e2104ca394c0cd81590a3a1e4440e823d090a036c72b42659cb638841a880450b9e07ee7fd86190c4e147472b8e2f0f2208f41c24159900238ba0abc01f008a05647118e1b0b9e0d440ab8e1d075a3ccc0fd8e17070e1abc3a883cb1b3e1a6469c41fb9c06173c26a88330d621ef40fd826104ca18643138e1f1c2a1a4c11e87590c6e1ae4792426589560d442c585931042387a0fdc7911c0607ec70a870d0c3218b470f41fb839208dc33b415782b2386c00f80451c06055c0fd8e171c46173c1d688490d621ef43c8826106a23fec30c86270dfa0f9470f8e15067a18120fdce031c4601142e786b1075a1e443de884904c20d447118ffb0c32189c70f8e15047a1ff441f82a082af056470d801f1c060d4471180450b9e315c6298ffb0c32189c70f8e15047a0a2c70b84ab0d623de43de8173038a17ac1358265047a173c2558f7902e605c40fd847f0fca055c7ea891d054a19b4235865d089a0f8c374882a85170d447fd862705160a3a19ec23d03c60a82177c19b03c618bc6a041a784da26640d34159803e0562165c6b11f9a1e4433c4159808a2e3c2dc815885433c9458e8172851f1ff47e284850a9210dc200428b8ffa02247e24159808a382c70981591c0e085e2e781e1875a3ccc1f2866c82b3011470981590b9e07842b58d9c83c30d4400a8743034d077e1c88677034a063611b80d482d315c422188f682b309b44668e04803f078400f826102b205a47088e211ca6066c10b8e57089216dc71d828b097a38ba0b4c15903c2007c0228169042e063470f8e1d08920a3c70a83a303be385a147c4490c4a0b241198afb046e34e44c783cb156221820c6c169042e09840c6828f0516066c0c9879b0f263f547bc88e50b2d0a3e130828b002e066c5978193038a1e4c3cc882910d213744cd8e2c8517098431282c90466080611b8928831b39442248201072e126a0b4ce031c1a13dc1a68b3902d2383a0acc1e1003e09840ac8e111c4239347298623033601f40c9879b1faa1f94488870d1c7505660f0801f008a0a2c10b81591c36387c70e86930be20ea470a4159803e0784022828b042e0a3c0ac82a1031a392a150c7d30679056600f81e1008a0a2c10b828f003e16040ac429d879624b458889ec851f01f47258201031b10bc0c642178c2e1bd42c984af0542085a145c2611c06382c7068623129638141658e07133234dc1e5802d02bd078600f828f051601140f083291cad0a2e14e804503c20a2c130820105de140c70b42ef8b1a0bbc2348bb2851701140f0828a86531124168429d808a0784707828b04ce381a147c28f053a0aee3218e1a853b007c194864303c2392c1a582018c4a05661648159046507862c686430c2e010437a814306160a8414182bb0682183c40985e1053a07843ec85c2834f24e469b401f808a069c1008e3b1c2238841d88e53003e0e3c726401f803e38bc3118351070e2ce42c58e57085b17d411e878f10390ec6147838f85a2110c22480411cad0b4638f85a3060e0ec45ad428f8c863932100c1a7008a0a3c7018e17071e38741c3842d1c3608041688e1e885b38741a8801f1c2a2ce470f8693075308f441e438f8c86140c70d428f808a0e3c26184f7006e0ea4234842d0a2638ac1478e2c885b01042168443154638aa1d4c42b1c6e38940cd872d1c72185c59c804102860abc1d444f79c1a381c234892689870e3c27b858d008a00dc261850305dd144e1368bb28a0711a433242ef9c72389422482ee898710ac0228617146e01040a18443055e0ea421684c3078a0f2c56d8d3a8753110c004842b008a38941368b6d0f161eec28987e511d20ea41ae44f79c0e00dc702842d04ce383a216c42b0c2e01040a18443055e20d21c7c38f008a13dc2818037067a063671a8e491c96)) (q (ReplayFast.packedGroup 6 0x1142e6805507ca0a3c36e8e1c851f01140ab83a500aa01141f285cd0dba383202ac0450b9a007c14782f9074a387470181210136388c02a821f055e12ac7bc8585085e070470a81c510950a3e0228157051d02460cd8585012208d2147c0450b9a026c09083a5003e161470680a5034e0a3c7098e0d0b9a1bf41d882af043d0ec611a8b7d04c21d6470742f9889a38820d3ce070b3a3842090c121003e01140d382f9076210e42208e2485bb1a4c16e43b187620e9470e43b187620be602283a51c1a0f8c0d3c0450b9a04841d2801f034e0be470a842f1c390be61d881a685170abc0a141a7803e167402285cd02420e947068e031c0a0a2c7084121882a007a04dc1a7008a007c04d8b8f0b3a09ac17c81211c2d0be6022826b0936026c022801f0b3a0f8c135409b85f2026c13581a7003e01147108b8f095616142bf8391034a208421642f98762026e00f8e03034e384c70880450b9e09ac1d2858509563d141c881a110f22284221809b1c1d09ae1d28e0d034e395400f804504d6167471b83e51caa173c1d68f3310aa0d9a135c5cf1c3a394c2c2826b05f1069e022801f074a069c2358479097911062e68440897b17344a5842f1c29126e2d986ea88f3007c02283a502ae069a235c045003e0e9423583931c6d11ae0d3859d1c3a394c2e6894b05f30be471541a79c1a252c70283e30b3a384470185cd034d11362ce8e16888312ac7bc85850afe18b41c881a5041e38e2217c4ab1ef216142bf862d07220694216c20f1c3d10662218818882b1614457437986f2230a1d2c01f0b3601141d283931c2d0e96022801f02ae0e921eec45700810e962cd8e07072717340f043799faa19b21a2c3cb005a0e3a182c65f04dd0bbe184866c85cb1fcc13742cb88821aaa15dc46906090a561f280310af1099611b839c849b0f2c49642238992125a0fac0310f6106b63f3898a82ef003406a41698f0a0d9c22187ed087e1fe41114165847a1d0204dc593087a120404d415984c22db2042c4850ffa191c21b87cb070605a203ec88d08fd007e022807d02b2388c2e78e03003e02140b284c9035a173c30a818f1c2e0e1c2c981a5041d05962d080451c46173c70d81651c3e07d40bb8e1683eb0de470d416586a231d2090c3e50db9021603e804502b2388c2e7801f02ca10ac2648121010a06b63728e1e810b38740fa869f1c46132463a81fb1c3a1a7c4898657010a22b407681ad05f907ee2c38a7883eb388c2648e1d069a07ec70f891502fa0f2c01881f483f70d3430a8ffa83eb367c5728d3882fb1124217416580fa387400f84af1c3505660b2807d02b2007c0be8e1f0892380c48283931c2905f60c78e17070e0114020844306b61f94367416580fa386c03e8e0302b2007c022835118ea387c30e894b1c2a08f40b28e170b9a05de1c383ad0956154c4188f790b75059624183dd0879056603e8e1d003e380c02282bb02b20ca470f4159808a173414a40ff90620eb207bc0f70c59024613089ea80fb007c03e826501fe02440ac804503f605dc126817d0b9e12ac28e846b1e8a31ec0b286dc82fb066c7188e591c7a112411e83a502f905de172847882b3007c30a826500fa024407f804502b20b2c2e784c9095613547bc8fa905de066c40e816f0ed2117c16c819b0b9e11fc7ae83b9075a3ca430a862b02ee27ac0f9826103961a3c3d286fb0f8207d439a42ef8b9e132423f8f5d0772135431582d11c5635042218545068a2bea172c5cf075a11fc7948f5d0b9e13241dc8ac9048a106442f830104c2064c1778f26859718540228e5503360b2c71e83870b26083c2d988228597185412283830b262e3c10741598856011470980a50b2638142e7857b09aa11fc2218f5d13820ee41578afb1a6d024600f862101fe099403e804502b211e42e784c9145e024415786fb0e6907ee21580451c2602940fd8e0e82b323fc00f40ff80fa099400f804502b203fc172847905960112172c2e50b9e11fc2528fb11fbe15443b4844308be17642a586e70df61b22172caed0d3e18547188e3d05a2110c27e8237082905fe11e844902fd03fe0ac8045085a163431084790b9e03fc51782e509563de4226860f0fa911e61948e58885f1eac5d74159885604840228e13014a173c0ac8e070dca383c34f861518ea0f945f9890108be1a12216c69f0c4212f20acce130b9e2bfc30a8158871f31ec4b7426580fa007c022838f085a382c7278e490b9e10bc1328e34885f39241a68b4f085e392c71484ab047a3de440e442f9c920d3423c8fd8885b01f400f804506a2187c63a858b06f2126c217842d0b9e130a216ce591c6238f42168e54898711ac23f88550be910be022842f0b9e130a217ce3d1caa18ec21744c38c3e09aa24dce070aee38321c7c49b095e0e3a25eca2f04fe247a257c35118b9126e2c6834d169e021c7ec861f1c52382c7278e4b0b9e08f42558f7907090de6241861f197201c41bc843c88f318ec28e437986f22cfa226c23718122c9a1d2c387089a0e943c2444d8aa611aa126c3291ca101f603e83b1049910562e686650a1a11e21d8c15700890a56020851702cd093608082d10089040622184490082383a03ec01f008a0ec403e8e0b1c92040471a8201870e16cc43a87f30fce10341b38165874e246a048c0ff04fe09340484101869a) (q (ReplayFast.packedGroup 6 0x155c74a4069823a01a2080c19913c901a6253810100d200742568e350bb22e8424d8e48820315dc08e801d00d2129c6d384a7114634fa067c35906ba0e0c22184b88087383c0918e0c803b15dc08e801d019e12f446c8e0512c6384430e834f020216a41f08785070e010c70644bd823a007406784bd1c0e0fdc08085a8897b047400e80cf11b20d3c6ce8e071a6e38140148441081a38443cd80170c3a17e400540cf823a033a24dc3c509790c0e3c88884819f12b424d801d0b6e033c32b806509de38dc2d988751112066c42384d10e9621542228027060616b2067c01d093616dc2ef849b17420f4406745df89de38dc71d826d116116de1a785d909de222471c8123040a38ea24dc4ad093513be46c8e248937126c08e801d09de34940cc88890c7e350c7e6859689df13bc1a788a3033222246d5880f104a1d2c3f2840d1b521eb41c8803b004913be69e88a31b45126e00e849b023b13bc4d382cd144a04742ef81470dc1126e24d88d91c4a34ec00b8199012e00a431f81e70f3619a43a583e10c220db42cd8e2a893723646d044138052000a00ec5770039040e136852c803b126c215819f020601a42db8af5003a35441c3881708fe1e6c42289c70bde104a00ec42b003a004c0cf802b18f610343af88f908be0984318c0e501c60534075862d96f20d041fe8a788b6f355401585b6893710ac00e819f00d2126c0328d4b0e1613445ea844300823a0224dc0690c5a265c5d085d9078a18c46aa849b0be918c65d083c50bb201a4220802b1aa220dc3e4462d9a9613dc74140658b3a265a00ec57700d21704032819f081a1e6c081801c82bf0e1c0af852194c6175200ec34f003a36f42ab85af1b71007629087570c7e0fac0f385d5003a01e2032c57700c918460d087ea80cb067c03485c1069e18b4032800a8b8300ac0178d2680cb01a4206879b0882019430e80171d050196001834f09a22f54221861100ca17042c5462d80d218c4693802f0c5918c603480f10eaa18b6002819f00d21034292800308821e6c7a288110bf2161430e86171d06262c74f45f980060d3c2688bd50886184403285f88c2301043778dba8bf3001c2e0c5c10beb2eec73f45c1810e2e5c741419f8aee01a446c8e71033e352401585c11ce616be1c385af02bd17c623f81af9f623f5423481ae8ba30e2440b419f8ba201a446c8e6d174217641e28e73033e003424d8d488bb3166c4cb45d18aee1742032cbd500c917462ec85d100d223647398db1070e17ae01783eb0ba917662e8806911b239c46a485c1869e1c2c2258e77024617022e8c0690ba223646d8867507c51746034834f11b239c46a48e6d104a170673a85bb8e162f522dbc38907ae16be5318c988b4b183420141038882112c234826d0f921ef43c58fb1020508be31282c90cc23fa40e281e3081a1e6c11745a38056221a117cf2704c208bc11b86aa859710343dd823d05962052034c4ad00d1165e15584d0895b0e2440b880e85f30664336838900dd06f651b85850afe010437a844305f20f140ae81bd038a16bc43f86aa80d315dc0344421856e06fa067c9970b3616742c2846d07ee2e8400a832318a2023c2108597101628b2034c069019e2e8428a83f70a2603c425685228b2f177c36b81c0895b00542b78323011e2de423d80ed07fa0dec071829b095a1f3a067c0cf00d2161e289854e840b06641024579869e31d2067c06911b2033c1bf842d110e00ac6958d330b66222426882ab1a69153e29187c287c700bc1f14091855e0242288c6f50ca5130e0cd854a80d3033c2618577069e2ce446c80690056153a034c34f019e01a42618b390aee14446be842f1e0d15de65b83d916a22bec31781dd0dae179a2a8cde5051e3c1a034c4c300d20d3c51b8a231ff514460018bd480d30d3c261851109860d3c0348a37019e153c01585508a9f35f44448d688987153c26180cf11b215dc0158d69111235f402088890af235f22bbc0cf0b0e16640018bd50aed161e06788d90aa115e622c84430e020fc42d4454f8986153c4434577800601b426882ab1e0d1546206800317aa134422180411dc21f24784454f805600bc696454b881a0e743cd8237032609845784517847a106e22485c683bf00bc22040cf83be129c20d88d9019d14360e285e4819f166c2ce857f0986033c5d0854b0a2e14322a5cef1051e375226ec28304be0cdc3e740cf89ba03c4286851707ee005428983d107aa2de42918323011e11ec07683fd06f6038c35484ad019e1f3a28bc28f085e34c2289c3f5044914366c68f1f09ef00ac22044dd9de210bc6b644bd8f5a1f9443a441b894e106c235c8d91db9113601788c68837129c0ef841b100e130c2358d788837129c0ef84dd1af212f422683bf0dea05740de82138426184420d44dd83be130e2bf8a20897b0f141ec8d79089a3bfc24dc02b07b5113601585991e06110620687c885f300bc18341df869e077c51b84a708822dd454d844d05f23c02226c997069e2a6c51b8a21089a10b46fb8d31047a11ae01584fa889b10b46ea44418b1a077e25381df1dfe0d3c46c8edd085e35e42df80351672201a0efc997085a37d42178d3110ea16fc4e387931ef200340ef442f805601b2216c02f082b06641f1c7950c7d0ec611e84fa85f33c0c4178edc851f00bc0364055874a) (ReplayFast.packedGroup 6 0x7143f28f9f02b9050e2c786170dea050c32682c50d4e18b2034c0d5003a048400085a300d235dc40787e5038e2664317838304da078c77d803502ce054a034c8390b4201a46bb430f8006265206ac01d0242000406a81ad8066221a06ac01311b206b476d80d51dd6112418740d5802606b476d86170b1e0d2c7768599000e221c0158d6b057e06641c4880f1faa1d2c06a8367004a09641f0809507fa023a1a5c013035a3b6c2348315869624720d6c34d0b3620943a18eeb1ad61f343858fa903590c3e40787e505490bfe4418f0c85db220c77b42d3869a16341ab8b971e2100f677a803d1df50ace22182d0839b1f947d8835d06b610c421985270a02124c20581cc84cb0f9c01882d100061f5c20887ff06a6226a034c59b00d2066425b425b8dea28a2117c4bb0ad105561e48154842b0b341c08b631449046e37a8617059a0e0415986df0e1e185c37a82ec81af0d442768b0102360b3406b800a80030074000812103530e0451281e3038a29d20b1c3e502c5067e01980bc80eb0f943d9403787d217348224001803a00042168075006e067c6f686230b662a8c3f98418806f01d40008037033f00cc311817f8712000c3cf87e702d3117c58582a482bf0f942e68168806f066403a842d0002007401b8dd307ba37bc11e872d07520e5c6f84075885a000400e80750c460d4407880170e761214271843d1e7e090203acddf00ea00dc6e84075806613ec11e8074806f066401b407587ba379201bc67d00ea00da0a9c23d1df104261ab8eda813312ec46e40099f9a1ef4295400181e200740008009141a04246f580991baa147c7b3815318f61fcc61c8c3d07ca17341c7826f193215a4249840b098e1304237415394c209b44c982af037a37da04cc01d001228341174009800200740848009006617342d34009801237b4036802b0b66147461a8c31116d018613082790502266c0e78340801323646e981531be2166430e80f10b1a3fec00380090132057c0ee8afb0c5e2664162842104c207bc030825b0c1e0fb407682150b85026630e859901e231ec206881110c61eec2848def02861bd404c415391b208146e941098002190401785330e921fcc346879b05f1026615789571451000600e8001141a10b46f0809900da37d204cc34d141a209446c8df707623752043c06d1e19000604c800101e200740438afb0c5e128415781e3021200cc03680331bae0b2c24f82ab1bf104266ef8ded1ba6182c4e38def0f323d9c0cf40878b1a0b4c0438ddf099612846e88afb055e05fc6f28adb00820f142218b5a81330074000826505fe00bc28f8fa90ede10343dd8315099606a42508afb051e0abc084810b0272026424f88410a1612441be82cb14c2345418783c702a50df639c8ef2862b0d34017840d0f76128457d828f055e3ba440a8a611e262d3c78a42ff805e10343cd82ff0a3e3ea42928f450f7612840ee8afb051e0abc76f87390442154411b86170a210bfe2ad8ef684cb09942c6808705a716340ee8afb0c5e2aa436a81ef0c1e178a132c02f00061ffc3dc84a1005e14947a2840d0f7603c476d81c707062bec16582af1df229840b38efa838f19ec1ad82ab1df106f630b8142820b0d3441240bd8b9a15f203ac261046e2252000c075000200740af80bd1a6204146b681bd0596363a0dec34d037a26b46c640bd803a02f40af81c7093e110c22480411a69071e00187ff0f7102f61a6815f1b0634bc20685250a3e1eec7a28fa9017a35ac00b81c71b0e06f44d68d84838f1b144c5859d1b1102f605e84c31b09000603a8001079600740af81c704ca0b4c6ea815f081a0c1c18a878f08860e0c0208df7047a20746fa824505fd0b4e00e815f05a50bfe2cd83150706174c1be85410d761002132c625017a0b4c6fa819b0592099411942d380061ffc44e41c7803a057c0a9c4cb0a3e000c18a8fa90ffe0e0c21a83b508be0f8445e400180ea00740af81531bd6000477381c707623c3a0e3c34d037a26b47864001800202f47864001833600020a9c075003a057c078840d0a4a147c3dd8f451f52054c20a8dd3002e071c0cf8dee838f1b144c5859d1be1067e1a6861702862ce4157859d14c237c20a9c01d02be08ba082c62502a6021c1478d8c80030004130803680eb00740af819f00ea35e477a83cb060e110c0208f0109f608dc11e8edd05922bda03ac15f0a3e3ea403a8d770e7235f404cc8eb008101d60af851f0ede041400187ff1f5210343cd878f05a60f2c3e38315076a11142238407075e14bc0cc854b073a05bc0c882d9038e01d40c98c2d05fe0a1c04c4075820a000417f828700ea1e74085821b19910b4e0af851f1f5210cc221844900823be20cfc01d02be067c6bc8ef507960c1c46c8edd0556201c27d419f8976057c28f8fa90a4a3d1420688610f76132c26284bf19c2337c0cf8edb07b63be422488670d8a19ec169835c87b701046368443055e0d741ad843114c20b4e2058493061d067e31282c904662df4371823705a63be20afc033005e268a034c34d1b0a20946c3401d894e15dc00e8069033e3a4408e8e0b1a9e00ac0af8069003a126c6db8d4f033e3a4408e8e0b00562e841e283da893700740348d4f033e3a4408e8e0b005614943a3861082bf057c73e419f80d2007408e8e0b033e353c015834f0882))))) (q (q (q (ReplayFast.packedGroup 6 0x12141a985850b3610f47448e61010b110c1368b3c8003215c2798005010a000404182ec816702cc21e42ed83ce00dc17685cb0ad6222c136819b143a0d4a176c1e7006e12141a985850b3610f41768f1686a712141a684370ffa10043e58352810b215c0418084864b12ec15a821e8107129c0028485038e161432c856d087a138412084b107de160c041841f06f5071e0028485086e191c3fe83f5038e13ac25a8582810b00dc24283671d8e172c46187e5010a16142cd843d064a3b021b3c48510ae00143118b0114de10f427180b3816609021a9c8f70a922cea1a5c6ff0a390c7e0d283910f0d0c56275864885ff371401e8db485f70ad47b442d3869a166c7fd407d802e121403e858505a501660c3835a806f0aa401b80590b9a0e8406b86b708f10bb622188ec80b3016431383a10d7e189c24280170e762ccc0b8c17b167d02be1d082ec80b3016402dc48501b5016601b80590b0a16742cd80af0676376c6eb8ddd1b623764349819b00b6117c21e8443178902be02c859d0b3600dc19d82fb0dd605c46de8dbb1b7e173413680ae82e33f343c88037033605c411e8b0f1bfd0bee6fd8db91bf217341bb405980b2187c38640d58cd611fa02cc0d507420d3424280170fa610dc32387fd0f9610045e388f70a923f1406f829f05060cb419886f9159e17842f180590fb103561d080d5074a00cc2e6807c85db173c555428b83ce1572107ca871b7100de2428017006e0bb459986270e76083c2e6828a85db07d401b420f87420bb20fac6270d7d059e0d28391041d05960f1855c815f1bf43ac4063904212aa01bc0370676018a01bc33b1b9e00dc2e7857d005a34a400782fb15f901f623f87e50c8e1ff41c183e106b60c7c2b44063817a0e8406b87be806f00dc0318daf0742035c3df87b080c7018c01b84850c4600c40b24063815e07d4732403780fa120c01b8dcf0b9e059c06d861f0b3a0d340168d2900c6162a0b3c61f090632e421e84bb088615a400183e10fce1c744a9403780fa00dc018861f0906059600187e7064a10f203ec03700fa39a46e68eaf0062059c0b28ed482cf2424227407d8b9a00dc24284ab00fa36bc410816685db00c43df40af815e0aa6008853c815f16841ab80ae854b10dc43d427185721f52135c28704e1097e197867084030aa42de41c78e7e1a0a0d6c58115e506a6213832282f714e434041538c3e233a09fc599095d0466310813e807b05ac01e4037815e372476983e9006e0f2c6b0862f009e078c2ae8ed081f7223446140bb80620b2a057c0bb0b360e8424280170e1a40cc2e984371192187c1f0838301aa1f2c200826b11ee15242218fc501be03ac12f80af05060c2c07d81191b82054c7584119823239ac11e8ed682cf036c6e541538b9e3abc1f4855d126a078c3178d5882332bbc24a87f48213103446140bb874202ec769811904d63b4c2678dc902120abc10f806b1da104666e482c7021300dc1e58afb1ac100de01b8f5d118502ee2cd80ba81ab136c30f84850b3610dc3fe80170f96100447b81491f8a037c14f80af05060c2c08c40878066132c2b4406d87c21b7201ec001010e00f400e80d5035a3c34311806d0212188c77b8015119e081478a40d582a6035c0a98087035a00f41c081e302f600b409e8d8c810f021c0b3808708aa188c36182970ac200040098351003a035439d848509d213b4513837b08860e0c54f40d58002021c1a8869901aa00f400e8d7705da071a043c0d5033606b401e8001003a06a477a82ff0242021c01583871b0606c41cc82a4835300040d6801d01aa20e40d48d82838f10bc090406d838e059c03641c780da23640d6801d1dce00f41008ef080db0074036812101ae00040e381ad007a11ac1a6801511b20d2c778406d862a071c019806c86971d0c6b6880f079620da18ac1c7035a00f400080330b9a23647788edf0c46004c24282d38e7610f4145c4bb088614942b48f4507c21c741bd41c7838e06b400e88d91dce3b6c3118485087a110c2d987e710f1071e00e803d11b23ba20d6c157035a071c0cd838710ea16cc7ea88470a3a21f41b341c7835a0d7c000803d038e1a640d8839903320e2446841c7803a00f40e38d84835b00041458839051606b40cd8001007a06c41cc8391054b234434c428b835a00741458391101e1f9443c867b088601046c3428b835206b601e8001003a3bdc0d681c7803a00f467f8d010d66203c37981cd088611240208f12835b20e46c240d5803a220c06a41a9803a220c2d1812082ef00cc63d88510fe617341f2838f04de15a42ea840b0a4e1304249846f0e321c4c2ff416987ca3e0201ec1a9007902e679e80b9207901a62e686a0807b01a401e81678c46042640783150fca05a2034c001007a01a400e8121035a019c67d8cf703320e2440783151faa1d2c3f2840d0de619b40138025054a0d64204852f093a141c0fe8bdf03ee29d201ec01d024206b4084801d00d2048401e8357069a209478781990e5a0b4a01ec80f007a1bcc6bb403d943e00f2084c069003a23640848ee680d301a40a9c01d01ab06b4090406980d2035400e81210002221c015815302ee1de4015817702ce1edc42c87b482cf088411b816682ef361c11e871482cf06641c48177101d054e2158617051610ac0208143088608dc11088710f76) (ReplayFast.packedGroup 6 0x1fc4299420587e2089208cc4690ef900de01b81191cf6397c00e85cb1d0906ce1638afa8233046401b8e6f11b20c9208cc119006d03a60748afa8363189c129845304921f3a08cc1191cba172c46c8e6a8233007454681f30362186c2c986bf1152172c08c8e12836300740f981b10366172c74b838708920d540d088ed108a090a0f9c5cb1d3906ce00e82f509c2135c31385cb0d86086c0f941b18b963a82074cb5107b218bc65b81dd010712642f3406d88a611d201bc0e9006e020c73d8e6f00da3a2421583870f063a3446c80a50dca050647f8e8a80db01b47444083806e03a404181411ce639fc00e8e9d1c1a0d3c26686e51d320e242f58db90d32354401588fb057609fc74d4141810603a44a18e07034211fc44586f303c618bc6a541198456355a041c0e9006e020c1318e6c810701b473f8a351d361afc30d82671d3101b61b881e3121501ae58b876c806f03a40358083006e07d4737403780d603a404184eb006e39b4739806d1fd5020e73e8e711d220e2c0d08a351d2a1afc450861b1d2501ae074806b1cde3a1c73d8e89070e06c41cc81a111b23a3c16b8e8d01060812035c0e9036639b473e8119051601ac74141198c4e0a2c741827310860ae408c827107fa0502139c2731a950a2e00e80711d0909ce0e38e06836703a40d98e91070e382c1158d4f102e1e6c2df89c6836703a40d98263928639ca115c02b0b5d06ce10e81b283e707cc6df421d85ea135c270821b0c4e1b0a10dc3f10a460efa102c6fd150506ce00e81b1073201ac04181b31d3a36e474d83eb051506ce1c581a1150606cc0f9c3eb03ce235a0d9cdbf0dfa36f2031c38900c505060e781be81d3398472f893300c7205c23f4021802e018c01e8153069a0d7c10280210e86366c05ec02d0179008616884450332173c26484ab05ee11fc26a888b0e8e3de413482631f6222041c289f30ed208ec10d81f30e6a2ab4298847110361dac3ba80e902b6008204fc4490151018e00b809f036617342cd8153074208641a6847f0dda3ec41d2888d0e86018c15081411acd018e4e98dcf00c634a20d9c09f0b9a04142cd8153069a11fc4a387431272358a0a0c0910ed1027e00b834d013e17343a189391ac1027e1c881a50b9a1b3c37583ad0e961f94446879110621eb45d489190cee16ac1e382d90c12072c3d48141013e00920b8c0330819054e0a98001067636dc2e68015069a15f401687431a9d055e1658eca82a7055c000834d0f6200c40168ab30e86357a07bc0330f6102a61e581b48123117c1ab408587fa070a03ec02d00c713241e58273157e08aa02dc449061d013e01589a8809b11fc1e5885c8003000400a8485009a2ccc02783f717420fec1bd404f890a01345998001002a0d341b3804d090a2ccc0d9828f000200540b8404d890a000400a804d07ee1d745d088b906f50136026807d008a000400a821d00fa0a3c000801502a60214031859b0ffa191c1f08383009e3bbc7768e6f118615740cc874b03c6009404480950ec5013e000801502a601f402d828f01263a3478c8091009d024e102832505f63a3a031c001002a054c03e828f00b6024c7778eed1cde3bac77485cb00c5024e000801502a601f4042828f00b60df41028f151e32013c2e580f6810b01f4753805b00fa0a3c76382ed1cc20214761407d851e000400a8485074201f40d98b3302e2121403e8b33000200541a6836680fb000400a83a1009a0d3403e8f8701350136000801502a612141a681451e7a199c55e829f05060cc4189830b01261d8c02683f301510d9e0a28b3a86af199c55e8297853e2ed4141428f800200540a9834d06ae0a3c46c836706ee00f414b8f8706fb3a347448e8b109a39ba1bbc34d000200547c38367051e1214311805b1d86000400a81531d8a0d5c760843d08862034730407d8066173403e4367869a000400a8f870b9a0d9a14bc001002a1214311843d14de13643e98451052e13a41bd8425083e297a1b3c28f090a2c0404d803300f90d4e0d08d50864b173452e42ed8b9a172c763428f80020fdc4624273879628241dc41df8796192a0e3c02b0af9069e0df81c1061a234c282404f809e3c6a0cdc0290af90006154800081b306841f140b381ee3b0a048c5cb010b0ad42074071908601c417a40838a8609cc383403789d60bd2000c0010c4e00dc35f808480e30abc45a4037800201c401b84851cc2189c26d8e891666110c4a08db480e30004313873b0976136c466806b006e01c46f882ff1b8a37cc6f6821f0b960242038c0010c4e1afc000862709b601ac01b809b00e23b141478f1480e3000406c8fc504c2121459984430c4e005c01b808300e20dec1c1835b0fbe1f9479488c31ede3b1a041c0370002189c26d84851666110c01e8ec1007a121401b80db101a3b0a000c03710ae000405980831ba502ce0598857033619640e3419b8166021642b81c70b0a0212059c00110ae001401b8e6f06a6166c77483671d4e066c4868eee810b15b42708005090a02ca000c00110ae13cc0028083006e37c424283530b0a166c21e8ded010a3712000c85700020bb419284a709e60d7c0ef8ea30b96071c28e865906de069a0efc4a704da15ac0e3865903be384a192c32509e639a2192c377038e19642b683251c050dde2538e6a85db13cc00280371d1a)) (q (ReplayFast.packedGroup 6 0xfac033814f00ce0d7c2be8725020d053e1638c450d7e0dc430d820703de0c642b18115097604ac3728354811b001c04688d91b7e172c1d0834f04320d7c0a78dbd146a367426686e51b76048c01b414f91b236fc2e584690e4636ec30d88ab0d7e0abc6ce84cd153902361af800704320e8401b80f9000e02341f088d903d2053c2e58ea31cd6384c2348f81071612ec0158cb71aad053e0f48013069e15f42f88e1100561d0c6aa408d800e010e7f588d903d2010c0a780a2800f001c0468db702ee229c74341779b6e05dc08e8e0b071217aa0bbcdb707d6023e1bc8e96811b001c0468177011e36c419d8e6e811f0c4c0d785cd011e0e243c241af835e099473081b9027a224402a41b984ca35340148316835f06bc30e8db50b9a0c4c35b86dd00aa36e41c08a25042a1664103831a835f36d42818dbc82ef04742bb801d1c0606bc6a3415987d6225a046c007011a36c473c8a8d00c60a54737408d800e0234189832505dd050e2348e8c81cb3a3c2818ea2811b001c04680e50b9636fc1f5809506cd04b623f84490b621b92083c5c10eaa34da072c2ef069e0f841f583bf1fd60f1425d86af0dca36e40918dba811b001c04685cb1d46258c735408d811a02560ee83d90c5e0adc41d408d811a0fac04a8e690662355204ac963061615f2046cdaf12c636f2030c0291aad001e0038061012a3a1c647808d0cae398c07280f382ee0152072c145070204b41fe82790231023673880951d0e3a54731808d00aa00cc220408d812a02347434095803a398a030c00700c23a1c10b8e96811b398c74a8e7100121fcc048826e80870d3c79e8013077e010c04640619d2e01462e580628087108c0288322800f010c003809501ca018473740e59cde17341f2835f1cee11a41958055059a0e0449781e31cba139c17d8b8a812b39bc2e683e506fa39e426486e51cea1adc36e861500aa39cc2cc869f04c607ec63a400780860254083800700c317341f286b706720152003c0131cc201845bc8281000e023c0728334811f110c22480411d15001e7308b790502046402a801307c217b42fd80071d120e1c04780e588be18c2047cad906ee25f2003c0130b32001c22f80e501e60534352862c800f166408c80130286001c16280e301e60ab431640078b1a18742cc800720022de423e848b011e0ff4352868701d606e436985e90bc60f4c30681bb07be146c0604143837a2bec7458d4d10ce1c2c408408f8b1a166480080130c5e023c14888e082332de40098381028a1ca41fe40619cc2056402a847f0de6353415f806109aa3d9c009861d15f618bc0ee82af07fa088411b811908be038c156868b0d1216643698a2c82330154391811902863a2a083c09500860c9408386b700aa0514096866508be2af41308279052e2db2140c26104f20a04170899a820f004c02183251d1e11fc26a87711f623d9c0ac8055014a0ad43798bdb179a0fe43728b6d08be111c143877704c23f0c083415988fe3f540a2812d053e0ff40e188e3055e056214fc279157a117c48e4263947a098c0e1891f058609e41a0426383da0ff413c8abd13c21a1a04ac043012a098c2e68e8d1cc211a413680090fe621b42fb836a84c70b7c1f286b700aa0d7c0a282cd070204b449783fd0976139c5f9826308be0a7c33342df9d1a040c73041d98d6e3a3208cc2f70bba3a2204ac043064a025408c8e8d07ca13245f9845f06ae021c02a411986923984136800910da046204ace8f1cd63a8c234800905c9010e0218e5d003a2a3403140438086007408e8e03012a06be00e870b17aa165c7334095803a0d3c34c8d46808706bc009804301e20e3c04a85cb056a076422f815901c9076626680f106c22fcc13083e10e7a039204ac0131cd60254502826111f2266c3798d5703b2018204ac34f0ebe1c2c34c8d56808706bc009834f05be172c04a8e03072e17743918042812b0514096809508be2af45da827906820ff41cc81be812b051409680130ebe1d343de830901ba039c1c48023012a03ac17e42df9cd6384c0a2812d05be117c55e8261176a09e44cd834107fa0e66108876285bf051409680130ebe1d343de8309157a037423e80e705bd0bf61fe876285bf0d7c1c4802705be2b640cb8e9d05fa3a82184c26104f21e2c14bc3fd14ad06be0d780131cd23a8c2e5829706120e5e22f852d04c203941c7c14f0112028c7f543099c220d3c1c5802b0d32355214bc013028a0c2448e845f01ca0a5c33341af92c606bc735438b98f61d7a17bc03305ed07a6163814506e204b40f483fc86fb39e473b83491cdd0dee30d86be86ef0aac74541699d4605a4747431b83de12ec18d828117c22fca19cc2cd07020514497812d09760ff45f982790d790cb6196833903de0b9a1b3cdbf1aae0cc473543559b76399c6a9833183ce0896014822486270f941f58db48487090c6de430f80563532121c2431b690c2e6d780291a8d06be0d788c285f7098413142f7899619ba174c7f30ffe1f9c1dd42d98c4e0a8215dc8fb01b6034c17442a187120eb47998369161a0162147c4510cfd057e1c4815e81730d4434c407f888612ec03f407386a213ac05c903d00e610ec09785728517092c5fe427388920162138c2610231098e009814515aa2af2129c4871289090e1a48dbe826b098409a4225812e) (q (ReplayFast.packedGroup 6 0x39ec00188110082110c24f84331c0e12ec04740719d0a021c73685cb044639ec1a780711a9604e409181031d05021e0ac88fa80e30d3c014853308821d24741861101710026004801d00b604140308121049e03647444061831e046a004c05b00c20cec03881e70132172c0a080fb0012166c0b28086801303cc00483e1002e0db2004c1e70336002442886c6833708946aa416588fe040c14b40f383ce352400b80f28283063c02d40999cf203ec6ab8029044a11041f08ac91d45021e33a890c80c32df447d82c704c211342b58e1280b7016c0038061003a39ec1f485cd0062021c0a08e0680b7018400e80991d1611240f388ed1d12166c02d821501f612ec6a6843300521eaa02dc121002e016a04cc061003a00c400187ff01321ee409040998132085207dc00d10ad018603080fb06523a82030c06104fe3a2c7478e6f0892066c0b281b300a9066e6a68325033509fe0748061000e09fc14f81e70b963a8422488ed1d3a166c00b837f00b60db42b28e12853f0ab414f819b1aad0ab60cd8d52853f135423f8fa90fca066c6a4833304fa15ac4868bcd04c2065c69b8937053e053c11b867b156e1fda13fc27f1d010a7e1a9890c80c3001c0308e7b00e30d34192847f0da201c2030c007053e0ab4750801717aa2f2c0308002855b001c14f80e90b9614b423f826d0e5635546a9859d002e251a14fce8101d209fe13f8d4a85330b245be408f859a31b2038c72b1a9900de00080071cbe0a6400e8e8500e23a0c30f808f1c0e00dc15a81e714a2098447384e1090e26dc37b84430d1e23b42cc85f4806f0004003829900e23a0c1d0803680e3000472f801d1d0a01c4136856a80e3000472f801d1d0a01c47364299800e000414c8e7b1212094a14cc001000e397c74182991cda09b44cc87331a950a664a58007000239ec07d8e84806f04fc01b42978e563552058c0b107290a2e3f387f3121d02be057828a852b181c0bb42918b9a172c777428f85660102145c5cb1be50a1e3f487ef1e8a3ea442d8358850300a40bd427f88262f5213dc029059509d659b8559123109c61f5866c84df0d445bd42659b4e00ac69842438ede3d9c12142638b9637a2125c6fd0b961802121cfa9021508d61c8874b0fca009401d87ac82170ad42668bdb02161e2a09ac391034a08a2085c135021503ce079836c845f00a44d44229805208a209cc8a90b2603a209bc139026e2772115c3c50f5908a604b822880b700bc02d421d805200bc69e421780560b2a103c02912c1081606b84a7024107ce1a88742822b051408a400b801639ea0ecc1870f5906ee12c829883731c2c44241af8082116422d82050435067e18189188073069444280390e9a00920c0c02b02f70e2429083d6829714ec0a541778c060eb20b4ca311e4d021e1f4808682cb190427c415984c215aa0a7c5850d7d050e16388ab0b0a265a0a0c22f0429041e0a98e86814700541fb846d02f6028a079c3e1044902e60918e7e8117166c094406b80d62762003c00b11b2022c003800b07ca0e840fa809b006617cc174408b817203cc74783131b6a39840f3800700160b5c04540f3800e002c31380f30b960a82079c00b000e0bd442180b906be086401b86271b7e0fac15d86c30932160c44983c50b1a18342f040b981720c9400382d900150236197808c8173002c10e800680a329641ff83468047025c011400b800e002c02880d70742067c02a4051800e002c2538e6f000e129c730862301ae014405c81bf1336078c13688ed0b6a3a32028c4a701ae39840288e89027e26641368e8c80a301546a6805108823a342da870b0fce04fc5c38e8881730e1c02a81dd1a9a0144385894912490146187805480170e4c00580510c5e078c003835f0e4a0c9474783130dba3a2409f808b8aba3a32028c00b00a2172c045831305dd022e00385cb05de0f841df8a59078a041c1eb4051829e36fa005c00700a20f940058e791cba022c6a4862f03c619b446b87ed1ce62dfc09f86c71ced022e1a28e5c8017001c1a880130016014405c800d0b9a001c045861f0541022e003808b00d23552045c01307ca0e841af818101360d5c0a2845f0902237c0f189d913ea022a05cc93f005a02e46ab4093806624fa028c0931cf201447374093800e0d4434c80f3064a3a3c73081410542187c1ab8e8d012601520a0c45f090e247474687ef04da2752079c00700e6174423f85cb1cd6384c6ab802b045611040f9813f1d4503960a682ce814b1074191408f89d6239a033c3510c322dec2b684d709c20a3c10d40438c82112a003c0670086001c7438c8f11b2023c74a862104fe398c54b80f2811f3a1c2e683e5011e015401980a50ad1023e1f281ff1d2e05941b8404380ce001c02188d9011d023619f82750515010e1f083eb008636da033c067000e2364192808d0c4209fc54b8055014a1b9435b8140811b2364046824301ca11fc4aa888d0285023646c8159011a0154052816914e60762046c8d9058e051449781150976146437284f10a7602347458e9f06923a820acc8d907c20f947478e8d08d21c8c745861b011a01540528bdb0a6a2024157886504e208d2046c61b152e176c3b689d904f6082c1254067800e023403383a104320d7c07c803680cf236403385cb1d460dcc25d8cb7029f355c014815880cf) (ReplayFast.packedGroup 6 0x2ae7628ebf08d201042218389165100be0b5835107ba188c1028ec3005e371434c82171ab900be017817e80ff173402bc04300fe0d2c11e8021000211fc75f80fb1aba043c6e2834b168e005c26a88691f6214743de87731d86269402b8ec7020a185c0b38ec080af357476280d1008a015c0a283570976117c08b877d0156098439740d18056042a03fc07f1d76010c0f08ec480ff010c0d0847f01a23acc75a835100fe356c34c888d1b8501fe01683cb00fe0e8c75c40d188fe3f541d6884903562bec317834b055e078c11b823d16da03441f283050c09034675f8ec301a207ca0d5c1e11aba11fc7ea8271123a052c0488dc4834305ac23f8f5d0086032475981151b86125c11187b909763af410a8054822b11fc3f28013069608dc11e8eb90342356c0ee8afb0c5e1a6415781eb0b122db4329826105d61bd417881150ec906861e5871713da110c0caceb900823af2021c04f0086018c752847f0fca06546e08327005201dc6ac41958bb22e841158eaa819f3eec45940998d32370a027c0430102013c04c80011abe000423f834b047a3b2c4da80cf1b8e043e0148326819f00044cb85d90b0a059c7644099809e0204021851d0f2214a406780631d6a019c75c404f8102010c04c811d021e161c19088891c3e013c6b1410f8102033c0d7888908fe174475c40998086026404080cf075a212408789a900c63aec6ad802b1c2e055e035814507c2303405240cf9352018c6ad80291b850266021809907ee2e8423683c5097611fc7d8843508be22cc1c184888133020402180cf1aca359c6948889118614746b187e506de026469c40cf8086055c01580291b9e367c6e688890956372c7a28099819e12ec04c4157808626a2067c4ab1ef21bf439a80570329026600b8feb078215941e284a901da11ec0674057846e135444088690dfa1cd42bd861304d6110c37380990cc5010e02b80431d4a29c42bb8d59023a060470a40438086020631783d916a2229441d404380ae010c04084a7023a3ad46af81811c35020609b8a9502f600ac0c480510b963b32021c043001a15dc0ee862f07b22d4416d8081034d010e02b8157023a010c0d7819b9112358c70f81811d71010e444819b1b96010c70f419b869e2ce402085930642167c22187010b52089c2a38a5f09ca1692021ced500863ae20abc5cb021f3af476c809588d202d41c4828680af015c538811d1c2a15dc6ac858700023aa419085bb1d59015e00080570b963b3400085771abe047470d802b0b0e0c840ab405780ae01de087809480af22240d0851300ae068c6b14057911201dc0d085c903362d1c1fb85a908862e841e285150bb2144c5bc81a30436015c767881f01da2fea0cdc0770342144c0d5859b0336068e02084170886116425185a8834304dc03b82d30342068c0d6c3f700d506ae169834f132e1d140cd41a1811e069c0e281aa80ef16144cb81a1026e01dc0c481a38b96373c09a80cb1da506262e58e2280ef068409b8585132e03c40c481a7038a01da09bc5cb1acd01de379870b0a3e1aac3c784d1047608e40b78077002e090a03bc9971b9e330c65f83cf0346005c1e6813706da0f8403b41ab8b96373c13a8ed2834316142c0834f1ffe265c0d0819b1112358a0d0c51306fe153a0cdc16b11123b3c6e58931072208a20c6c1891b3e00a469c418980560a22068c45701a2036a0c2c199071206341c241838436135c3e8417591320c446364165877e0f0426b83f080ff155403f81b482b70b34497821482b316540eb81bf038205640f5899708da176424c8b0482b306fc0e0830d03de082458f414d850a075c0df859503d60ff41238185035606dc0d68a8f160611ca0a5c51d0afa1c2c01680448283005c04540d3802a04a2065c59b06fe1d6c2b283d505a903160d0823480d70efc1e8806a813b00441288147091e02742bf85810b2208cc11882b9018a034c06582a4813b00441288147091e050404e4147952607542c0859102ea060a0a0c01104ae08040c4413987fa0d040a680a5900a02943b1412f87961c5a08ac0eb0e5d0136016804c821324bc0098115025e052c278410780222d2a07fc01109fd03ce0a2801301b903660a38bbe8173081c13240b7805a0c9a051c0ff0b550266348864e811f000405140878c2e06ea038c3370361016e0008106804305ac010403780022aca018c15b03f9008e0ad8bde801300240118db7000200da011c031001236bc011801d051e0bfa01bc0071b6500c60048dbb089236bc011801d05a20bfa011c007001236bc6d98dbf0b96008c28e8fcd006236c4081852d1b7a098430a8aed047d00c60048daf11f6186c13085c5041d008e00480231b6a36ec6df85cb0259008e0048dbf0b9e132400486e51b75002601b8007001239f47318023003a041a011c037001200c474380071cc63a5c0118e0b005e0422011ce7d0b9611fc3a5856b04c2016c738826d1d2a03ec18082451a9e039c1c1802280b739f449b83710c8a097c05b88ca8063002401b8031120e3a5a004c0070012397c038805b020a39940308e03005e0aac2fe405b80e20024733805b1cc2047446c8e031cba1124477405b8012399c0038e5f0062112418383cb00b501c600380091cbe39ac07d830b0211016e07d8d468013001c004805b00e2007473d8031003a)))) (q (q (ReplayFast.packedGroup 6 0x3ca40c881e303ba046c01e863f015d016e01481d103ba28f401a82a9001204e408d832501a6056c0f188d90232016c25d826104f23c9c1ab8a770f35025e2e68e60806b00d40ff82ec806b0aa42e680d68053289462281bf03820abc1618035005101e66e78d6705023af201ac33f03c60aa40f780350b9601e426f808100d60fc41fb80ef022a03cc1308f8d000501e617680eb148e03ca01ac14500260aa41488a71151a137c040806b03320fc41f083f7032203bc3cb80df01e62dfc22f847d04c223d477181571dc900a60e082c3037e078c6228a25055228f41fe834100120824106820b0132020401a8a71101e066438881310b9635d4014809700f217b44a741318b96377201ac2a9147a06fc5128c4503c60ff400481c105860d041068099010207c41578135006a203c098823d0fca228c2e58e010ba2164c6f485e501960f143d68dfc826b31140014131826e00d40cc823b047206443c987991ef23d9c4f981cb0f4e172c6098c0f0e6e09a43c5409985da02bc40785cd021e0264090c5cb1b15046e4ec889f12d5020e04181c0822f172c77e4115800e3a12086c3f700d6023a085c143011d021628a83f708da050c39e84f5116614fc0d48c5080f7042c03d81db0109042e0df813b038103d603d81c300a608ca078c2a90039035e0018e6081a7001c56140d186a2166460e409b81760aa42e683a100c2035c35b805480c30184154803d074239f404d8e810dca132c090813d1272352a04dc03d055239f40048b790742164c06881bd010a026c08d40d18082110c15483a1059a03d402a4061855200f4004883902a60e84194857d006600b409080611aa502ee01e80b38552001a055c5cf0d6d027e00e82c90006021e00480071cc6397c4cb8ba108da144c2ce83c5097624540d18e6680ff0864001407787822f041df402f87360f02001c075005e015c0008ea900063a9c2e680771ab2063c04f8eac80ef01d40018ea7005e015c0008ea9031e3ab403b8dc10446093c0558eb080ef000475484490b9a1674069400380ea00bc02b80011d5216744cb8dc100ee35640148003031e2f54756407780ee015e03a8ea500ae01f61a780751d4a00bc0408d5900fe155c08e807c80ff29c4031407d9d5606e470a407582d600e40218075005e063c1a6807d0aae01fc0438ec30a2e3b02043c087047a02ec20d8dc8810f0cec6e5407f805e00e42ce834d00fa40042ab804302d601d40c78015107209f403f85cd1d863b040d2818a80ff021c2ce804c80fb00e4021816b00ea00bc0c782ed00fa026403f816b00ea11240598ec71ace274c1c640b382d601d405989d302f902ce6e2827b1ab901fe03f8dca81332bec0ee8421026201743b2407d831e167400a816b00ea20e450c8ec31dae01f46b14043805e00e41a680990aae144c08e8042813300bc01c859d0102265c000818f0132222476b85cb0b3a265c0c788891b9608bc6b140999b8e3b2c13d8d5e810f02cc760407f9d86088c76b40758002054c75f40438b3a265c00b848d048a31e442f82408073010c01c80751d6600bc03f813f1d7e16346558ca90d66021c761823d0892026406880f1144a07342ba40d19aba3b0c0b582170241026657d81dd055e1d9c40a86e715f21eea043c58d0c3a1bd434f80991452021c0868a2480ff1874760807f1d7e034428b8ec281a30e1c2c9804108860d6c3ef87e31e663ea45eb84331b8a12ec0ba862d01371a8c043407f9d820f747618697051501d601c802f069e155c03a84a71d6a222403f8eb880eb00e42538081023a01d403f819b1abe06e470d407f80820c84380807f077e3fac272852280ff164c113815d0426297a03acd610302387201cc043005e00e47598a9500ea3adc09f82a31d6a222475c4075869608f475c86150b26059a01cc043005e00e4176807508fe1f941a58237047a3b0c15384fc80eb3b041a5823d1d86269430a8166807300bc1a780630b9600e42d0813f00fe222476640398b963b4c0408137070e05ec01c819e808700bc02180750b9a1acc04d80d11d6a27b422184490329034603a85cd01a1026e1e283cb1ab62bec56d810a813316345cb8b79027e1a7c0de81fb010e1f1203ac09b0cae02640b583e50b9a0e841d6847f1e663d7408a8055006601d43908537195e32cc76483c7070e154c18e8364822b173423f8f5d07ca04f41c0815b03c612ec1a5817702c60ecc11e8607005a0f1413e8a5f1ac502662c6809b0b9a0e840b58099005a00cc1a58055046e08f409e825b1ac502662e6847f1eba0f941d0816b0a6e15a41e284bb0132056c02a807500d2357a085c50f1d71026e30e83a102d6035c04d803302bd034630f834b046e08f475c80db08ae164c13786730ca102660ee862f0bca078c14a407f9dae048c7694043805e1734021847f1eba078475e84c911ba04546e140438b9a078475a83510c3e094c14e84bb1ab6125c04c402f805e010c75385cd00fe005c07d8d59079601340ec859b1d5502ae09e8e1480ff00bc752804300af0e4c753402f8086015c176802f00423b1407d8d5d002e000475f807f1d8608f422485c71d82166c2c68203031622ec430819707061c6a03fc34d0b261bd402081051ffe110c7608135034a0e446e28a410c5100be021805700fe3acc176802f1d8a3afc05582671d85) (q (ReplayFast.packedGroup 6 0x10141b4845f0a5e124459988271d4e200c0338ec3047a05cc093803f0015019e00280668183030473040299cc2283c76180291d7e03060028389141e09cc76140bf800a1472014c029000a18ac1c48e610022253402c848908be110c1e2843b018e2e72045c005011502e6002859b015d02d650780051d6602d475383890f0623fc76240b59cc200e610c8038815f035476040a98c0e143448c40a3800602660038e5e812f00144a64089800a26a203fc2770681017e22480050251012e00280a280830014244402f800a0eb2010c02f000a371c60f80891b8a025c025804100be00842248dc30e4e1c8c26a84a508fe119423088330ff20eac58a843902a901060258dcf0082110c0178dc701120b446e2404b812e37040448dc5009601fa04bc0891b8a00bc6e3809700be23644788dce812f02246e2829916fa0abc04c8dce811300140548009075a3ccc04480971b8602e405a80f91b99025e0028089015200240178dc7017e373c26a8fa909563d140578dc90e0a186c02f8449179a025a057c02f1b8e21e4224801b00bd02a6002802f1b8e12ac7a28089015e373405480f900be23cc6e440af800a02fc6e783ad1e6602bc05a8dc2817f236404440b1831a002a054c34f024602c46e480791b85027e00284aa80ff01fc0044021800a017c0178dc70892027c01080be813f00140548d288043370404f8021073e002204fc05f013e373c1a68557000a017c0178dc7089202fe06a8dc8817300146e4802f1b8e02e402f844901a902e6002847f0fca0e1c00d80891b8a2ea44e78d28816b00bc05a8dc6816316742bc40af811200140178dc708fe3ec425580af099a367c058837b00bd02c6002802f1b8e12ac224882102823722057c02f1b8e087c1578b7d00be11245e68d9f019620846e4404b800a027c02f802f1b8e13240578d2913a60f2c1dc87f50ff61d3c7d4825d171a0714025811f127610ca057c09f139e017a04fc02f11e2371a04cc02f1b8e132447f821f1b990226002847f00c6370c044859d005e371c4c1857900bd025e0658d9e811b001423f4063800a018a044cdcd011200140178dc70192370a044c34f002e3e1c0018008810f0014269407b800a16e203cc005128501b6154800880d70014126405f855200146e585b9001100d60028362805f0014017800100c6370a017c0051b8a11fc01789d3081900be002806d0b0200046e1802f00d611fc7ea80351b3e0e2448e848900b2117c006812b078a110c21d8b7700be10a4179406d800a00041508dc280d700140008dc300cf036c22f892a806b00bc6e78dc5099e00cc00081631b8500a60028028805f001400080191b8600a631182a080330aa401e8008801715f4002c02f006a00f401480050b9a01140058018806b00a400285cd008a002c01782a91a9a00ac19280d311b20d34737840d11f211041308e8d0c3a155c11f402f800a0bb4002802f00fe173446c8ea6805f001415480968017001449e85cd001600bc25080d6805f0014176800b8b9a18bc0f180fb127a0034002800b01a6045c033819903221e4c7bc81848017128401e800a8033168c0904005800a13fc0358029010e232c002c02f000a01ec035806d0052023c19686350032020401a85230fa20d0c64680fd0e0201e40e8808902a20d0409280eb018502265da82c10162070a017c00500f601ac0368029011e18d400080190b26186c2e28a8f005e00d4291407b805201ac044801900f602340a680878102021a044c0810132027c1548088813f2a540c6817a8133062404f80678552203c04c401980d6020401480670032023c043c0870132203c044809f8b96174471e40898132221c04080890056172c6c04089895a001a043c189026e060454a4019805201ac0338009003202040018887101e174410e8262803300a403581a7038a019c0048019000a0204000806d0fa212ec001880f020229d47d881e30386221c05c826105c6281421a406d87ea1eba033c005020d00662af856f000a01ac01480ed0032090423d847708061cf200cc02900d603b4008855f0ade159c002801909ea019c23b806d08a6038c5da84dc803300a403580ed0102159c0028feb0112029406e80df03da006423e8283066e0a6c3e7402f87822e9c0174079837e179c1df406b81e22364253800300d6075c043406b894e0d3c0e0828d013d00d6076847b048100a601a811d01de00a401a80af00d601e407981d1147a07140b787891e5206440f181c305860d0408082610f1e1f9407580bf0ade157c03b8403078a3fac1ae81130222110c60880dc817f00a40e88a3d006a01e407981c5015e05bc3c48f290322078c0e182c3068203ac080826109be01ac0878005017e03840a482e30fa102fe36c8573068e044406080bf04b21172087c0e301ba0b8c2b940ef8052074451e803500f203cc0e280af02de1e24794819103c6070c16183410202098400b80eb01dd03ce01481c5015e01e40b7878f03ba01ac09b85cb021e373a03cc02903ba01ac0578035033203cc06585cb00f103ce0cc81a50b963b4a077c0e308f61e82035c035015e00a40e28a3d03ba07440f484df027201ac1f880ef01e609840808002815f00d41548029001204740ee806b07ee02662e5811480b7046c108896a806b00a40e8803500b606640e289f30f12) (ReplayFast.packedGroup 6 0xcf402e8042806f00840148037099224545be8042806f0084014801d02a600d200ec01d006b00d40108029006e0f2c03a8d5a806f008401480371c2e003c0b68eb4806f004c6ad802100520f2c01a862b001e3ad404f8f4506ba110c38b8194806b003c75a802b804200a41948042801f00840148001006a00ac6ad800f00c100d600082a90132000c31380c680570124010c021009a00d470d80811abe00ac07f80891cc500d601080ff009a398c01c8eb5006e013c7548c4517b20dc40e8803503de08dc5da8936809f008407f804d00c6013c73140398042013403380391d51019e010804d00d1018e010804d146a03fc0018e6280730d7c01c404d80c6013418a806705763852033c0630102019c0578d5880cf018c15d804c80c7000401cc03901fe0262026c083009a03fc0518035046e019c068861f02f2018c0e881db0006210c160807f0391019e07f80a3009a019c000859f02f2189c00140678106129c00b804301fe028c01a80951102019c1df8feb078a12ec05a863300f20abc0434067894e01340568083002e02fc3c880ff014605bc0cb802f1092000405c860700ce0d1c1e084bb01620abc05d862700ee01c40b240bb843e3aba058c4a7002e210c0e181e30161019e04184a7002e00d404a8881078a175c1de80b503820bd415780668173129c05c83c5077a01042b68b2481730bcc1e040ad87a218341798c6e8147000404c4083809a010c2538017005e212404a8881017e1ef40e281bf0382078c157830d01060f141e880b5088602b423a80a302f210f421f8659096612ec24c80790bc618cc303860f03de0884058807180e203d2051c0ff0002189c05140b184963aba033c043047a18cc75786fd00cd02b60e28083009a018c05681788107020c1e040ad83820f5438180cc80c707042b6808309320f4454785e2809b160403186c30099020e1df8083037d021e421800280c713841498fea809b1f6c0748183016100861a780ff015a02e405d82c7013e0234031804d0042021c1938449031a010c3a1861b0b8a0c7c70e40218d1a0082031c0bb11b2005c04a888101720b1c15780ff015a021c22184490086018c26680790dce186c12a813280c7018c70b40bb81fe000c05640b981fe02b400188ab0c3602e2056c0110131015e0098d5e802f005c0148057002e00a407d83931d79015e05e8d66802f015c7668017019e359c05680bb078a00ac1e084eb1c45015e02b80b981b6010a02bc01706be033c6b383890172283c76c80571cd5005e75e8011002e000a067c06301f63af205dc08901fe39aa056c03f1721005e75e80170086095405680bb058e388a00bcebd00023b342248016817703ec6b380af8056002a027c219009d02a60098108800b02ec00240718ace01c2036c2a900a9005e75e8ecd002e3b6403680c91da501b6036801d82d6004200bccbf198602bc2338463012a02340548059003a005c4198947081614042cd882d1da6223c16e4057801600ac7118a3500ad01b673580011d9a2bb40218329005203e4001404d87ee11b45d084bb078a010404a83831f52033a008c06d168e004403680d900522d1c0068d47002a0f2c06a859b009903660368ba10bb20f1406ac0d51cc9029e1548e7c81431dfc04f407580ea273c72f40758026385c040805f81ee00a2007c00f1cbe017c04440619d4a24f403a8e5e80bf00cc0098e16803b112405a4019803200f4154801d020a166c00a805f1d15012605e8028806f000c01b8e1b11b220e4766808f1abe077c0144037828600a400981ff029e357c76680611d6a2f641e5804d006e01243a988c280d32364766806300c300a40468f5d00d2357c0d981611c3501766af88f11acd004e03081dd122e017416d862f014e014c009829b0e5d0186030812b001a03ac06c82bd0682073c02e80a108410366075806116e615341a0406185860362002c00500c1036e002812c81af00140a540d5800a0762026c0050099034e00281028197001448540c9800a0352063c005054101660028058818700142b840c1800a0ee205cc0050f0502d600281b4815f001439140a9800a1b9204ec0050785025600284d481270014252407d800a0eda03cc0050d99019e00286ca80a300147b44043800a01446b18043127200a2028c93d1cce000c021802900ce3ae40008ecb00a2387c0ff8ed709920b1c0358afb1ac5019e0288e1f03fe3b5c021802900ce3b2c1a48a351da9019e02881f51c3d01460288eb90086024c0144051808600a401980011d96132c02880fb1ac5014600287e0808703a40218ecb00ce014470f4067800a071c6b1404380ce010a007c00f04a2051a021cead008603fc03e8e6680cf03a46b180671d7201e476785451532025476a406780863ab446c809d0216399c0108005045d010e10c81590086399a028c00100a23ae2025c00505dd00a60148ebf0002019a014c067015200a40258017011502a615480d68053012c2248ec30c3600a42e28eb2809702a4224804b1d8502a600280ae8097012c5078e60809700a475980051d82005c1c881a5016a11240ec851d00960f143c889a5015102d600280b90251019e0148eb2807f00140c34029800a0e241af80291d7e03042b88449016a3b0a014c005071232ac65480290ae2147423f82ef0912110c3c88fd50a0e))) (q (ReplayFast.packedGroup 5 0x3400580f10219002e00b8015000e004c00182a9002200245a3800d0892006c1a68e6f1d16353404680bf00163f343de80c5003e259c744801d0b363ffc74782b114c2006200fc1e504d23c9a00ec01b00060aa47378007002600245a3800d1a9a3a2c6458c87011a02fc00587bd018a3a2400e819d15be006200ec0bf1f9a0aa4587801995da3a3200ac011002e001c009800305520054078801901923a2200ac00700260aa40048015003a023c5e581ac803b0aa400b80c9000e004c004801501163a2200dc00305520044004801b058e0dc40f180bf1f9a3c9c130822d0492014a00dc01b000e004c03682a90012035c00580331072353200dc8d9000e004c154810b0035005e0088001000e004c00182a90012005441c8d4f002e3a1c01683cb00820e0c1c88e9115720f8403e87f90139005e00080070026000c1548009107203c404280651ce2034c74a40078552001c025802f0712000c00b801d007e0d64283840503323ccc3a48f2906d20be4013802506ea064c22f84910a5e039c0fb8261003e008c01d8088803f00040fc8c3c803b0e2406180b2802f0e2402c800301660664223844508860e2404b808d017e010402580a108ca1d2c20687911f9a0f141f0840500de0e9c11b8027004a05bc1df80e7007600c434e8bf88027005c00e8011011a0aa473d801302e2381a00ec34f002e1a64154801b8022002200bc017055200446a54017802e006c00882a9001207a4736401b855200440578e06802f005c0008011014d005e008800100060aa400b8e85000a03c473d401780060aa46a5800900360864359812f1cf60d3c00b81e3019639fc09180db1d01006e001801f0136024c04687f9111a008400d8de9003a34b2010cf0b1afe007626480c08037000400180930ff2007c04d801d00a20abc00d8d81018202a40e9401b811a3ec400f801d04321da415a845f06ae006a00fc001003a000c1548d771df639ec01e8efd011a014439582af056a377c0548044803b086400182a901e200440048d4b1d063a14136801703c605a427b845f06ae381a00dc2a9003e0e942cf4017837e070c173805b01ca0292000c0110552001c154800906a21a6400082a91a96023402380110166000400b8003055201ec73d40178022020415480011a960aa40048001011a01cc3798e06802301ec001400f80660152001c2a900220d7c04c8003001e006c007837b004200a402a88d90156005a007c02b001e0aa473180210052023405f85f31c3602dc02b40118022008400e803700be0152008c011006900de01a8011000600d41a6800f004200a40ff82c7029e005c01b83cb0366) (q (ReplayFast.packedGroup 2 0x440008017000e004c00182a9001200340028329107200540c7800e802b354c0978ea0801f00040018005002e0aa400483a1003600546ab8d5504da11044358091001d00560008003000a005c154802d00d611042648ea2801b001c00982a90012006c41c80bd1a91002e003801300060aa40088009168e) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36699 : (runProg 6 (evenMask 217) (s36699,get4 s36699 0) p36699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h55 h57 h68 h69 h74 h75 h83 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36699 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1218 32),Z5224,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2027 u119 119),Z6078,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7171,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z336,Z3870,Z336,Z336⟩,⟨(R u75 Z1405 75),Z5378,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2228 75),Z6360,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3044,Z7536,Z3044,Z3044⟩⟩,⟨⟨Z634,Z4632,Z634,Z634⟩,⟨(R u32 Z1578 32),Z5649,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6607,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3234,Z7779,Z3234,Z3234⟩⟩,⟨⟨Z928,Z4926,Z928,Z928⟩,⟨Z1817,Z5786,Z1817,Z1817⟩,⟨(R u113 Z2508 113),Z7008,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3741,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5265,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6118 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2934 113),(R Z7421 u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z382,Z4017,Z382,Z382⟩,⟨(R u96 Z1446 96),Z5411,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z6406 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3081,Z7565,Z3081,Z3081⟩⟩,⟨⟨Z680,Z4728,Z680,Z680⟩,⟨(R u32 Z1628 32),Z5699,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),Z6710,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u4 Z999 4),Z5064,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨Z2628,Z7071,Z2628,Z2628⟩,Z3527⟩⟩,⟨⟨⟨Z261,Z3794,Z261,Z261⟩,⟨(R Z1328 u10 10),Z5305,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2135 u73 73),Z6146,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2984,Z7462,Z2984,Z2984⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4185,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u85 Z1503 85),Z5537,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2304,(R Z6446 u83 83),Z2304,Z2304⟩,⟨Z3119,(R Z7606 u83 83),Z3119,Z3119⟩⟩,⟨⟨Z748,Z4773,Z748,Z748⟩,⟨(R u96 Z1653 96),Z5731,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z6940,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3337⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5116,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5861,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2676,(R Z7096 u83 83),Z2676,Z2676⟩,Z3566⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3848,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1360,Z5345,Z1360,Z1360⟩,⟨Z2191,Z6316,Z2191,Z2191⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7493 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4408,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1534 32),Z5576,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,Z6571,Z2332,Z2332⟩,⟨(R Z3155 u117 117),Z7702,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4860,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z5764,Z1770,Z1770⟩,⟨(R u112 Z2474 112),(R Z6965 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3397⟩,⟨⟨(R u118 Z1141 118),Z5160,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1977,Z5943,Z1977,Z1977⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7138,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3699,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1232 96),Z5231,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z6092,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 Z2847 55),Z7403,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z346,Z3875,Z346,Z346⟩,⟨(R u32 Z1418 32),Z5392,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2233 75),Z6370,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3048,Z7540,Z3048,Z3048⟩⟩,⟨⟨(R Z643 u9 9),Z4673,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1582 32),Z5661,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z6628,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3259 u119 119),Z7794,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z933 u81 81),Z5001,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u34 (R u4 Z1822 4) 34),Z5801,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R u113 Z2518 113),Z7014,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1287,Z5272,Z1287,Z1287⟩,⟨(R u112 Z2076 112),Z6128,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2942,Z7437,Z2942,Z2942⟩⟩,⟨⟨(R Z405 u68 68),Z4045,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1456 96),Z5416,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z6417 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3094,(R Z7581 u83 83),Z3094,Z3094⟩⟩,⟨⟨(R Z697 u10 10),Z4740,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1638 32),Z5705,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2403 48),(R Z6888 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3320⟩,⟨⟨Z1028,Z5069,Z1028,Z1028⟩,⟨Z1879,Z5834,Z1879,Z1879⟩,⟨Z2648,Z7076,Z2648,Z2648⟩,Z3533⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3820,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u74 Z1336 74),Z5311,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u34 Z2144 34),Z6164,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2992,Z7468,Z2992,Z2992⟩⟩,⟨⟨(R u75 Z543 75),Z4233,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u85 Z1510 85),Z5550,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2312,Z6499,Z2312,Z2312⟩,⟨(R Z3126 u57 57),(R Z7612 u83 83),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u75 Z763 75),Z4779,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1657 96),Z5742,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z6948,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3352⟩,⟨⟨(R Z1116 u21 21),Z5133,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u34 Z1929 34),Z5865,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2680,(R Z7101 u83 83),Z2680,Z2680⟩,Z3577⟩⟩,⟨⟨⟨Z303,Z3855,Z303,Z303⟩,⟨Z1371,Z5359,Z1371,Z1371⟩,⟨Z2203,Z6320,Z2203,Z2203⟩,⟨Z3028,(R Z7499 u83 83),Z3028,Z3028⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4496,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1548 96),Z5586,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,Z6578,Z2338,Z2338⟩,⟨Z3165,Z7706,Z3165,Z3165⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4878,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5771,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6983,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3437⟩,⟨⟨(R Z1169 u21 21),Z5184,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u55 Z1993 55),Z6046,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7144,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3706,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1241 96),Z5247,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z6098,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2882 118),Z7409,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R Z350 u69 69),Z3879,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1425 32),Z5399,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z6374,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,Z7546,Z3052,Z3052⟩⟩,⟨⟨Z654,Z4697,Z654,Z654⟩,⟨(R u96 Z1602 96),Z5681,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z6650,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,Z7801,Z3264,Z3264⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5055,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u34 (R u4 Z1834 4) 34),Z5820,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨(R u113 Z2552 113),Z7020,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3764,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5287,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6137,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2962,Z7443,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z499 74),Z4132,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1473,Z5505,Z1473,Z1473⟩,⟨(R u112 Z2281 112),(R Z6422 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3104,(R Z7587 u83 83),Z3104,Z3104⟩⟩,⟨⟨(R u74 Z714 74),Z4751,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),Z5713,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),Z6894,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3324⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5077,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨Z1891,Z5849,Z1891,Z1891⟩,⟨Z2661,Z7084,Z2661,Z2661⟩,Z3540⟩⟩,⟨⟨⟨Z286,Z3825,Z286,Z286⟩,⟨(R u74 Z1341 74),Z5333,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2165,Z6296,Z2165,Z2165⟩,⟨Z2996,Z7476,Z2996,Z2996⟩⟩,⟨⟨(R u75 Z547 75),Z4276,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1520 32),Z5563,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2316,Z6506,Z2316,Z2316⟩,⟨Z3132,(R Z7621 u83 83),Z3132,Z3132⟩⟩,⟨⟨Z774,Z4803,Z774,Z774⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2461 48),Z6953,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3375⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5143,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u118 Z1953 118),Z5869,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2771 118),Z7119,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3615⟩⟩,⟨⟨⟨Z314,Z3860,Z314,Z314⟩,⟨(R Z1381 u11 11),Z5368,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2214 u11 11),Z6340,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3032,Z7515,Z3032,Z3032⟩⟩,⟨⟨Z618,Z4549,Z618,Z618⟩,⟨(R u96 Z1559 96),Z5614,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,Z6596,Z2342,Z2342⟩,⟨(R Z3182 u54 54),Z7712,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4902,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1799,Z5776,Z1799,Z1799⟩,⟨(R u112 Z2482 112),Z6989,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3447⟩,⟨⟨Z1201,Z5189,Z1201,Z1201⟩,⟨Z2007,Z6058,Z2007,Z2007⟩,⟨(R u55 Z2795 55),Z7150,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3719,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1254,Z5260,Z1254,Z1254⟩,⟨(R u112 Z2061 112),Z6112,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2927 113),(R Z7415 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u4 Z359 4),Z3954,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u32 Z1432 32),Z5405,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z6392,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,Z7554,Z3075,Z3075⟩⟩,⟨⟨(R Z668 u69 69),Z4708,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1606 96),Z5692,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z6668,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7815,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u4 Z992 4),Z5060,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5826,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2603 113),Z7034,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3503⟩⟩,⟨⟨⟨Z250,Z3771,Z250,Z250⟩,⟨Z1309,Z5293,Z1309,Z1309⟩,⟨Z2112,Z6141,Z2112,Z2112⟩,⟨(R (R Z2970 u50 50) u57 57),Z7458,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z503 74),Z4168,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u85 Z1497 85),Z5524,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2292,(R Z6440 u83 83),Z2292,Z2292⟩,⟨Z3109,(R Z7602 u83 83),Z3109,Z3109⟩⟩,⟨⟨Z739,Z4760,Z739,Z739⟩,⟨(R u96 Z1649 96),Z5720,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),(R Z6933 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3328⟩,⟨⟨(R u85 Z1070 85),Z5097,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1896 u33 33),Z5856,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2672,Z7089,Z2672,Z2672⟩,Z3559⟩⟩,⟨⟨⟨Z292,Z3830,Z292,Z292⟩,⟨(R u74 Z1349 74),Z5337,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2178 74),(R Z6300 u83 83),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3005,Z7487,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z557 75),Z4349,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1530 32),Z5570,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,Z6528,Z2327,Z2327⟩,⟨Z3147,(R Z7632 u83 83),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4825,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5751,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2468 48),(R Z6960 u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3388⟩,⟨⟨(R u85 Z1129 85),Z5147,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u118 Z1960 118),Z5879,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2777 118),Z7125,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3619⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3866,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u75 Z1396 75),Z5372,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2223,Z6348,Z2223,Z2223⟩,⟨Z3037,Z7521,Z3037,Z3037⟩⟩,⟨⟨Z627,Z4588,Z627,Z627⟩,⟨(R u32 Z1574 32),Z5642,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2346,Z6602,Z2346,Z2346⟩,⟨Z3207,Z7773,Z3207,Z3207⟩⟩,⟨⟨Z922,Z4910,Z922,Z922⟩,⟨Z1812,Z5781,Z1812,Z1812⟩,⟨(R u112 Z2487 112),Z7002,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3455⟩,⟨⟨(R u32 Z1210 32),Z5198,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z6071,Z2018,Z2018⟩,⟨(R u55 Z2802 55),Z7160,(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3675,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u32 Z1219 32),Z5225,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2028 u119 119),Z6079,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7398 u83 83),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z343,Z3871,Z343,Z343⟩,⟨(R Z1408 u83 83),Z5381,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2229,Z6366,Z2229,Z2229⟩,⟨Z3045,Z7537,Z3045,Z3045⟩⟩,⟨⟨Z638,Z4633,Z638,Z638⟩,⟨(R u32 Z1579 32),Z5651,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),Z6608,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3249,Z7780,Z3249,Z3249⟩⟩,⟨⟨(R Z930 u81 81),Z4932,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1818,Z5787,Z1818,Z1818⟩,⟨(R u113 Z2509 113),Z7009,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3756,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5266,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),(R Z6119 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2936 113),(R Z7422 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z400 u68 68),Z4028,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1450 96),Z5412,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z6408 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3082,Z7566,Z3082,Z3082⟩⟩,⟨⟨(R Z692 u10 10),Z4732,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1629 32),Z5700,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),Z6712,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3317⟩,⟨⟨(R u4 Z1001 4),Z5065,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1873,Z5831,Z1873,Z1873⟩,⟨Z2645,Z7073,Z2645,Z2645⟩,Z3528⟩⟩,⟨⟨⟨Z262,Z3797,Z262,Z262⟩,⟨(R Z1330 u10 10),Z5306,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨Z2985,Z7465,Z2985,Z2985⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4197,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u85 Z1506 85),Z5543,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2307,(R Z6447 u83 83),Z2307,Z2307⟩,⟨Z3120,(R Z7609 u83 83),Z3120,Z3120⟩⟩,⟨⟨(R Z749 u11 11),Z4774,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1654 96),Z5733,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z6943,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3339⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5122,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5862,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2677,(R Z7098 u83 83),Z2677,Z2677⟩,Z3569⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3849,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1362,Z5349,Z1362,Z1362⟩,⟨Z2192,Z6317,Z2192,Z2192⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7494 u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4417,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5580,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6572,Z2333,Z2333⟩,⟨(R Z3156 u117 117),Z7703,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4863,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5765,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z6968 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3432⟩,⟨⟨Z1148,Z5167,Z1148,Z1148⟩,⟨Z1978,Z6030,Z1978,Z1978⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7139,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3701,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u96 Z1235 96),Z5234,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z6094,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2866 u54 54),Z7404,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z347 u69 69),Z3876,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1419 32),Z5393,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2234 75),Z6371,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3049,Z7543,Z3049,Z3049⟩⟩,⟨⟨(R Z644 u9 9),Z4676,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1599 96),Z5668,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6632,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3260,Z7796,Z3260,Z3260⟩⟩,⟨⟨(R Z934 u81 81),Z5007,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u4 Z1828 4),Z5813,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7015,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3761,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1293,Z5276,Z1293,Z1293⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨Z2946,Z7438,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z496 74),Z4101,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1457 96),Z5417,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z6419 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3100,(R Z7582 u83 83),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z702 74),Z4743,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1642 32),Z5706,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z6890,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3321⟩,⟨⟨Z1030,Z5070,Z1030,Z1030⟩,⟨Z1880,Z5836,Z1880,Z1880⟩,⟨(R (R Z2651 u50 50) u51 51),Z7079,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3534⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3821,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1337,Z5312,Z1337,Z1337⟩,⟨(R u34 Z2150 34),Z6166,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2993,Z7471,Z2993,Z2993⟩⟩,⟨⟨(R u75 Z544 75),Z4236,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1511,Z5560,Z1511,Z1511⟩,⟨Z2313,Z6500,Z2313,Z2313⟩,⟨(R Z3127 u57 57),(R Z7615 u83 83),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z765,Z4789,Z765,Z765⟩,⟨(R u96 Z1658 96),Z5743,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),Z6950,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3357⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5137,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u34 Z1931 34),Z5866,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7104 u83 83),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3591⟩⟩,⟨⟨⟨Z308,Z3856,Z308,Z308⟩,⟨Z1373,Z5360,Z1373,Z1373⟩,⟨Z2206,Z6322,Z2206,Z2206⟩,⟨Z3029,(R Z7500 u83 83),Z3029,Z3029⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4512,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1549 96),Z5597,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,Z6580,Z2339,Z2339⟩,⟨(R Z3179 u54 54),Z7709,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z883,Z4880,Z883,Z883⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5772,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6984,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3439⟩,⟨⟨(R u85 Z1177 85),Z5185,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u55 Z1996 55),Z6048,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2789 55),Z7145,(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3708,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1242 96),Z5253,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z6099,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2891 u119 119),Z7410,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3880,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1426 32),Z5400,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z6376,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3054,Z7549,Z3054,Z3054⟩⟩,⟨⟨Z660,Z4700,Z660,Z660⟩,⟨(R u96 Z1603 96),Z5683,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z6652,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7805,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5056,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1852,Z5823,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7024,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3765,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5288,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6138,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z7453,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z500 74),Z4148,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1482,Z5513,Z1482,Z1482⟩,⟨(R u112 Z2285 112),(R Z6423 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,(R Z7597 u83 83),Z3105,Z3105⟩⟩,⟨⟨Z721,Z4752,Z721,Z721⟩,⟨(R u96 Z1646 96),Z5714,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z6895,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3325⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5083,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R Z1892 u33 33),Z5852,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2664,Z7086,Z2664,Z2664⟩,Z3542⟩⟩,⟨⟨⟨Z288,Z3827,Z288,Z288⟩,⟨Z1342,Z5334,Z1342,Z1342⟩,⟨(R u74 Z2166 74),(R Z6297 u83 83),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2997,Z7477,Z2997,Z2997⟩⟩,⟨⟨(R u75 Z548 75),Z4293,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1521 32),Z5564,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2317,Z6508,Z2317,Z2317⟩,⟨Z3135,(R Z7622 u83 83),Z3135,Z3135⟩⟩,⟨⟨Z777,Z4816,Z777,Z777⟩,⟨(R u34 Z1723 34),Z5747,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2462 48),Z6956,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3378⟩,⟨⟨(R u85 Z1126 85),Z5144,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1954,Z5870,Z1954,Z1954⟩,⟨(R u118 Z2774 118),Z7120,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3616⟩⟩,⟨⟨⟨Z316,Z3861,Z316,Z316⟩,⟨Z1382,Z5369,Z1382,Z1382⟩,⟨Z2217,Z6342,Z2217,Z2217⟩,⟨Z3033,Z7516,Z3033,Z3033⟩⟩,⟨⟨Z620,Z4572,Z620,Z620⟩,⟨(R u96 Z1560 96),Z5616,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,Z6598,Z2343,Z2343⟩,⟨(R Z3184 u54 54),Z7720,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4903,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1801,Z5778,Z1801,Z1801⟩,⟨(R u112 Z2483 112),Z6990,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3449⟩,⟨⟨(R u32 Z1203 32),Z5191,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,Z6060,Z2010,Z2010⟩,⟨(R u55 Z2796 55),Z7151,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3724,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1255,Z5262,Z1255,Z1255⟩,⟨(R u112 Z2064 112),Z6114,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2928 113),(R Z7416 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u4 Z360 4),Z3970,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u96 Z1440 96),Z5408,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z6396,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,Z7555,Z3077,Z3077⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4717,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5694,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z6672,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7817,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z993,Z5061,Z993,Z993⟩,⟨(R (R Z1868 u68 68) u98 98),Z5827,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u113 Z2604 113),Z7036,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3505⟩⟩,⟨⟨⟨Z251,Z3773,Z251,Z251⟩,⟨Z1312,Z5298,Z1312,Z1312⟩,⟨(R Z2131 u73 73),Z6142,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7459,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4169,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1499,Z5526,Z1499,Z1499⟩,⟨Z2295,(R Z6442 u83 83),Z2295,Z2295⟩,⟨Z3113,(R Z7603 u83 83),Z3113,Z3113⟩⟩,⟨⟨Z740,Z4763,Z740,Z740⟩,⟨(R u96 Z1650 96),Z5726,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z6935,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3331⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5100,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1897 u33 33),Z5857,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2673,Z7092,Z2673,Z2673⟩,Z3560⟩⟩,⟨⟨⟨Z293,Z3832,Z293,Z293⟩,⟨(R u74 Z1350 74),Z5338,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2181 74),Z6306,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3006,Z7488,Z3006,Z3006⟩⟩,⟨⟨(R u75 Z558 75),Z4389,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1531 32),Z5571,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z6530,Z2328,Z2328⟩,⟨Z3150,Z7697,Z3150,Z3150⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4848,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5752,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2471 48),(R Z6962 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3392⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5148,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u118 Z1966 118),Z5882,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2778 118),Z7126,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3620⟩⟩,⟨⟨⟨Z331,Z3867,Z331,Z331⟩,⟨(R u75 Z1398 75),Z5374,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u75 Z2224 75),(R Z6350 u83 83),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3041,Z7531,Z3041,Z3041⟩⟩,⟨⟨Z628,Z4601,Z628,Z628⟩,⟨(R u32 Z1575 32),Z5644,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,Z6603,Z2347,Z2347⟩,⟨Z3211,Z7774,Z3211,Z3211⟩⟩,⟨⟨Z924,Z4916,Z924,Z924⟩,⟨Z1813,Z5782,Z1813,Z1813⟩,⟨(R u49 Z2501 49),Z7003,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3456⟩,⟨⟨(R u32 Z1212 32),Z5203,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,Z6074,Z2021,Z2021⟩,⟨(R u55 Z2803 55),Z7161,(R u55 Z2803 55),(R u55 Z2803 55)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1221 32),Z5227,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),Z6080,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7400,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z344,Z3873,Z344,Z344⟩,⟨Z1413,Z5387,Z1413,Z1413⟩,⟨(R u75 Z2230 75),Z6368,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3046,Z7538,Z3046,Z3046⟩⟩,⟨⟨(R Z640 u9 9),Z4645,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1580 32),Z5652,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z6620,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3250,Z7781,Z3250,Z3250⟩⟩,⟨⟨(R Z931 u81 81),Z4947,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 Z1820 34),Z5788,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2512 113),Z7010,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3758,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨Z1281,Z5267,Z1281,Z1281⟩,⟨(R u112 Z2073 112),(R Z6120 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2937 113),Z7435,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z403,Z4029,Z403,Z403⟩,⟨(R u96 Z1451 96),Z5413,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z6414 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3087,(R Z7579 u83 83),Z3087,Z3087⟩⟩,⟨⟨(R Z693 u10 10),Z4733,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1632 32),Z5702,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),Z6886,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3318⟩,⟨⟨(R u4 Z1005 4),Z5067,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1874,Z5832,Z1874,Z1874⟩,⟨Z2646,Z7074,Z2646,Z2646⟩,Z3530⟩⟩,⟨⟨⟨Z263,Z3799,Z263,Z263⟩,⟨(R Z1333 u10 10),Z5308,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u34 Z2138 34),Z6160,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2986,Z7466,Z2986,Z2986⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4212,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u85 Z1507 85),Z5547,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2308,(R Z6448 u83 83),Z2308,Z2308⟩,⟨Z3121,(R Z7610 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z761 75),Z4776,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1655 96),Z5738,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z6944,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3341⟩,⟨⟨Z1095,Z5127,Z1095,Z1095⟩,⟨Z1924,Z5863,Z1924,Z1924⟩,⟨Z2678,(R Z7099 u83 83),Z2678,Z2678⟩,Z3574⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3852,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1364,Z5353,Z1364,Z1364⟩,⟨Z2200,Z6318,Z2200,Z2200⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7495 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4449,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5581,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,Z6574,Z2335,Z2335⟩,⟨(R Z3157 u117 117),Z7704,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4867,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5767,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2476 112),(R Z6969 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3433⟩,⟨⟨(R u55 Z1166 55),Z5173,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u55 Z1989 55),Z6032,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7142,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3703,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 Z1236 96),Z5236,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z6096,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2878 118),Z7405,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z348 u69 69),Z3877,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1420 32),Z5394,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2235 75),Z6372,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3050,Z7544,Z3050,Z3050⟩⟩,⟨⟨Z647,Z4688,Z647,Z647⟩,⟨(R u96 Z1600 96),Z5669,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z6644,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3261 u119 119),Z7797,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z941,Z5020,Z941,Z941⟩,⟨(R u34 (R u4 Z1831 4) 34),Z5815,(R u34 (R u4 Z1831 4) 34),(R u34 (R u4 Z1831 4) 34)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7016,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3762,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5280,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2084,Z6135,Z2084,Z2084⟩,⟨Z2958,Z7441,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z497 74),Z4104,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1458 96),Z5459,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R Z6420 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3101,(R Z7585 u83 83),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z703 74),Z4746,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1643 96),Z5707,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z6892,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3322⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5071,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1881,Z5837,Z1881,Z1881⟩,⟨(R (R Z2652 u50 50) u51 51),Z7080,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3536⟩⟩,⟨⟨⟨Z284,Z3822,Z284,Z284⟩,⟨Z1338,Z5330,Z1338,Z1338⟩,⟨(R u34 Z2153 34),Z6168,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2994,Z7472,Z2994,Z2994⟩⟩,⟨⟨(R u75 Z545 75),Z4237,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u85 Z1512 85),Z5561,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2314,Z6502,Z2314,Z2314⟩,⟨(R Z3130 u57 57),(R Z7617 u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u75 Z767 75),Z4794,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5744,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2456 48),Z6951,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3359⟩,⟨⟨(R u85 Z1122 85),Z5138,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u34 Z1937 34),Z5867,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z7105 u83 83),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3613⟩⟩,⟨⟨⟨Z309,Z3857,Z309,Z309⟩,⟨Z1375,Z5362,Z1375,Z1375⟩,⟨(R Z2211 u11 11),Z6324,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3030,Z7513,Z3030,Z3030⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4533,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1556 96),Z5603,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,Z6592,Z2340,Z2340⟩,⟨(R Z3180 u54 54),Z7710,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z905 u50 50),Z4882,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1796,Z5773,Z1796,Z1796⟩,⟨(R u112 Z2480 112),Z6985,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3445⟩,⟨⟨(R u85 Z1188 85),Z5186,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 Z1997 55),(R Z6050 u83 83),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2790 55),Z7146,(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1245 96),Z5258,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z6100,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2921 113),(R Z7412 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨(R u32 Z1430 32),Z5401,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z6380,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3060,Z7550,Z3060,Z3060⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4701,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z5684,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z6663,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7806,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5057,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1865 u98 98),Z5824,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7025,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3500⟩⟩,⟨⟨⟨Z247,Z3767,Z247,Z247⟩,⟨(R (R Z1306 u73 73) u81 81),Z5289,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6139,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7454,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4152,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1485,Z5514,Z1485,Z1485⟩,⟨(R u112 Z2286 112),(R Z6424 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3107,(R Z7598 u83 83),Z3107,Z3107⟩⟩,⟨⟨Z724,Z4757,Z724,Z724⟩,⟨(R u96 Z1647 96),Z5715,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),Z6898,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3326⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5091,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R Z1893 u33 33),Z5854,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2670,Z7087,Z2670,Z2670⟩,Z3553⟩⟩,⟨⟨⟨Z289,Z3828,Z289,Z289⟩,⟨(R u74 Z1343 74),Z5335,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2169 74),(R Z6298 u83 83),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2998,Z7478,Z2998,Z2998⟩⟩,⟨⟨(R u75 Z555 75),Z4308,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u32 Z1522 32),Z5565,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,Z6512,Z2319,Z2319⟩,⟨Z3138,(R Z7630 u83 83),Z3138,Z3138⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4818,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5748,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u48 Z2465 48),Z6957,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3384⟩,⟨⟨(R u85 Z1127 85),Z5145,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u118 Z1958 118),Z5871,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2775 118),Z7121,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3617⟩⟩,⟨⟨⟨Z320,Z3863,Z320,Z320⟩,⟨(R u75 Z1389 75),Z5370,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2218,Z6344,Z2218,Z2218⟩,⟨Z3034,Z7519,Z3034,Z3034⟩⟩,⟨⟨Z621,Z4577,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5624,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,Z6600,Z2344,Z2344⟩,⟨(R u118 Z3189 118),Z7769,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z920,Z4904,Z920,Z920⟩,⟨Z1808,Z5779,Z1808,Z1808⟩,⟨(R u112 Z2484 112),Z6991,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3452⟩,⟨⟨(R u32 Z1206 32),Z5192,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2014,Z6066,Z2014,Z2014⟩,⟨(R u55 Z2797 55),Z7152,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3733,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R Z1275 u9 9),Z5263,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2065 112),Z6116,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),(R Z7417 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u4 Z372 4),Z3981,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u96 Z1444 96),Z5409,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z6398,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,Z7556,Z3078,Z3078⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4720,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),Z5697,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z6704,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7820,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u4 Z995 4),Z5062,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R Z1869 u68 68),Z5828,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2615 113),Z7068,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3506⟩⟩,⟨⟨⟨Z256,Z3774,Z256,Z256⟩,⟨Z1316,Z5303,Z1316,Z1316⟩,⟨(R Z2133 u73 73),Z6143,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2979,Z7460,Z2979,Z2979⟩⟩,⟨⟨(R u74 Z505 74),Z4172,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u85 Z1500 85),Z5529,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2301,(R Z6444 u83 83),Z2301,Z2301⟩,⟨Z3114,(R Z7604 u83 83),Z3114,Z3114⟩⟩,⟨⟨(R Z746 u11 11),Z4767,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1651 96),Z5727,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z6937,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3333⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5110,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1899,Z5859,Z1899,Z1899⟩,⟨Z2674,Z7093,Z2674,Z2674⟩,Z3561⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3842,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u74 Z1353 74),Z5339,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2183 u98 98),Z6308,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3009,(R Z7490 u83 83),Z3009,Z3009⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4401,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5573,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6532,Z2329,Z2329⟩,⟨(R Z3152 u117 117),Z7698,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4854,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5758,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2472 112),(R Z6963 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3393⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5152,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u118 Z1970 118),Z5930,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2779 118),Z7127,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3632⟩⟩,⟨⟨⟨Z332,Z3868,Z332,Z332⟩,⟨Z1399,Z5376,Z1399,Z1399⟩,⟨(R u75 Z2225 75),(R Z6352 u83 83),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3042,Z7532,Z3042,Z3042⟩⟩,⟨⟨Z632,Z4617,Z632,Z632⟩,⟨(R u32 Z1576 32),Z5646,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,Z6604,Z2348,Z2348⟩,⟨(R u55 Z3222 55),Z7775,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z926,Z4920,Z926,Z926⟩,⟨Z1814,Z5784,Z1814,Z1814⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7006,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3458⟩,⟨⟨(R u32 Z1215 32),Z5211,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u119 119),Z6076,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2807 55),Z7162,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1229 96),Z5230,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z6089,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,Z7402,Z2840,Z2840⟩⟩,⟨⟨Z345,Z3874,Z345,Z345⟩,⟨(R u32 Z1414 32),Z5388,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2231 75),Z6369,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3047,Z7539,Z3047,Z3047⟩⟩,⟨⟨(R Z641 u9 9),Z4669,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1581 32),Z5658,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z6624,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3258 u119 119),Z7784,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z932 u81 81),Z4971,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u34 Z1821 34),Z5791,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2513 113),Z7013,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3759,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨Z1284,Z5269,Z1284,Z1284⟩,⟨(R u112 Z2074 112),Z6126,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2939 113),Z7436,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z404 u68 68),Z4044,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1452 96),Z5414,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z6416 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3093,(R Z7580 u83 83),Z3093,Z3093⟩⟩,⟨⟨(R Z694 u10 10),Z4734,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1636 32),Z5704,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z6887,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3319⟩,⟨⟨Z1011,Z5068,Z1011,Z1011⟩,⟨Z1875,Z5833,Z1875,Z1875⟩,⟨Z2647,Z7075,Z2647,Z2647⟩,Z3531⟩⟩,⟨⟨⟨Z267,Z3800,Z267,Z267⟩,⟨Z1335,Z5309,Z1335,Z1335⟩,⟨(R u34 Z2141 34),Z6162,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2988,Z7467,Z2988,Z2988⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4221,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u85 Z1509 85),Z5548,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2310,Z6498,Z2310,Z2310⟩,⟨Z3125,(R Z7611 u83 83),Z3125,Z3125⟩⟩,⟨⟨(R u75 Z762 75),Z4778,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1656 96),Z5741,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),(R Z6946 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3351⟩,⟨⟨Z1107,Z5132,Z1107,Z1107⟩,⟨(R u34 Z1925 34),Z5864,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2679,(R Z7100 u83 83),Z2679,Z2679⟩,Z3575⟩⟩,⟨⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1369,Z5358,Z1369,Z1369⟩,⟨Z2201,Z6319,Z2201,Z2201⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7498 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4493,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5585,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2337,Z6576,Z2337,Z2337⟩,⟨Z3158,Z7705,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4877,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5770,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z6970 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3434⟩,⟨⟨(R u55 Z1167 55),Z5183,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7143,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1238 96),Z5242,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z6097,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2879 118),Z7408,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z349 u69 69),Z3878,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1424 32),Z5396,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2236,Z6373,Z2236,Z2236⟩,⟨Z3051,Z7545,Z3051,Z3051⟩⟩,⟨⟨Z648,Z4693,Z648,Z648⟩,⟨(R u96 Z1601 96),Z5671,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z6648,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3262 u119 119),Z7800,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z958 u51 51),Z5053,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u34 (R u4 Z1833 4) 34),Z5816,(R u34 (R u4 Z1833 4) 34),(R u34 (R u4 Z1833 4) 34)⟩,⟨(R u113 Z2550 113),Z7019,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3763,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1302 u81 81),Z5286,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6136,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2959,Z7442,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z498 74),Z4124,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1466,Z5464,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z6421 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3103,(R Z7586 u83 83),Z3103,Z3103⟩⟩,⟨⟨(R u74 Z704 74),Z4750,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1644 96),Z5712,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),Z6893,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3323⟩,⟨⟨(R Z1037 u83 83),Z5072,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1885,Z5847,Z1885,Z1885⟩,⟨Z2659,(R Z7082 u83 83),Z2659,Z2659⟩,Z3539⟩⟩,⟨⟨⟨Z285,Z3823,Z285,Z285⟩,⟨Z1340,Z5332,Z1340,Z1340⟩,⟨(R Z2159 u10 10),Z6294,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2995,Z7473,Z2995,Z2995⟩⟩,⟨⟨(R u75 Z546 75),Z4249,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1515,Z5562,Z1515,Z1515⟩,⟨Z2315,Z6504,Z2315,Z2315⟩,⟨(R Z3131 u57 57),(R Z7620 u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u75 Z768 75),Z4795,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2457 48),Z6952,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3372⟩,⟨⟨(R u85 Z1124 85),Z5139,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1948 u54 54),Z5868,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2698 49),(R Z7106 u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3614⟩⟩,⟨⟨⟨Z310,Z3859,Z310,Z310⟩,⟨Z1378,Z5363,Z1378,Z1378⟩,⟨(R Z2212 u11 11),Z6328,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3031,Z7514,Z3031,Z3031⟩⟩,⟨⟨(R u75 Z601 75),Z4536,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1558 96),Z5610,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6594,Z2341,Z2341⟩,⟨Z3181,Z7711,Z3181,Z3181⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4900,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1797,Z5775,Z1797,Z1797⟩,⟨(R u112 Z2481 112),Z6986,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3446⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5188,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2004,(R Z6052 u83 83),Z2004,Z2004⟩,⟨(R u55 Z2791 55),Z7149,(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3716,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1247 96),Z5259,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z6110,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2924 113),(R Z7414 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u4 Z354 4),Z3886,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u32 Z1431 32),Z5404,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),Z6390,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3061,Z7551,Z3061,Z3061⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4705,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z5686,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z6664,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7807,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z989,Z5058,Z989,Z989⟩,⟨(R (R Z1866 u68 68) u98 98),Z5825,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u113 Z2557 113),Z7026,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3501⟩⟩,⟨⟨⟨Z249,Z3769,Z249,Z249⟩,⟨Z1307,Z5291,Z1307,Z1307⟩,⟨Z2110,Z6140,Z2110,Z2110⟩,⟨(R (R Z2968 u50 50) u57 57),Z7455,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4164,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1487 u21 21),Z5520,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2287 112),(R Z6428 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3108,(R Z7599 u83 83),Z3108,Z3108⟩⟩,⟨⟨Z738,Z4758,Z738,Z738⟩,⟨(R u96 Z1648 96),Z5716,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z6932,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3327⟩,⟨⟨(R Z1041 u68 68),Z5092,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1894 u33 33),Z5855,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2671,Z7088,Z2671,Z2671⟩,Z3555⟩⟩,⟨⟨⟨Z291,Z3829,Z291,Z291⟩,⟨(R u74 Z1347 74),Z5336,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2172 74),(R Z6299 u83 83),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2999,Z7486,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z556 75),Z4348,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1523 32),Z5569,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,Z6524,Z2326,Z2326⟩,⟨Z3141,(R Z7631 u83 83),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4822,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5750,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u48 Z2466 48),Z6958,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3385⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5146,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1959,Z5872,Z1959,Z1959⟩,⟨(R u118 Z2776 118),Z7122,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3618⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3864,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1390,Z5371,Z1390,Z1390⟩,⟨(R u75 Z2219 75),Z6346,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3035,Z7520,Z3035,Z3035⟩⟩,⟨⟨Z622,Z4584,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5635,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,Z6601,Z2345,Z2345⟩,⟨Z3190,Z7770,Z3190,Z3190⟩⟩,⟨⟨Z921,Z4905,Z921,Z921⟩,⟨Z1810,Z5780,Z1810,Z1810⟩,⟨(R u112 Z2485 112),Z7001,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3454⟩,⟨⟨(R u32 Z1209 32),Z5197,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨(R u55 Z2801 55),Z7155,(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3735,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5264,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6117 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),(R Z7420 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z377,Z3993,Z377,Z377⟩,⟨(R u96 Z1445 96),Z5410,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z6400,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,Z7564,Z3080,Z3080⟩⟩,⟨⟨Z671,Z4725,Z671,Z671⟩,⟨(R u32 Z1627 32),Z5698,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),Z6708,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7821,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u4 Z997 4),Z5063,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5829,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R (R Z2626 u83 83) u119 119),(R Z7069 u83 83),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,Z3510⟩⟩,⟨⟨⟨Z257,Z3793,Z257,Z257⟩,⟨Z1325,Z5304,Z1325,Z1325⟩,⟨(R Z2134 u73 73),Z6144,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2982,Z7461,Z2982,Z2982⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4184,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u85 Z1501 85),Z5534,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2302,(R Z6445 u83 83),Z2302,Z2302⟩,⟨Z3115,(R Z7605 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R Z747 u11 11),Z4768,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1652 96),Z5730,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z6939,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3335⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5114,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5860,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2675,Z7094,Z2675,Z2675⟩,Z3564⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3847,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1355,Z5343,Z1355,Z1355⟩,⟨Z2189,Z6314,Z2189,Z2189⟩,⟨Z3018,(R Z7492 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4405,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5574,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,Z6569,Z2330,Z2330⟩,⟨(R Z3153 u117 117),Z7699,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4859,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z5760,Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R Z6964 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3395⟩,⟨⟨(R u118 Z1140 118),Z5156,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1972 u98 98),Z5942,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 Z2780 118),Z7137,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3633⟩⟩,⟨⟨⟨Z333,Z3869,Z333,Z333⟩,⟨(R u75 Z1402 75),Z5377,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2226,Z6358,Z2226,Z2226⟩,⟨Z3043,Z7533,Z3043,Z3043⟩⟩,⟨⟨Z633,Z4629,Z633,Z633⟩,⟨(R u32 Z1577 32),Z5647,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z6605,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u55 Z3228 55),Z7776,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z927,Z4921,Z927,Z927⟩,⟨Z1815,Z5785,Z1815,Z1815⟩,⟨(R u113 Z2506 113),Z7007,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3460⟩,⟨⟨(R u32 Z1216 32),Z5217,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,Z6077,Z2025,Z2025⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7170,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36699 ok36699)
