import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38587 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 10846928735012546469894) (lf 918841538850160698) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1663171) (lf 141303082745889) (lf 1663171) (lf 1663171)) (node (lf 68726792233005) (lf 801718803695550478) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 3449251) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703085) (lf 1144052854756982908) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082829) (lf 11006148641) (lf 114912724082829) (lf 114912724082829)) (node (lf 69827109511223) (lf 7748380193164053757978) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14228553880) (lf 963877532842246168) (lf 14228553880) (lf 14228553880)) (node (lf 105015642841239) (lf 6198817663272125448220) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470319301) (lf 6567671468958578475016) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067180221) (lf 129753513033766) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 981886983818403978) (lf 1134999476013858856) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8389107771) (lf 7600896314765679738910) (lf 8389107771) (lf 8389107771)) (node (lf 137453652033690) (lf 9076437672385918910476) (lf 137453652033690) (lf 137453652033690)) (node (lf 3424537) (lf 882803388197666866) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335497) (lf 963880284506996808) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 1125988426656464904) (lf 5302198343) (lf 5302198343)) (node (lf 16175161519) (lf 738672806958759958) (lf 16175161519) (lf 16175161519))) (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 6346391609265000529936) (lf 32439284441139) (lf 32439284441139)) (node (lf 43435743043599) (lf 909818394999078950) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445950812216) (lf 7748515301152875118618) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100615985504407) (lf 900827138327379996) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 7379472334386467536924) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 7231799291609604079624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153061709118619838) (lf 1098969576328708134) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 34636696870935) (lf 1135001675037114412) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091037) (lf 8043735266125826129950) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 747674508655378444) (lf 6376087583) (lf 6376087583)) (node (lf 3440927) (lf 7748542345840383574084) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869320014209030) (lf 3178841) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421238059478307602444) (lf 954876381639639118) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270277) (lf 1157554856002420748) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200477232) (lf 115458787917846) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 927837191354318991) (lf 810737552788455440) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622771) (lf 7600959357463881646096) (lf 12416622771) (lf 12416622771)) (node (lf 7583965257) (lf 17248632906) (lf 7583965257) (lf 7583965257)) (node (lf 68727731871803) (lf 107763145932836) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14563877015) (lf 810737553727979550) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 9150422815860589019164) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 747672309632122888) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 115460666966066) (lf 3293443) (lf 3293443))) (node (node (lf 855771900802187414) (lf 837768497676632116) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17114325179) (lf 7896134299634698403884) (lf 17114325179) (lf 17114325179)) (node (lf 2105561) (lf 9076599801972504543244) (lf 2105561) (lf 2105561)) (node (lf 3359023) (lf 9076897073632771997770) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 1360121175480778766) (lf 1080981569252753494) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8634058123378647646346) (lf 10067386390) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1675407239156768852) (lf 1062931982679851030) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 114910844559503) (lf 734172511369134104) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508519) (lf 6862900447727854010392) (lf 65424767508519) (lf 65424767508519)) (node (lf 1522266157846528083) (lf 1126007669787672644) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372081034554964132026) (lf 1107975676206039076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404369013426501156891) (lf 1134996726899245086) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001394393267) (lf 9371927859933582409756) (lf 138001394393267) (lf 138001394393267)) (node (lf 9150562459341049888920) (lf 9002812823478508863496) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3326221) (lf 16509747270) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 900819991971561526) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564857) (lf 8043735281518988918842) (lf 1564857) (lf 1564857)) (node (lf 16711753897) (lf 675618014128947214) (lf 16711753897) (lf 16711753897)) (lf 3350935)))) (node (node (node (node (lf 13020446858) (lf 3162443) (lf 13020446858) (lf 13020446858)) (node (lf 100066833784994) (lf 963872585778118714) (lf 100066833784994) (lf 100066833784994)) (node (lf 42336097181701) (lf 738678858701897736) (lf 42336097181701) (lf 42336097181701)) (node (lf 1639378441399271468) (lf 1062927584633339918) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 95118293082253) (lf 3162491) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702701) (lf 6641512492847125954576) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323589) (lf 141298250596388) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800631) (lf 107762474844186) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238650343447) (lf 1116982327987077144) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 6862900449926877265948) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443449557) (lf 5682236760618164142088) (lf 16443449557) (lf 16443449557)) (node (lf 1153060609606910140) (lf 7231925408891845099558) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51129237069837) (lf 819749701120606252) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094009373) (lf 8855274911780210950174) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 6125057699778824273932) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 9224254840246463135794) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 4765048839) (lf 4765048839)) (node (lf 11879653541) (lf 1135017068199903304) (lf 11879653541) (lf 11879653541)) (node (lf 5839118407) (lf 1157509776025010188) (lf 5839118407) (lf 5839118407)) (node (lf 17114685615) (lf 9224110709665224228886) (lf 17114685615) (lf 17114685615))) (node (node (lf 9961593105863934074886) (lf 3408255) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 102816619602099) (lf 7895918111459421437968) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448523) (lf 1125991177113255974) (lf 14027448523) (lf 14027448523)) (node (lf 136905775554777) (lf 945840589646643226) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100066162573463) (lf 954852741669879836) (lf 100066162573463) (lf 100066162573463)) (node (lf 3825639465) (lf 6862972507520915324956) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 9076473698983914684424) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056889) (lf 8707773021182350671910) (lf 1056889) (lf 1056889))) (node (node (lf 34636696838159) (lf 837765199141748782) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341807) (lf 9298140884738121613342) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 9076545758776975998988) (lf 8523604047) (lf 8523604047)) (node (lf 3178789) (lf 9224480030123436720196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261177481) (lf 3408225) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 1080977171206242382) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270217) (lf 747686058359308302) (lf 14564270217) (lf 14564270217)) (node (lf 16175177905) (lf 137449020801046) (lf 16175177905) (lf 16175177905))) (node (node (lf 44531361882121) (lf 918823943845543952) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460787) (lf 7896134284241535614992) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448521) (lf 15839010924) (lf 14027448521) (lf 14027448521)) (node (lf 1702428837122097210) (lf 129753378816036) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12416393353) (lf 878304192522305566) (lf 12416393353) (lf 12416393353)) (node (lf 9150418326558640242840) (lf 7600977378459460927516) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 97865662087176) (lf 8120901657) (lf 8120901657)) (node (lf 3416479) (lf 137450899849266) (lf 3416479) (lf 3416479))) (node (node (lf 270367) (lf 918841538447507508) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 9372026947921477763116) (lf 12819226783) (lf 12819226783)) (node (lf 140751985574048) (lf 9076680866765797359628) (lf 140751985574048) (lf 140751985574048)) (lf 3195187))) (node (node (node (lf 42332338626565) (lf 3482023) (lf 42332338626565) (lf 42332338626565)) (node (lf 105015105872015) (lf 1144031964036055126) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132458688581) (lf 1125988427595989014) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028053) (lf 9076707893861119770646) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114910844559497) (lf 756694357796782104) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633258007) (lf 8043492068447412797464) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 137449758998598) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084845) (lf 9002920925262728740900) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 102815008792731) (lf 810740302842593320) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610971) (lf 7527046288075924013086) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626341195803) (lf 7453367386077380771848) (lf 67626341195803) (lf 67626341195803)) (node (lf 3375377) (lf 134153975529546) (lf 3375377) (lf 3375377))) (node (node (lf 1315079681179164676) (lf 954863187500105782) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1548473) (lf 9298140900131284402234) (lf 1548473) (lf 1548473)) (node (lf 16644636840) (lf 7231862345302922264590) (lf 16644636840) (lf 16644636840)) (lf 3473729)))) (node (node (node (node (lf 2483134469) (lf 3293515) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 1116994973108994106) (lf 31338833158153) (lf 31338833158153)) (node (lf 1459212463588810756) (lf 801729253485199368) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 132507057627309) (lf 9003074035555431710734) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 774704907479523466) (lf 3277179) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879686313) (lf 5829873768000938803216) (lf 11879686313) (lf 11879686313)) (node (lf 1062963875027697860) (lf 11140382753) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140204444672183) (lf 129752707727386) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836371463) (lf 756694358065217564) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968320663) (lf 7895918118056491204636) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 7231763262812585050120) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093889002893577470014) (lf 9076599816266155704358) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 10478164998020239958028) (lf 918841537910636588) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107373) (lf 7600959365160463040542) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 7453223273088327909388) (lf 8389369941) (lf 8389369941)) (node (lf 3293467) (lf 8707809056576439468082) (lf 3293467) (lf 3293467)))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653513) (lf 963882481382768716) (lf 11879653513) (lf 11879653513)) (node (lf 12027664488512367419398) (lf 10805673996) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139654084772014) (lf 747680006213517334) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (node (lf 102266796662946) (lf 7600833256674315042832) (lf 102266796662946) (lf 102266796662946)) (node (lf 114363102478478) (lf 13153894433) (lf 114363102478478) (lf 114363102478478)) (node (lf 16712114393) (lf 6567788577942053109796) (lf 16712114393) (lf 16712114393))) (node (node (lf 117659959279767) (lf 981891931620196380) (lf 117659959279767) (lf 117659959279767)) (node (lf 8120639529) (lf 7896017197248293535772) (lf 8120639529) (lf 8120639529)) (node (lf 135254427492502) (lf 90169080578056) (lf 135254427492502) (lf 135254427492502)) (node (lf 2105593) (lf 8707809049979369701414) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550798350) (lf 954858789453594670) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 7527055302971760164908) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 111060070252556) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 1126010965704917062) (lf 3309861) (lf 3309861)))) (node (node (node (lf 109962438246537) (lf 3514795) (lf 109962438246537) (lf 109962438246537)) (node (lf 846773498580074636) (lf 963886879429279828) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486237360290627659) (lf 88520216068110) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175177937) (lf 8707664925995200561174) (lf 16175177937) (lf 16175177937))) (node (node (lf 82209907429036952849072140) (lf 963877532305375248) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622757) (lf 7379400274593406222360) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 17248993398) (lf 16174948557) (lf 16174948557)) (node (lf 140204713140411) (lf 7231925407792333471780) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 7969822190145161576584) (lf 954852741804097566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638576115739) (lf 9371864809538799108124) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 115457848393736) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 129755526299716) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 963869287243235380) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 9371783754641110941742) (lf 516153) (lf 516153)) (node (lf 15705063586) (lf 1125976880844423180) (lf 15705063586) (lf 15705063586)) (lf 3326259))) (node (node (node (lf 24740957888517) (lf 3228021) (lf 24740957888517) (lf 24740957888517)) (node (lf 855780697969049742) (lf 1117012565295038554) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 59928551710733) (lf 1157536165243994138) (lf 59928551710733) (lf 59928551710733)) (node (lf 138555110105300) (lf 90170288537626) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 7674638256168252833928) (lf 819744752580083736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407757334) (lf 7895981166252251250712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119861130453186) (lf 1157559260491448428) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727329366077) (lf 9224317882944665042980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 120409073885339) (lf 918826693899681832) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150620029082) (lf 7379481342685233922078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072629275) (lf 1098953083654291464) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490065) (lf 134154512400466) (lf 3490065) (lf 3490065))) (node (node (lf 94569275629730) (lf 981891933365026870) (lf 94569275629730) (lf 94569275629730)) (node (lf 1515697) (lf 9298113888429124780108) (lf 1515697) (lf 1515697)) (node (lf 15906726091) (lf 107761669537806) (lf 15906726091) (lf 15906726091)) (lf 3178821)))) (node (node (node (node (lf 1543577607) (lf 3490125) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 918844288233209928) (lf 92919941079177) (lf 92919941079177)) (node (lf 112163609419970) (lf 945844441561317384) (lf 112163609419970) (lf 112163609419970)) (node (lf 1080994218401956012) (lf 6567734527049943171094) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 918828892453732493) (lf 3391869) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686377) (lf 7600761199080276983824) (lf 16174686377) (lf 16174686377)) (node (lf 1062963875027648652) (lf 1157532867514368038) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139654621749430) (lf 801725400765317146) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 10256777031044749778950) (lf 819744752848519196) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9076626847213796245654) (lf 9297870667660967264284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 6051207670890045292552) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114816759) (lf 9076680881059448520742) (lf 17114816759) (lf 17114816759))) (node (node (lf 12684861581) (lf 963877534184423468) (lf 12684861581) (lf 12684861581)) (node (lf 12685058205) (lf 8043699237328807100446) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 9076536751577721241612) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 9224480020227832070194) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 1117004868713644108) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101460473106039095304) (lf 1157532865769537548) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1974385) (lf 97866601611286) (lf 1974385) (lf 1974385))) (node (node (lf 113811198828687) (lf 734173610343907344) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524299827) (lf 7527055287578597376016) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965263) (lf 1056838) (lf 7583965263) (lf 7583965263)) (node (lf 9445854497302812229816) (lf 7748380198661611896868) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252200188107210760) (lf 756694358199435294) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 7600896313666168111132) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 7453223270889304653832) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 9224480013630762303526) (lf 3195139) (lf 3195139))) (node (node (lf 105014032031887) (lf 981891932828155950) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 9298059827641410191404) (lf 8523341855) (lf 8523341855)) (node (lf 1056857) (lf 135249326424076) (lf 1056857) (lf 1056857)) (node (lf 3424553) (lf 1126034055449444422) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877763625100) (lf 1135023665269669972) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120410416455883) (lf 1107974028549603342) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867093) (lf 7453367393773962166294) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316511015053) (lf 1116982327450206224) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443154597) (lf 8043483061248158040088) (lf 16443154597) (lf 16443154597)) (node (lf 16174948497) (lf 1107983375673507890) (lf 16174948497) (lf 16174948497)) (node (lf 140204578660539) (lf 909817289648947236) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738724379) (lf 981874339568369694) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751533025091634) (lf 8043744272225569259548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368537) (lf 137448081276936) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 13556596806) (lf 3326217) (lf 3326217))) (node (node (lf 1351843) (lf 1135006073083625524) (lf 1351843) (lf 1351843)) (node (lf 466993) (lf 8043618185729653817398) (lf 466993) (lf 466993)) (node (lf 196820500791334) (lf 9076861010750892507148) (lf 196820500791334) (lf 196820500791334)) (lf 3359031))) (node (node (node (lf 9887797112474236461060) (lf 3252619) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3288719377) (lf 1135039060579942512) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947084) (lf 1157554856941944858) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554908508340) (lf 91269800181786) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 14295670941) (lf 918823944382414872) (lf 14295670941) (lf 14295670941)) (node (lf 101717107859607) (lf 9371864807339775852568) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262711230532) (lf 5239505895649074839560) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 114852675792889672121417788) (lf 107763280150566) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120409073868939) (lf 963877533915988008) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548349) (lf 6863008537417445982238) (lf 1548349) (lf 1548349)) (node (lf 138003407855771) (lf 78074720927756) (lf 138003407855771) (lf 138003407855771)) (node (lf 3277079) (lf 135255768875116) (lf 3277079) (lf 3277079))) (node (node (lf 30239724216359) (lf 1144014371850010678) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 9372081008709192351820) (lf 2105521) (lf 2105521)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613)) (lf 3293509))))) (node (node (node (node (node (lf 17314136068) (lf 3424585) (lf 17314136068) (lf 17314136068)) (node (lf 100617059377319) (lf 927843788759089210) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 137449759055994) (lf 1728707) (lf 1728707)) (node (lf 1639378441600868428) (lf 882783596988366862) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 112709673787531) (lf 3473785) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288670225) (lf 5756068777307456864272) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871749) (lf 11007172644) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 9076545766473557393434) (lf 8121147447) (lf 8121147447))) (node (node (lf 14228553884) (lf 981874339165716504) (lf 14228553884) (lf 14228553884)) (node (lf 135802505322675) (lf 6346391615862070296604) (lf 135802505322675) (lf 135802505322675)) (node (lf 14295916741) (lf 7231754255613330292744) (lf 14295916741) (lf 14295916741)) (node (lf 1153060609606975724) (lf 134151559610406) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 981886983952621706) (lf 1144006675268616232) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094074925) (lf 7822257243650597011486) (lf 4094074925) (lf 4094074925)) (node (lf 137453651968154) (lf 9076473701182937939980) (lf 137453651968154) (lf 137453651968154)) (node (lf 3473689) (lf 7748515314347014651954) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764852231) (lf 3162451) (lf 4764852231) (lf 4764852231)) (node (lf 12416524455) (lf 981894680869027912) (lf 12416524455) (lf 12416524455)) (node (lf 43435608825863) (lf 1157562552315494408) (lf 43435608825863) (lf 43435608825863)) (node (lf 17114734799) (lf 7453223278585886048278) (lf 17114734799) (lf 17114734799))) (node (node (lf 43433863667727) (lf 3539325) (lf 43433863667727) (lf 43433863667727)) (node (lf 168228903354419) (lf 6862900443329807499280) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232104534031) (lf 945847192018108454) (lf 52232104534031) (lf 52232104534031)) (node (lf 13872528070710259286072) (lf 9076680874462378754074) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 118208171548823) (lf 918823944650850332) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655849) (lf 7600833263271384809500) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 7748308125674411048968) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105473) (lf 1107976775717666854) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915351) (lf 1144008874291871788) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298010295745849426076) (lf 8043744273325080887326) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376054863) (lf 7453232280287582666764) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 9224281871739832057924) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869320014209028) (lf 3391835) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318390243469) (lf 963883580894396494) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502109321) (lf 1107974028415385612) (lf 119310502109321) (lf 119310502109321)) (node (lf 13577380161132188794928) (lf 129752439291926) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837191354310794) (lf 819744752043212816) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134702591025331) (lf 7600977371862391160848) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436416017) (lf 14093533217) (lf 5436416017) (lf 5436416017)) (node (lf 69827243499579) (lf 11006427172) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 101715094462601) (lf 878300893987373086) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416524441) (lf 9297996768450533867548) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 8707610875103090622472) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 129754318340146) (lf 3318163) (lf 3318163))) (node (node (lf 855771900802187406) (lf 900818892459933748) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819292335) (lf 9298086849239174463532) (lf 12819292335) (lf 12819292335)) (node (lf 1777825) (lf 882782497476739084) (lf 1777825) (lf 1777825)) (node (lf 3457327) (lf 9224480033421971603530) (lf 3457327) (lf 3457327)))) (node (node (node (lf 909811796654784651) (lf 3408241) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 97318524477583) (lf 1080981571400237142) (lf 97318524477583) (lf 97318524477583)) (node (lf 8634058124478159274122) (lf 1062938032812687382) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675407239156768820) (lf 1107967979624644630) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 97316510998665) (lf 878287699444989976) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307680295) (lf 7379409281792660979736) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823237144659) (lf 111061479538758) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135045110511911098) (lf 1125990074983956516) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1270064576834273307) (lf 1144003926154002462) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001394393243) (lf 6862945487022662680606) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 9076599799773481287688) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 16778215494) (lf 3162383) (lf 3162383))) (node (node (lf 24741763391493) (lf 918834390481076278) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564849) (lf 8043744288718243676218) (lf 1564849) (lf 1564849)) (node (lf 16644964552) (lf 9002686725987477143566) (lf 16644964552) (lf 16644964552)) (lf 3375425)))) (node (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 100067236438178) (lf 981886984287633466) (lf 100067236438178) (lf 100067236438178)) (node (lf 46734143692805) (lf 747686057956655112) (lf 46734143692805) (lf 46734143692805)) (node (lf 139104127639757) (lf 1098956382189174798) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702697) (lf 7526956208386795044880) (lf 11879702697) (lf 11879702697)) (node (lf 114912724033677) (lf 909817295487451172) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 10335338522) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836387863) (lf 1144003925751349272) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 7379409283991684235292) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416773) (lf 6051171642093026263048) (lf 16443416773) (lf 16443416773)) (node (lf 1153060609204256956) (lf 801731997835083814) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10478164982626875817996) (lf 837764099630121004) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8389107757) (lf 9150422816960100646942) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 90169349013516) (lf 8389369947) (lf 8389369947)) (node (lf 3195163) (lf 945853783786176562) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3293523) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 1144024267454660680) (lf 101716168319113) (lf 101716168319113)) (node (lf 47834057990151) (lf 738678858970333196) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772278959) (lf 91269531746326) (lf 15772278959) (lf 15772278959))) (node (node (lf 9961593105864873598982) (lf 3441023) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 837769598330101922) (lf 8043492064049366286352) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 114912858300559) (lf 1157562554328760358) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130777) (lf 1107970178647900186) (lf 16712130777) (lf 16712130777))) (node (node (lf 117658348617879) (lf 963859940924637212) (lf 117658348617879) (lf 117658348617879)) (node (lf 3825639449) (lf 7527055294175667142684) (lf 3825639449) (lf 3825639449)) (node (lf 135254427492562) (lf 9224047651573859532808) (lf 135254427492562) (lf 135254427492562)) (node (lf 1056881) (lf 9002920926362240368678) (lf 1056881) (lf 1056881))) (node (node (lf 52228882882575) (lf 900815593925050414) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 9371927861033094037534) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 97865930522636) (lf 6375989279) (lf 6375989279)) (node (lf 3195173) (lf 945866977925742662) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884133) (lf 1117005968225271886) (lf 130304812884133) (lf 130304812884133)) (node (lf 972891882211803272) (lf 9529729038) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1974481) (lf 7231925400095752077334) (lf 1974481) (lf 1974481))) (node (node (lf 44533509398537) (lf 927831143100301328) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170917) (lf 5829873772398985314328) (lf 12148170917) (lf 12148170917)) (node (lf 16174948559) (lf 17248911468) (lf 16174948559) (lf 16174948559)) (node (lf 1702429936633724986) (lf 134151425392676) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14563877001) (lf 900809546275553310) (lf 14563877001) (lf 14563877001)) (node (lf 1531963) (lf 7822338307344378200092) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 107761266884616) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3449251) (lf 13153910852) (lf 3449251) (lf 3449251))) (node (node (lf 270365) (lf 927840490224205876) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 9224254819355742208012) (lf 1925315) (lf 1925315)) (lf 3227955))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 1144031966183538774) (lf 12819226791) (lf 12819226791)) (node (lf 59928551710789) (lf 10335035418) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104933028021) (lf 9076743922658138800150) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674566190327676371080) (lf 774708756306296856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65425170161703) (lf 9150296712871999160344) (lf 65425170161703) (lf 65425170161703)) (node (lf 981902380739748034) (lf 945866983227408458) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727732019293) (lf 9076707901557701165092) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120407194837147) (lf 819747502097350696) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001260109979) (lf 7895981169550786134046) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694859) (lf 7748515291257270468616) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408145) (lf 135253487173706) (lf 3408145) (lf 3408145))) (node (node (lf 1315079681447600132) (lf 963870386754863158) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1548465) (lf 9371927876426256826426) (lf 1548465) (lf 1548465)) (node (lf 136355549610152) (lf 91268994875406) (lf 136355549610152) (lf 136355549610152)) (lf 3506497)))) (node (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218145800) (lf 1135009371618508858) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1459212463857246212) (lf 882794046778015752) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 139104127393965) (lf 9224480000436622770190) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918820095555379338) (lf 3309947) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879686289) (lf 6420169578360718196752) (lf 11879686289) (lf 11879686289)) (node (lf 936861435992506508) (lf 11141390374) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905775308983) (lf 134150754304026) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 774708756574732316) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 8043492070646436053020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641470535) (lf 639585918575034376) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186634616894) (lf 882796791127900198) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10537361549) (lf 927836092177694764) (lf 10537361549) (lf 10537361549)) (node (lf 12685107357) (lf 8043681222930297585694) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 7748371178268217606156) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 9076743938051301589042) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524425) (lf 963882483530252364) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 17248124940) (lf 1646665) (lf 1646665)) (node (lf 131957100495022) (lf 7748380190965030502422) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 113810124972175) (lf 734170311808974864) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 7895981161854204739600) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 13154656324) (lf 1712209) (lf 1712209)) (node (lf 16712114361) (lf 7231871364596804927524) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 1116982328255512604) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 6863008536317934354460) (lf 8120639513) (lf 8120639513)) (node (lf 135254360342678) (lf 6567779555349635563528) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105585) (lf 9076743931454231822374) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614550765582) (lf 963865988708352046) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341879) (lf 7527109346167288709164) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 115458116829196) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 1108000964973576262) (lf 3326245) (lf 3326245)))) (node (node (node (lf 109962438312073) (lf 3539297) (lf 109962438312073) (lf 109962438312073)) (node (lf 1062952877965025444) (lf 963886881576763476) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 181424653697099) (lf 945844441963970574) (lf 181424653697099) (lf 181424653697099)) (node (lf 16175177905) (lf 9002812831175090257942) (lf 16175177905) (lf 16175177905))) (node (node (lf 82209907429036952849072136) (lf 981874338628845584) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443187381) (lf 7526974227183351070744) (lf 16443187381) (lf 16443187381)) (node (lf 14027432081) (lf 16778215457) (lf 14027432081) (lf 14027432081)) (node (lf 139105067163867) (lf 882795691616272420) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1269787) (lf 954870333990141982) (lf 1269787) (lf 1269787)) (node (lf 67624193450035) (lf 7896134290838605381660) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 129751499767816) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 134153572876356) (lf 3178761) (lf 3178761))) (node (node (lf 1319069) (lf 981883685752750132) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 7600959373956556062766) (lf 516145) (lf 516145)) (node (lf 974919) (lf 9076707888363561631756) (lf 974919) (lf 974919)) (lf 3375413))) (node (node (node (lf 42334217674757) (lf 3277173) (lf 42334217674757) (lf 42334217674757)) (node (lf 1450033) (lf 1117012567442522202) (lf 1450033) (lf 1450033)) (node (lf 51132458639373) (lf 945844442769276954) (lf 51132458639373) (lf 51132458639373)) (node (lf 138555110105268) (lf 7453223280784909303834) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 12147990681) (lf 837759151089598488) (lf 12147990681) (lf 12147990681)) (node (lf 101717107957927) (lf 7896026202248525037592) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1126029660020228204) (lf 1744981) (lf 1744981)) (node (lf 68727329235005) (lf 9224434976534976888868) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 102815008776331) (lf 927833893154439208) (lf 102815008776331) (lf 102815008776331)) (node (lf 1126004373065261210) (lf 8043564129339985739806) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 1125974681821167624) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522833) (lf 135254024044626) (lf 3522833) (lf 3522833))) (node (node (lf 98967322140834) (lf 1080963977066709046) (lf 98967322140834) (lf 98967322140834)) (node (lf 1515681) (lf 9371900864724097204300) (lf 1515681) (lf 1515681)) (node (lf 2056427) (lf 9530032142) (lf 2056427) (lf 2056427)) (lf 3195205)))) (node (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 11342766245) (lf 927851485340483656) (lf 11342766245) (lf 11342766245)) (node (lf 116561655931074) (lf 1157554855733985288) (lf 116561655931074) (lf 116561655931074)) (node (lf 1135037413930401964) (lf 9076491721079005593622) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 7895909104260166680592) (lf 16174686353) (lf 16174686353)) (node (lf 1695823) (lf 91264163037217) (lf 1695823) (lf 1695823)) (node (lf 136356019486902) (lf 9002812833374113513498) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10256777044239291973655) (lf 837759151358033948) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 9076653869361651826838) (lf 9371657643955939688476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 6124994647185017716744) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578889919) (lf 909818389160575014) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 846764701413228684) (lf 981879287706239020) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16980091061) (lf 9371864810638310735902) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 9224110704167666089996) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 909834881834991684) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538124849165) (lf 1135019267223158860) (lf 33538124849165) (lf 33538124849165)) (node (lf 12101460473106039078920) (lf 88520081850380) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1657395039200706640) (lf 107762206408726) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 783713206245908618) (lf 756694357259911184) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412517) (lf 8855247882485865283600) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 2105414) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 8707610890496253411364) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774792) (lf 774708756708950046) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622839) (lf 7896044218846057807900) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 91268592222216) (lf 8120901719) (lf 8120901719)) (node (lf 3227907) (lf 107764085456946) (lf 3227907) (lf 3227907))) (node (node (lf 105014031999119) (lf 1116988376039227438) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325111) (lf 7600977387255553949740) (lf 12819325111) (lf 12819325111)) (node (lf 663585) (lf 137448349712396) (lf 663585) (lf 663585)) (node (lf 3457321) (lf 1126035154961088582) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13624254603) (lf 3309933) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1144030864524427348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410282221707) (lf 1125988427059118094) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867061) (lf 7748515298953851863062) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059469) (lf 1134996725959720976) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424759972) (lf 9297861658262689251352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855378520966094717072) (lf 141300398080068) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 138004481663163) (lf 945846087204782116) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 50031738740763) (lf 981891931754414110) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 8855419025868775440412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 7231925392399170682888) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 14093533254) (lf 3178765) (lf 3178765))) (node (node (lf 1368227) (lf 1144013272338382900) (lf 1368227) (lf 1368227)) (node (lf 401441) (lf 8043681238323460374586) (lf 401441) (lf 401441)) (node (lf 16712081609) (lf 9224479999337111142412) (lf 16712081609) (lf 16712081609)) (lf 3522871))) (node (node (node (lf 9887797121270329483268) (lf 3375481) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703087) (lf 1144046257687216240) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 1157559254988521498) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023543) (lf 6567788572444494970906) (lf 2023543) (lf 2023543))) (node (node (lf 12080873624) (lf 927831143637172248) (lf 12080873624) (lf 12080873624)) (node (lf 135802102669479) (lf 7896134288639582126104) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 6051162634893771505672) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792886373586534460) (lf 11140644902) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 837756402579759242) (lf 981877088682983464) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094124085) (lf 8043600158137004769310) (lf 4094124085) (lf 4094124085)) (node (lf 138003407790235) (lf 639588117598289932) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326231) (lf 137454792163436) (lf 3326231) (lf 3326231))) (node (node (lf 3691323431) (lf 900822190994817082) (lf 3691323431) (lf 3691323431)) (node (lf 2105505) (lf 9372081028500401651824) (lf 2105505) (lf 2105505)) (node (lf 68727060930637) (lf 134149948997646) (lf 68727060930637) (lf 68727060930637)) (lf 3342661))))) (node (node (node (node (node (lf 1335435) (lf 3457353) (lf 1335435) (lf 1335435)) (node (lf 819750800968704162) (lf 954865386523361338) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1613893) (lf 725156514947497992) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868396) (lf 9002893891570336563214) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 112710479093899) (lf 3506553) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703081) (lf 5829855753602429288464) (lf 7583703081) (lf 7583703081)) (node (lf 112713566560397) (lf 17248321572) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528440148023) (lf 9224119719063502241818) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 981891931351760920) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 6420178592157042720796) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416787) (lf 630578719320277000) (lf 16443416787) (lf 16443416787)) (node (lf 9445872513900345131196) (lf 135251071254566) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 7896044219945569435678) (lf 4094074909) (lf 4094074909)) (node (lf 1126020317460381850) (lf 6051225687487578062860) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490073) (lf 8707746006181656166450) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617434119) (lf 3195219) (lf 2617434119) (lf 2617434119)) (node (lf 11342766217) (lf 1080973872671359048) (lf 11342766217) (lf 11342766217)) (node (lf 5839069255) (lf 725157614727577612) (lf 5839069255) (lf 5839069255)) (node (lf 17114734767) (lf 7748371183765775745046) (lf 17114734767) (lf 17114734767))) (node (node (lf 9961448981879765196806) (lf 3359103) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 168229171789875) (lf 7379409277394614468624) (lf 168229171789875) (lf 168229171789875)) (node (lf 12322848423588720623630) (lf 1157554857747251238) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13872528070710125068344) (lf 9224254827052323602458) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 118209782161559) (lf 927831143905607708) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 9371720694350722990108) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 8707538817509052563464) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056895) (lf 1125991174495584294) (lf 1056895) (lf 1056895))) (node (node (lf 34636696870927) (lf 810743601377476654) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 8855419026968287068190) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 7748380185467472363532) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 9076743947946906239044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577765) (lf 963883583041880142) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 1157562552583929868) (lf 13490495625) (lf 13490495625)) (node (lf 1974509) (lf 134150485868566) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 837759150552727568) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 7896125277042280857616) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965201) (lf 14094180434) (lf 7583965201) (lf 7583965201)) (node (lf 1702429936701104218) (lf 111061680865316) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 119307280507017) (lf 819744752982736926) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622825) (lf 9371783744745506291740) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 9002758780282980319240) (lf 8120901705) (lf 8120901705)) (node (lf 3326211) (lf 134152364916786) (lf 3326211) (lf 3326211))) (node (node (lf 855771900802154638) (lf 900827139937992756) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819292319) (lf 9298122878036193493036) (lf 12819292319) (lf 12819292319)) (node (lf 2105553) (lf 7453367388276404027404) (lf 2105553) (lf 2105553)) (node (lf 3506479) (lf 9224480037820018114642) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1117010366271782998) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 1157554856673509398) (lf 1679437) (lf 1679437)) (node (lf 1675405039931916340) (lf 7748542320551616135190) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114908697043081) (lf 734173610880778264) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239992635415) (lf 7822131139562495524888) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505580115) (lf 115459526115398) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144052309766652090) (lf 7748542328248197529636) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1270064576834289691) (lf 774711505823563816) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 105015911276699) (lf 8043537107742221467678) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398212635) (lf 9224173752363426136072) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 115462277578826) (lf 3211535) (lf 3211535))) (node (node (lf 1315079681447624741) (lf 927841589735833654) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564833) (lf 8855419042361449857082) (lf 1564833) (lf 1564833)) (node (lf 16644964520) (lf 84671925010446) (lf 16644964520) (lf 16644964520)) (lf 3408193)))) (node (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 981891933633462330) (lf 1384489) (lf 1384489)) (node (lf 11953868503918762827780) (lf 9127075848) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 139104396091597) (lf 1107963581578133518) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 7822104113566684741648) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 1157554857613033508) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986667575) (lf 111061009776666) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 734173611149213724) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 7526983236581629083676) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098997070630109380) (lf 6124958618387998687240) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2089087) (lf 7453286337776762372134) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020239958042) (lf 900814494413422636) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107741) (lf 9297996769550045495326) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 7231862344203410636812) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 1107983372787433522) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416524453) (lf 927853684363739212) (lf 12416524453) (lf 12416524453)) (node (lf 5302181895) (lf 747686058225090572) (lf 5302181895) (lf 5302181895)) (node (lf 17114456239) (lf 6567788570245471715350) (lf 17114456239) (lf 17114456239))) (node (node (lf 87420906365067) (lf 3473791) (lf 87420906365067) (lf 87420906365067)) (node (lf 100067639189666) (lf 6420241635954756255760) (lf 100067639189666) (lf 100067639189666)) (node (lf 14027448463) (lf 11945787425) (lf 14027448463) (lf 14027448463)) (node (lf 16712130745) (lf 1125984577425817626) (lf 16712130745) (lf 16712130745))) (node (node (lf 117659959230615) (lf 963877533110681628) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639541) (lf 7600842270470639566876) (lf 8120639541) (lf 8120639541)) (node (lf 118761685926038) (lf 84671522357256) (lf 118761685926038) (lf 118761685926038)) (node (lf 2105599) (lf 9076707902657212792870) (lf 2105599) (lf 2105599))) (node (node (lf 86440483642843358226989070) (lf 918829992434565166) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341883) (lf 8043618178033072422952) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 107761535320076) (lf 8523603999) (lf 8523603999)) (node (lf 3227941) (lf 1098989367538040902) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92369178460297) (lf 3473761) (lf 92369178460297) (lf 92369178460297)) (node (lf 130303739076749) (lf 1135020366734786638) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 10805690382) (lf 1663051) (lf 1663051)) (node (lf 1974449) (lf 801723201742061590) (lf 1974449) (lf 1974449))) (node (node (lf 82208726765350394861289480) (lf 954852740864573456) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134702322573477) (lf 6346382606463792283672) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448465) (lf 16375513121) (lf 14027448465) (lf 14027448465)) (node (lf 140204713140459) (lf 135250937036836) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 14564139161) (lf 918823944785068062) (lf 14564139161) (lf 14564139161)) (node (lf 33539064487963) (lf 8043699236229295472668) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384981) (lf 9127378952) (lf 14564384981) (lf 14564384981)) (node (lf 3482023) (lf 111063828348996) (lf 3482023) (lf 3482023))) (node (node (lf 270361) (lf 954862087988478004) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 8043618181331607306286) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 909804095509413900) (lf 1925283) (lf 1925283)) (lf 3277107))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 1080983768276009050) (lf 11745419407) (lf 11745419407)) (node (lf 42336231399437) (lf 10805788698) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641074869) (lf 9076897045045469675542) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 783715955561054232) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633159703) (lf 9297870665461944008728) (lf 65424633159703) (lf 65424633159703)) (node (lf 117661972979906) (lf 1107996569813041226) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727732019261) (lf 9224281854147646013476) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 102814874558603) (lf 837761900606865448) (lf 102814874558603) (lf 102814874558603)) (node (lf 855787295844221082) (lf 8043555122140730982430) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 50033349713947) (lf 9076680864566774104072) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440913) (lf 137452510462026) (lf 3440913) (lf 3440913))) (node (node (lf 99517413531813) (lf 963877534855512118) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 8855355999663247949896) (lf 1548449) (lf 1548449)) (node (lf 1941739) (lf 8707610878401625505806) (lf 1941739) (lf 1941739)) (lf 3522881)))) (node (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 10920724719606218129416) (lf 1144016570873266234) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 117111747322053) (lf 88519813414920) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135039063399416012) (lf 6125012669280108625942) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 918828891648401546) (lf 3342715) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174686381) (lf 6862891436130552741904) (lf 16174686381) (lf 16174686381)) (node (lf 1062963875027697804) (lf 11141128230) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140204310192311) (lf 135250265948186) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832446984199) (lf 783715955829489692) (lf 47832446984199) (lf 47832446984199)) (node (lf 9076653869361651925158) (lf 8855148809891132719132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 9002650693891923230728) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889002893577273406) (lf 7453367402570055188518) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12684861595) (lf 954857689941966892) (lf 12684861595) (lf 12684861595)) (node (lf 16980091067) (lf 7600977379558972555294) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 8707601870102859120652) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 9076861031641613434930) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 40134926016521) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 981896879892283468) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453701) (lf 801717708143345676) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654084542638) (lf 8707610882799672016918) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113811198713999) (lf 878285499884830736) (lf 113811198713999) (lf 113811198713999)) (node (lf 64325255864371) (lf 9371720687753653223440) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465229) (lf 573473) (lf 5436465229) (lf 5436465229)) (node (lf 136905641107641) (lf 747687702794911780) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330573015638421454856) (lf 1134996726765027356) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416639157) (lf 7896026204447548293148) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 7231862342004387381256) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 9224317884044176670758) (lf 3162371) (lf 3162371))) (node (node (lf 87421577519247) (lf 963877534318641198) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 8043618180232095678508) (lf 4228243487) (lf 4228243487)) (node (lf 778273) (lf 129751768203276) (lf 778273) (lf 778273)) (node (lf 3211559) (lf 1126015363751493702) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900812294652559497) (lf 3424615) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1062946280693858444) (lf 1080980469741125716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 181425459003467) (lf 1062938032275816462) (lf 181425459003467) (lf 181425459003467)) (node (lf 16174948529) (lf 9076599807470062682134) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849055752) (lf 981891930814890000) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058213) (lf 7600761203478323494936) (lf 12685058213) (lf 12685058213)) (node (lf 16174948553) (lf 16778535034) (lf 16174948553) (lf 16174948553)) (node (lf 139105067032763) (lf 7453367401470543560740) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 32437673631771) (lf 963859941058854942) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624193450011) (lf 8043708243428550230044) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 134149546344456) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 135253084520516) (lf 3211529) (lf 3211529))) (node (node (lf 1319065) (lf 1080962877555081268) (lf 1319065) (lf 1319065)) (node (lf 516129) (lf 8043618184630142189620) (lf 516129) (lf 516129)) (node (lf 974887) (lf 8707809035685718540300) (lf 974887) (lf 974887)) (lf 3391797))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 1117024659922944112) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 1157540563290570778) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135043461982617780) (lf 7748371185964799000602) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14295474329) (lf 878304192119652376) (lf 14295474329) (lf 14295474329)) (node (lf 101717107957911) (lf 8043618169236979400728) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 1157562559026380908) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658419772) (lf 9224480012531250675748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120407194820747) (lf 954855490918711336) (lf 120407194820747) (lf 120407194820747)) (node (lf 1126003273486450842) (lf 6862999530218191224862) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003407855819) (lf 9076861008551869251592) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162391) (lf 137453047332946) (lf 3162391) (lf 3162391))) (node (node (lf 98967590576290) (lf 1116992774085738550) (lf 98967590576290) (lf 98967590576290)) (node (lf 2105529) (lf 9372026965513663807564) (lf 2105529) (lf 2105529)) (node (lf 1925323) (lf 111060204470286) (lf 1925323) (lf 1925323)) (lf 3227973)))) (node (node (node (node (lf 4764803079) (lf 3440975) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824393) (lf 954873083104755784) (lf 97318121824393) (lf 97318121824393)) (node (lf 116561924366530) (lf 1098966828892192776) (lf 116561924366530) (lf 116561924366530)) (node (lf 1135039063399170220) (lf 90170020102166) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (node (lf 8855234388183685070992) (lf 8043483056850111528976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 44535523139599) (lf 91270270205990) (lf 44535523139599) (lf 44535523139599)) (node (lf 139654554370230) (lf 9076599809669085937690) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10256777044238889312262) (lf 878304192388087836) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653868811560468630) (lf 6862945485923151052828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 82472499068936) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114816703) (lf 945847186716409894) (lf 17114816703) (lf 17114816703))) (node (node (lf 1302559) (lf 1080958479508570156) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 7896134291938117009438) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 91268860657676) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 1098986069003124804) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 1144026466477916236) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 909815644810723340) (lf 14027399365) (lf 14027399365)) (node (lf 1657395039200706608) (lf 10066903062) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 927828394321764490) (lf 774708755769425936) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11363716799950966136882) (lf 7896026197850478526480) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436448841) (lf 13556596769) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979483) (lf 9076545771971115532324) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10268893321) (lf 878296495940796446) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 8043618171436002656284) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 6567788562548890320904) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 11945951282) (lf 3260675) (lf 3260675))) (node (node (lf 7010483411371519295630) (lf 1144009973803499566) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 8043699245025388494892) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 7231925394598193938444) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506473) (lf 9002956974950468698186) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10403045515) (lf 3342701) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 981902377450422358) (lf 1433647) (lf 1433647)) (node (lf 120410416439435) (lf 10066599958) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528305913909) (lf 9076680872263355498518) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 97316511015049) (lf 1135014318145765392) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 6346391613663047041048) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1157554859760517188) (lf 1728595) (lf 1728595)) (node (lf 1144052860663447770) (lf 1062939679261245476) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1270046982769180699) (lf 1080953531370700830) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 11585104751533025091610) (lf 9150566931048665137180) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564270233) (lf 7748434226463977652232) (lf 14564270233) (lf 14564270233)) (node (lf 3244301) (lf 15838576710) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 1144021519816441908) (lf 1466531) (lf 1466531)) (node (lf 96718788214909369626001440) (lf 8043699252721969889338) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16712081577) (lf 5682272792713718054926) (lf 16712081577) (lf 16712081577)) (lf 3359035))) (node (node (node (lf 9887797121271134789636) (lf 3408249) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288703017) (lf 1135043456478969976) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082885) (lf 1107974029354909722) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 7231871359099246788634) (lf 8523817079) (lf 8523817079))) (node (node (lf 14228357272) (lf 954852741401444376) (lf 14228357272) (lf 14228357272)) (node (lf 135802102669463) (lf 7896161310237346398232) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 6124949611188743929864) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067245805) (lf 111061815083046) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 981871590655615114) (lf 1080956280485314600) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094124077) (lf 7379535385880762466334) (lf 4094124077) (lf 4094124077)) (node (lf 137453652033738) (lf 7748272099076415275020) (lf 137453652033738) (lf 137453652033738)) (node (lf 3375385) (lf 137455329034356) (lf 3375385) (lf 3375385))) (node (node (lf 2751782919) (lf 900827140340645946) (lf 2751782919) (lf 2751782919)) (node (lf 9445588753034933305504) (lf 88520082333708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930605) (lf 135249460641806) (lf 68727060930605) (lf 68727060930605)) (lf 3211591))))) (node (node (node (node (node (lf 1597579) (lf 3539273) (lf 1597579) (lf 1597579)) (node (lf 95668787273890) (lf 954870335869190202) (lf 95668787273890) (lf 95668787273890)) (node (lf 46734412161093) (lf 725162012505718792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1639371844329504812) (lf 909805195021041678) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 112711552835723) (lf 3539321) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703057) (lf 6346364587667236257808) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871693) (lf 882795697723179044) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800663) (lf 97866870046746) (lf 8523800663) (lf 8523800663))) (node (node (lf 17044108140551) (lf 1080953530968047640) (lf 17044108140551) (lf 17044108140551)) (node (lf 135801968418983) (lf 6641539521041959993372) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368581) (lf 8707493781512778776584) (lf 14564368581) (lf 14564368581)) (node (lf 1153060609606975676) (lf 137450094542886) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 33537051025421) (lf 810742501865848876) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107765) (lf 8043618172535514284062) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 84671790792716) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 9076680887656518287410) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 4764917767) (lf 4764917767)) (node (lf 97318121808009) (lf 1117002669690388552) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528711) (lf 675616918576742412) (lf 4899528711) (lf 4899528711)) (node (lf 16174932143) (lf 9076536757075279380502) (lf 16174932143) (lf 16174932143))) (node (node (lf 9961593097067841052678) (lf 3383707) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 168229171806259) (lf 7526983229984559317008) (lf 168229171806259) (lf 168229171806259)) (node (lf 12322848423588720590862) (lf 1107976778603741222) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16712130805) (lf 909811792090808346) (lf 16712130805) (lf 16712130805))) (node (node (lf 118209782210711) (lf 927848736091652124) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639543) (lf 6715398554930970476572) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 9002686722688942260232) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056893) (lf 7748542329347709157414) (lf 1056893) (lf 1056893))) (node (node (lf 52231030431771) (lf 819750800632234030) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341815) (lf 9150566932148176764958) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 8707610877302113878028) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 9224317900536851087428) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3375457) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 981897979403911246) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 725164211931660302) (lf 14027399305) (lf 14027399305)) (node (lf 16175177937) (lf 135249997512726) (lf 16175177937) (lf 16175177937))) (node (node (lf 9346855575561) (lf 900809545336029200) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058227) (lf 9371864802941729341456) (lf 12685058227) (lf 12685058227)) (node (lf 14027448525) (lf 15838576673) (lf 14027448525) (lf 14027448525)) (node (lf 13946306041455445753914) (lf 115459727441956) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 119309428007063) (lf 837759151492251678) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622809) (lf 8043681221830785957916) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 9076545756577952743432) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 135251876560946) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 918833290969448500) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 9298140892434703007788) (lf 17114325175) (lf 17114325175)) (node (lf 1712289) (lf 8707745985290935238668) (lf 1712289) (lf 1712289)) (lf 3162419))) (node (node (node (lf 15944059559941) (lf 3457393) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879702671) (lf 1135024764781297750) (lf 11879702671) (lf 11879702671)) (node (lf 44535388921925) (lf 1098966829831716886) (lf 44535388921925) (lf 44535388921925)) (node (lf 1675407238955171892) (lf 9002920917566147346454) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114910844559501) (lf 878288798956634136) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424633258023) (lf 7895918115857467949080) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505596499) (lf 135250735710278) (lf 185823505596499) (lf 185823505596499)) (node (lf 2072701) (lf 8707773020082839044132) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769739) (lf 783718705078321192) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001528610995) (lf 6862963501421172195358) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626206978075) (lf 882780298453483528) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244303) (lf 129755928952906) (lf 3244303) (lf 3244303))) (node (node (lf 1315075283132653572) (lf 927848737836482614) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 2105535) (lf 9150566947541339553850) (lf 2105535) (lf 2105535)) (node (lf 16107765928) (lf 90169483231246) (lf 16107765928) (lf 16107765928)) (lf 3440961)))) (node (node (node (node (lf 4630585349) (lf 3260747) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 1080966176089964602) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459208065542299652) (lf 10805641224) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 139104396091565) (lf 9076743918260092289038) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552966797) (lf 3244411) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 7895891089861657165840) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 1157562554194542628) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204444672215) (lf 115459056353306) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650327047) (lf 878288799225069596) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802505322647) (lf 7600770212876601507868) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 78074452492296) (lf 1761367) (lf 1761367)) (node (lf 69827243728991) (lf 9002812839971183280166) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 85837127663781805736280076) (lf 918828892922937388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 9371783745845017919518) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 738667309400621068) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 8707773027779420438578) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13745036271621) (lf 3391829) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342749833) (lf 954875282128011340) (lf 11342749833) (lf 11342749833)) (node (lf 5839052807) (lf 9395511308) (lf 5839052807) (lf 5839052807)) (node (lf 139654084772046) (lf 7231871356900223533078) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 96216999387275) (lf 3506559) (lf 96216999387275) (lf 96216999387275)) (node (lf 102266662445218) (lf 7379472327789397770256) (lf 102266662445218) (lf 102266662445218)) (node (lf 13893197967) (lf 11946696754) (lf 13893197967) (lf 13893197967)) (node (lf 136905775325369) (lf 91270471270436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963870386419859607) (lf 981874339434151964) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825541145) (lf 8043564128240474112028) (lf 3825541145) (lf 3825541145)) (node (lf 1108004270019068054) (lf 6125057697579801018376) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105597) (lf 9224281855247157641254) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550798358) (lf 927837191689322542) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309039) (lf 9371864816135868874792) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 9395814412) (lf 778333) (lf 778333)) (node (lf 3260709) (lf 1107996566926999622) (lf 3260709) (lf 3260709)))) (node (node (node (lf 109961364504713) (lf 3490145) (lf 109961364504713) (lf 109961364504713)) (node (lf 130304812884109) (lf 1144027565989544014) (lf 130304812884109) (lf 130304812884109)) (node (lf 50033081294923) (lf 801729253887852558) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174948529) (lf 7748434234160559046678) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907356971112272592904) (lf 963859940119330832) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443154611) (lf 6862891440528599253016) (lf 16443154611) (lf 16443154611)) (node (lf 14027432137) (lf 16509747233) (lf 14027432137) (lf 14027432137)) (node (lf 140204713140443) (lf 137449960325156) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119309428007049) (lf 927831144039825438) (lf 119309428007049) (lf 119309428007049)) (node (lf 67624059232283) (lf 9298077833243826683932) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 111059801817096) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 115461874925636) (lf 3514795) (lf 3514795))) (node (node (lf 270353) (lf 954870335466537012) (lf 270353) (lf 270353)) (node (lf 9371806279240076607646) (lf 9297996778346138517550) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1597603) (lf 1062926485121712140) (lf 1597603) (lf 1597603)) (lf 3309875))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226767) (lf 1080983770423492698) (lf 12819226767) (lf 12819226767)) (node (lf 51132458688525) (lf 88521021374490) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104664330421) (lf 9224480004834669281302) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252850312) (lf 810737553325326360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104730989123407855638) (lf 7527046284777389129752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119860996235458) (lf 1108000967859552338) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727329366109) (lf 8707809048879858073636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120407060603019) (lf 900812295390167080) (lf 120407060603019) (lf 120407060603019)) (node (lf 1126004373065261234) (lf 6862972508620426952734) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072694811) (lf 1062924286098456584) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457297) (lf 129756465823826) (lf 3457297) (lf 3457297))) (node (node (lf 810742502202319010) (lf 981884785264377910) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 2105533) (lf 9298077857433082495048) (lf 2105533) (lf 2105533)) (node (lf 16846266603) (lf 97866064740366) (lf 16846266603) (lf 16846266603)) (lf 3547567)))) (node (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 918844286085726280) (lf 97318121824421) (lf 97318121824421)) (node (lf 954875284611965122) (lf 909815644542287880) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1135039063399415980) (lf 84672461881366) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 918828892453707914) (lf 3375485) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879653521) (lf 7379400270195359711248) (lf 11879653521) (lf 11879653521)) (node (lf 1062962225558880396) (lf 17248337958) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139654621749462) (lf 137449289236506) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 10256632915856673923078) (lf 810737553593761820) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651925142) (lf 9150296715071022415900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 5682272789415183171592) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093889002893308837950) (lf 7748515307749944885286) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 103914386186381) (lf 963864889196724268) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 7896125284738862252062) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 9002749775282748817420) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 9076897060438632464434) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 1080976071694614604) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 882794047046451212) (lf 40136939708425) (lf 40136939708425)) (node (lf 139653681889454) (lf 9076545764274534137878) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 96217938911371) (lf 734172510832263184) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661834789) (lf 7379481334988652527632) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465225) (lf 1318982) (lf 5436465225) (lf 5436465225)) (node (lf 16711884985) (lf 7453232293481722200100) (lf 16711884985) (lf 16711884985))) (node (node (lf 10330573028833030774806) (lf 1144003926019784732) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416639145) (lf 8043600157037493141532) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 738665110377365512) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 9076897053841562697766) (lf 3187075) (lf 3187075))) (node (node (lf 105014032031895) (lf 981880387217866798) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341871) (lf 7527172396562072010796) (lf 8523341871) (lf 8523341871)) (node (lf 761945) (lf 134149814779916) (lf 761945) (lf 761945)) (node (lf 3309863) (lf 1126029657402867782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597722763) (lf 3178861) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877965025420) (lf 1117009266760155220) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 181425459019851) (lf 1157554856136638478) (lf 181425459019851) (lf 181425459019851)) (node (lf 2007157) (lf 882787995034877974) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 1080953530431176720) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220149) (lf 7895909108658213191704) (lf 16443220149) (lf 16443220149)) (node (lf 14027399313) (lf 97867339972658) (lf 14027399313) (lf 14027399313)) (node (lf 140204578791643) (lf 9076680879959936892964) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 50029859676187) (lf 963877533244899358) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949019) (lf 9298113862040845713436) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 135249057988616) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 137452107808836) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 1116991674574110772) (lf 1319057) (lf 1319057)) (node (lf 499761) (lf 9371864822732938641460) (lf 499761) (lf 499761)) (node (lf 581671) (lf 9003074034455920082956) (lf 581671) (lf 581671)) (lf 3424565))) (node (node (node (lf 9887652997286160605188) (lf 3342709) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3288719401) (lf 1135039058432458864) (lf 3288719401) (lf 3288719401)) (node (lf 100344237589254090412032012) (lf 1062938033081122842) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136355885252788) (lf 9224110711864247484442) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 14295670937) (lf 900809545872900120) (lf 14295670937) (lf 14295670937)) (node (lf 135802102669491) (lf 7896125281440327368728) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262711230546) (lf 1126035157578367094) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 114852675792889672658288700) (lf 97867675353126) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120409073901723) (lf 963862690173468712) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004372998078618) (lf 8043591150937750011934) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 6051171644292049518604) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 134156257230956) (lf 3211543) (lf 3211543))) (node (node (lf 1368103) (lf 1135007172595253302) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 9372062994310682837068) (lf 1450145) (lf 1450145)) (node (lf 16846250187) (lf 115458251046926) (lf 16846250187) (lf 16846250187)) (lf 3260741)))) (node (node (node (node (lf 1543626759) (lf 3457359) (lf 1543626759) (lf 1543626759)) (node (lf 11879653543) (lf 963880282359513160) (lf 11879653543) (lf 11879653543)) (node (lf 47834058006599) (lf 1107974028146950152) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114734827) (lf 7231862349700968775702) (lf 17114734827) (lf 17114734827))) (node (node (lf 43432789811215) (lf 3473789) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 9371648630159615164432) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 91268122722342) (lf 44535523106831) (lf 44535523106831)) (node (lf 2039929) (lf 7453367395972985421850) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 900809546141335580) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515577) (lf 8043537106642709839900) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 6567716504954852261896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783935) (lf 1062940778772873254) (lf 17114783935) (lf 17114783935))) (node (node (lf 17044242358287) (lf 1116987276527599660) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091053) (lf 8043708244528061857822) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 7231871351402665394188) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 1107993268392083524) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869319544422404) (lf 3539287) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865974057410572) (lf 1144026468625399884) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912455598217) (lf 945844441829752844) (lf 114912455598217) (lf 114912455598217)) (node (lf 13577380161132188794928) (lf 111060741341206) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837190414786698) (lf 783715955024183312) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11363716799950966136868) (lf 8043618164838932889616) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448785) (lf 13557309514) (lf 5436448785) (lf 5436448785)) (node (lf 69827377979451) (lf 97867541135396) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12416393367) (lf 783715955963707422) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 8855274910680699322396) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 7231871349203642138632) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 111062620389426) (lf 3285391) (lf 3285391))) (node (node (lf 720663361889681550) (lf 819754099167117364) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819325087) (lf 9371864818334892130348) (lf 12819325087) (lf 12819325087)) (node (lf 1777873) (lf 8707664920497642422284) (lf 1777873) (lf 1777873)) (node (lf 3391789) (lf 9076743951245441122378) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 11142112670088899641358) (lf 981902379597906006) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8634004080183119200394) (lf 10805755926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727329169461) (lf 945838390623387670) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 1144003925214478352) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 6641539518842936737816) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033618231379) (lf 1107993268392067105) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144052860663447738) (lf 1098968476817080356) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1270064574955225115) (lf 1116982328389730334) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 103916399648923) (lf 9298140883638609985564) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 8707664918298619166728) (lf 16711884953) (lf 16711884953)) (node (lf 3293453) (lf 16375513158) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 837769597188259894) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 8043708259921224646714) (lf 1564861) (lf 1564861)) (node (lf 16174882985) (lf 82472901722126) (lf 16174882985) (lf 16174882985)) (lf 3391803))) (node (node (node (lf 86321394720907) (lf 3424633) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288702993) (lf 1144050655733727352) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323595) (lf 1157516374705487908) (lf 130306155323595) (lf 130306155323595)) (node (lf 69827109511255) (lf 7453232287984164061210) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 116560313417880) (lf 963859940656201752) (lf 116560313417880) (lf 116560313417880)) (node (lf 105015642841255) (lf 9372062965723380514840) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368595) (lf 76974940848136) (lf 14564368595) (lf 14564368595)) (node (lf 139105067245757) (lf 115459861659686) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 981886983952629915) (lf 1116985077504344104) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124061) (lf 7527109338470707314718) (lf 4094124061) (lf 4094124061)) (node (lf 120410617757850) (lf 8707502790911056789516) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408153) (lf 137455463252086) (lf 3408153) (lf 3408153))) (node (node (lf 3691307015) (lf 918836589504331834) (lf 3691307015) (lf 3691307015)) (node (lf 1614019) (lf 88520216551438) (lf 1614019) (lf 1614019)) (node (lf 62129722466349) (lf 137448483930126) (lf 62129722466349) (lf 62129722466349)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p38587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eba3b5c7510ee51d261fc82410e5a42ec3978bf90e662fd41f7825b177e17f466542418482433215fc2dd0545090639887330bc6436c03281df0e5a1cbc5fc873317ea0afc0158049158e073c14384c501aa1dac3a487bf0fae2f5c0f68bbf0bfa0e2c12047d78e5a0afc0258af900922b1c3988bf70e5e2fe432d90ea857f436c396873117ee1cbc5fc82bf0cb619645eb8bf303da03e43cbc5c507f60fe404c809700ae03ba15fd0db00ca077c398872d17ee1cbc5fc85c507f60fe415f8ac701de015c3cb8b51012e16641c681ed17ae0cb43eac1cb20851e5e86d90bb0e5a28f43978bf90e662fd40448bbf0bfa3ff467842bfa1761cb43978bf90e662fd415f81ed177e17f416c8cf0857f1ccc3968bf5098a0a1c0e790db00ca077c3988bf70e5e2fe43918bd7070e0cb48758af9057e1f543eb87490e961dac3f2879701a20f7463d90c316a131ee04d87310e5e1cb41fd819301ea427c33a8b9b034a31ea875c7310e5a2fdc2a4832d0e5e2fe41c3873317ea131414381cf21b601940ef872307f60f9c15f87d50e921dac3bf87e501a204dc1ee809b020a06a40e28b9aa1cb17141fd83f9009203c286dd0bb0e621cb45fb872f17f21ccc5fa90e517ae43ac86681ed21b62efc5a885fd19e203e432c8bf2a1d71cb487282d917ad436e39690e517ae42ec3978bf90e662fd42e283fb07f207b41178bbf01e2436c56350e98e661cc410d85e4a1cb42ec398872d17ee1cbc5fc82b30cb64394873c67319e143961f790bb07f21cb43998bf50e5e2fe42fe8257177d438e20790c903cd4386398872d17ee1cbc5fc865b0cb22f5c5f980f901ee2d4457c81cb0b320e340c88549066604ec3cac79511361dfa86fc74d10cd43761fc83ef04a5436e0c282370bfa01ac04c8c40900b220c4348804a1b31ccc39885e2a1af003c20750d580b60022869c287098a190a44cc89b1131434632c85410b221a9427b882f10f9433e00a90cb0825433639887330bc9432e3fd874703d543263d887f9908a1fe2863c7d711022272862c7510f0d430e2cc8190a183401c43e46e18be61b8285fc1dd06d60ac285ec05d030542ee399872f0bda185285cc4e71053000c414885f0e7942de1b5817aa16b000c01f87350ea7222c3a950b380ba0022858c56b09c942be39685c8a15b05bc0cd50ab877e05cc0e150a9852207b411a50a78a761ca419383af0d0a0f7435190a5a0da1f9a844c4cf2111428e8358190a143132400483ff0895427e1f381c282db05b4004509d80b2025284dc16f0011419e2de906709f1426639285870d8642562de90950e25425e2de900b212b418c4235093880614b2848c3c30516080c13848a5914a229c44b508f83a60e4c1dd83fca11b074c2e44fc787e20f847e3508b8512095a844c4150895421e02c800898730ffc2648bd30b9211642aa841c986f30dc61c83fca10b1054249508388b212c2840c7e507b941fe26785c897a713242584b9188b212525b8cb910142027c5b84b91972202745e9441b87fe106a832d06507b941f60b98008a0f7059c004507983b2076c11a50778aaa03f283ac4c90b910c6e10f831aa0e70774157507180b2024257fc7250e522bfa837c75110a53f9610183128eef3f943bb506d8e9621fa835c5bd0f2a226c424506991361efa833c849105f226c417484f8e9e213c2de481990a22062832c7e320c7229c45250618aaa040282fc78b20bb22343bb41bf83a206fa82dc2350417076c1054ef19de215b4776505983b2409a82bc4e520ab0594413878d90f21e32829c3571e7541462f7861aa09f142c16d504d86ce0bfc158504b95da196c57550498bde1862823c291072e07b4128504583aa40ac2e083fca087064415f879711021f5a820c1ed207f0e5c16d503d867a03ea81dc39705220ff20dec1d1037940e62f785d0a06f1c7431b50358e3a18c264bcc93192e0ff2819c3bb06d940be07d902f020540061ff90009fef139c7fb8776a0630d0c817c559205540b616580fa82a307542ae8150a05707540a8502983ba002280bc1dd202d409e1ff8008a04b07441df81bca0471394810c455203f2034413501d87fe0764809501b8802002280cc8790ecd405e16582ac8e2f1c942d28716a02b077480947dd914e1f72809c5f30ba1404638c869ca01f1c642f9862ea01b1c942d48716a0171c9438b500983ba0ac2803c89b0f294016395864120070f7443388690fd11cde39b8808a003140c277473f82ca1e3c39f880f08ad3ffe413888f90f2223a41bc8a7106d206e453881a905713943a1c82b0cce1d0c43a48579116215a39bc73710ae18227fec2d903e91de642f87789fb73f6c22b473b8e76000a7fdcfd90f193fe609e85308e83000c3a187408ecb22343b24ff7911a2092406c87910191ece00a81ea8e8f1d1c3d94ff58802121420e4ff38fe2208a7e5c0031f9607aa7f8c2a51fdf3f9c2724fed908a20aa7f5c85f10513fa627382a71fcf20ac42287ce9fcb22343e44fe385ce0a9a7f0c7c70f53222c3d44fdf85760a923adc88b0eb51f3642f87cc9fbb11547edc003101a3f6643c873a9faf00540f34fd39fa6103a408c84510213f5623584549fa720243f8c88b0fe13f4602b80d7017d3f3e0f48fcd80063f2e3d4888b0e693f2602b80088ffb22343fe47b5911a1ed27e3c1db04e1) (ReplayFast.packedGroup 6 0x21562c7904490a71c9c852485183962efa422c33d20751f8619b8fe48d4b1ca435246a38e521a8a0c7c1cb031d06360e5818c8317072c0c547138e4a1c4a38ac7250e291c463928710819b073c06640cf839e033a350c7290d411bd639386f481ab073c06a40d1839e034231ec72b0c7918ee395863a8277073409d4135839a04d209bc1cd026d04e60e681388def1c9c37b46f98e4e1be231fc72b0c7d1e9642887a48e8b1f843a247d18fc21f423bdc7e10ef51d863f087608eb31f843ac4791908a1e423afc8450ebd1d5e4228756903f21a440f481790d2205a3e1c8690f85176644085d89077220441d48039102200a421c89b1085205644d88148fbf226c3ef484d90be21ca3c7c85f0f1d212e43c88588ebb21e43ae4755911a1d522a5c88b0a952126445886e8bb321542ec45bd90a616f2423c84d0b79210642585bc8fd721242de47e9908e16f22a5c8410a950f763f583dc8e6b1fa41ee40038e6a000a3a2c74500051ce639c8002a1c30ffc7e441af839206ba0d8c1c9036106b60e481ac81a7073c06941b3839206ca864c72f2191437639790dca1a7075c87350cd83ae433237dc3870df52d860e78b60a15b1cac86950898aaa4222855c1d3215942a60e890aaa10b0cf4854506f899e4212826c1db2099410619e904081e3075c07840eb83ae03aa077c1d701dd10661ff841881db075c076419b83a6066a22fc40108bd07160e881c4838307440e0441787fe105a276c40309d913ae20184ea89df100c27744f1880613c2231c40108c5081e0ed820688c31004230470b8e5e1c2a104c1db041108160ed82048d731cc435c41f183b207c20f7c1d903dd07d60ec81f4855b077415642ab83ba0aaa0e1c1d103851c8639687208e131cbc38447078e5e1c1a382c72f0e091c0e39787028fcf075c870472387fe1c8a109c21307ba1f9c3dcc8810f711fb61ee85bd20de1fb23f1c7e307b91fbe1ee87ef0fd943ae0da80bc9fb3015c06b8094977b06d485e48a780ba2ef23b9c3fb0ee51f0645387c099eb121412d4c7986ae1b2a39ec73d000502a606380a883cb0aec0f2483d903e21a441e489190be2242622c57108ad2fbe0da8130977b06d40614795889a1e542b88bec97672ecc3618bbc8f2b1e5463c4bc7976a1afc5e34bed988a11c467a4ab995722b0c0518aa6976f027c0508b7295832fbc5db85fd17d91d9e5b88ac08157067c00f80ab00063f643b3480783960cbc09d4787827610e44038786a1cf0a4c07642b183ba0c0415883bf0251438626c829b01dd43761d08708a107131c84146418e56190286dc1d502460712866c4d701d943263378706a18f1cbc1a0866b0d71430e1498256a14b0e3437c509f8f3a1df283ac54f20e941ae2f68636a09f176c2ee8050a08b101c25e847aa08714f408581368323073c036859703213fee0e5838900d6064237dc7270b22197c37d4cf180063fec0ae4cdd880614142774b9b866615242de8b9b026d3296198821498e308bc0284c41890a30a602d8092900f1fbc4034beb90d61dc6428877096c30a1c26280d0968b116c0044b2583b200223a7c1cd066615243a78136956b16641c686fb031a20c6450879b90a21e6a3d3c7a716c22d140ad8b1a8f4f2ad45c7815717d50abe0ee82cf055d1e5e20a84988ea31d443d341a98e661cbc0d4861d0f2e20c255ac15902aa2eaa54fc3571fd120c639683f907de310412b8831153e01d455a483180da01bc592479598e211c4614478583961e523a5c74b0f091e5609d879503191e1641884f68e9f1e143a788850d4932362cc81cb032131ee19681cb0a9204da632c1cd0b322efa3ddc8690f752be60e68af88f0322043c04c578fce0f7260dd0a507b930060e6813b01aa1db63c088810ed920ce3a788328fb7221c17887510fb51f6645387d897f741ac0c74bf986661a8409d8bf7910a2fd6428878497e7017c0044bd78e661cb41368630979717b43174bc9824a40aa5dfc38d03212ebe06b84b097371e04440884a8edf13cc07e474d8e9a1dba3cec8a70f392d460ba8008883b0ffc20e4af982761e540c84ac7843207ca51fc4e310ff3f9c1514867a18e0af23dfc13d025909061ff82408f2f1ccc397872d0f2e1efc5fd41f383b207ca3f2c6730faf03e433847bf8bfe2f2a3cbc7330e5a17ec3008bc88ee71ccc39885c50b82112c2f142418a1610720d4c72d0e5e2fe412090bb0e662fd40d485fd21ba2efa0d4c1a9041a43320d4d0bb048232343968a3f0e622fdc3978bf903522fcc32c8cf10cea107486c82b319ba10cc00a87498c86103a0d4d0bb04823234396873117ee1cbc5fc84f30352337400a86f30566196c87341a9a17606a412087310e5a2fdc3978bf90e922f5c32d850b19e11d261fa83ef209d06a685d874900ca1cc439781a90056438467882cf0ce51c8e22284188de7104c321d0c903d10fee3998731044a17920d4c749048242ec3968a3f147a0fec32181a9060a002486e805900ae1e5c84f812901e60ab20d4c7490e5a28fc51e8fc90351190e85d8c1b0482323439683f907ea1dca0d4c7330e5a2fd42e283f907f603bc56382870e46131432188670e9a21343f488650e9621fc85d8c5718021cc45fb872f17f20fd41f783e718ca41140e28af91736152419981ab03521a942de86f307b91dce11a8ca5041e)) (q (ReplayFast.packedGroup 6 0x6a48d74c97835243da647c1a9227931fe0d49122987306a48a64c338352457a611c1a9223d2fb60d4907e97bb06a483a4bd7835230e25e8c1a9211921160d488448b9306a484743fd835217221bbc1a907f90dd61ba83df06ed2f3e3e68fde8e67483c5d4472d82ae2d0a0d4c1a908021ccc39685f50c6217440ed91f4978f2f3c5e886bd17992ece2098b6d8ff221d2321c0150c8610425b3c5ad077242525a6c3b90e291e6627a90428f2b2d345cc815517b91dce2bc817c8e632c0c5b6815916cd1cbe274857e8c6b173436e81770dbd171606b804e8b8322841fdc79b03190fe63a6879887eb0ccc2a486a307df190486f888287cf19045f580d28353484c2e283f907ea0fbc1f38635096206a42f98bd7192d06a60d48c330e621ccc2f2820d0b8a18d4258849b198231fc65581db07f643a43b98c23191e43840068bed2412079a0d4cc330e661cc42f185e50b8a18d42588c7f07f20fbc65d81db21d21dcc2e0825307fe43848598c7f0b8a125435d8cc10e5e0fbc1f383730b06066c0d48bb30f2a2f1a65dc3f907ea0fbc1f38c969867171431a84b107f20fd41f783e7192e31fc0ed90e90ee64384619463587f20fd41f783e7192e1ccc39885e50e5a18d4101869919a232ea909c5d7197543ae17282a2a1cb017487545c18b8a170402490e521c2112a908c20d0bc9483e5f4815516bd483642b8808a4170c14094520988a620443d852078ada1392902c015081d480e8368840a40313d420851ff8f9a0a8a8fec0590326025a668c5d319a143667f584e0953f15bc54f46079096181a85dc19f003e059482f811e96f32e145bc810d15c12e3e35e8b8ea037016c242845e88bb11740044ccb80663002642c061203530ce6658c85047a30ca66dc21900a52fee0e5838900ea2fea64cc0150825322610c81f098ff31fc21990d898ff1ccc39783f907de31fc2f686170c2a123c12890e919760fe41fa83ef07ce478a63fc7330e621cbc2e285c10bca178c1068773089608bc2f690bb0c2e119411b8c9921c631fc2eb8c8899331dcc66d85d71931438e00a90e2a3f73fcc27151f9802a3f4a8fbc5ed0ba147d6399872d07f20f9c13884af0c5d47ce0ed85d0a3e30aec379c0150de521fe15d887ea3df143c87351ed91321faa8f5d0ad17d62d828f4c56b09cd479e22c857c9fdf3fbc15151e58ad645ba8f1c5d7192d05e60bc8008a3c317c402d848708bd477e40f88aca3bb17c422f43d9839e211c420874d0f02034c1ec813aa3b7066c1cc8100a3b30e4c0cd51d797e6070a8eac39d04ad474e1e481c2a3a315e427751cf8786473619c8314a3973fb4273510b84ba442a3b0c7611025472616e9168a38f11ac2098455238b13cc2b184eea3870b7410451c1843608228dfc5e10ced46f61df836ca3770b2c83951b98af213c28dbc38f06d946d62019086a367100c85951b18e7a1e3c0af51af872e0a241fe4c75a30a1b7a639cc7518e60ff281ac5f304d640d28d6c66f0dc546ae27a8666a35308bc0f951a7a0da1a928d2d0650e29468e4068454a3430b34156519f8c660a6c05f519d89e6158c272519b85b207ca8ccc4d321a5465e007916ca32b086c10351938866106a8c8c00f1a5d463e00780190e7546362358412a3170a9c8c4c7cd0e79461e37286dd072a1c2a8c2c39b0e15460e19d86b8a2ff45fc049518185d20a9a18ec1db21d90c6618e83e1063145fe1ce8252a2fb158c27784f322f74514209517985ce347a8bbc5e70bc60d1435c517581b202428b9c2d30ced45c61118206a1ef01640c98bf902fa03f4081836306d2074487b516fa042139a8b6d145081d45ae11182f9041145a615982a2a2cf17cc876516584ca458e10f8206a2c30e84371515fa11a05f2883c56d220d45761749146a2b7111420d51599052138a8abc4f309c945567e98452a2a70ccc3f6510d841e44328a8d06d11550bae0ee90ec85c30bac17087eca29f207c423514d883615342e4514b8aa21ae28a4c015001a34fa8a3c2bb054545163f88002a2870c5419c812aa283035c028513f827a014a89ed11f224544ee08e91398ef21cf289bc13d009944d600b8740a2671d043e782a2a2631d144098452a25f0a8c3e8885ca25b06d405d512b86c241ca894c20b040e06e4893c337062d449686f8640a23f0d8c88f51238be61b94371871d0dfe0ff2890c4d301dd447e1b483fca23b157c080487d90fa226437b421784ca085c103511b8546446633288490f8d445e3e882a2a22b09941035113878a071286bc46b21ad4446063807a9c3f34640078e1ea21f0b3c84c510d801a079a885c2dd0415442626f8454a20f115c80f889aa08b15b4822510580321d02881c26d040d44061cf870aa1ff09b445350fd802e031c005873b0eba01ea87dc2bb21f30a8c7f0cfe103d543de19f83fca1eb1fd4879c84b0c1143c600881e6a1df016481350ed87fe1742873c4f509c5434609e80fca14b213c45750a38dce18e4301509986d641ca822d0211135410e2718ff3082540ee32f82a49fcb07642e84bf980b2064c0c04bbf88e2114a5cdc2a7156b1f44409489b8ada139a446c1930205222e86f88468f0f151c3c348818396428a43cc3ad213121ce0e68b9a8fab0e143ea486f8e522fe2434c1cb1569217e39390d0900f150c403474f8e521d3a42cc1cd2085) (q (ReplayFast.packedGroup 6 0x2e1c5f48be317b2044c63186e90d4e319a065c6bb07ca1c8433d83ed0e1207440e381d50ace15bc2b4834f0dd61cb439380cb02ae2c9c5bc8b850a7a1bb6420883b0a3d032e39381d103aa04bc0eb81c703a62c2454a8b331676042419283b10a7a147c631883f106e1bb486287e30fd2032c09c434f83a2074c5e342ef87b20fb435d870903a2074c177834f178f056c0ac86c116310d3e35d83e50e4219ec0eb81d316820d3c5938157152a131425d8b3f0c462ce21a7c34f0dd52e2e0eb81d115460a1c5c44b4183a2074c5c5815716811cb60e881d30e592c9e0eb81d11546131425d8b890c462e02375c1d103a60754567815715c10d3e2b48567038e480a177c6bb07ca0f64390867b07da1c240e881d3178e0d5c1a783550dd60bbc34acb5d02aa2e9a177d2f50cf6075c0e381d30e520ccc2a486a310f6220c44387d921be1fbc97f9203260205542d585a703462a745aa8b5905de09e43168695164d4c060eb81d115564a1c13c8ba50c4a2dca97fc1d703a233240aa8aab250e12ec5d28623173d33260eb81d3153a4a1c25d8b5b0c462d52375c3ed0d761c240e881d325fa2d7c3758cc8a5fb05542cc8ba8a5eb07440e981d515d2055456c52038e520ccc2a492030d452f1e0eb81d1038e074c0ea8b87157e2fa459e8af517ce1c9c2cc83330a921a8c441888521be4a1c5f2862317be16ac25d884e87b30fb435d870903ae07440e981d50f4e1c9497b92f5170e2afc5f48b3d15ea16b42cc92fd050e0a0c13c8be5175a2f1c2ee85df0c4e2f9c5ed8bdf0a9200cc261809f07b14bf60e98b3d07da1aec3848be90b320e340e88b870b5a0ee40ea8af503ae2afc39281c725fa1fbc458900b25fe2f9433e8be70bb62f6c26185470fd94bfe0e387ef10da075c9438abea5fb07445c385ad03aa2bd40eb8abf0e4a071c1978333175a2f9c2ee8be5098a17843208bdb10d6151c42752fb81a64be63a68734a5ef07440e986c30d7e1cca97ac1d103a61af4396c72d17194a6e18382ad060e1c6434c834104120c1c38c86990be64bd41b3929b2496076c2ee821f0ba218bc1bb84010b8e12c297ac30720114a6e1b0929b07360aaa979c35f20e54bc60e681c90a2e0462977c1cb039246c2976c78d02bd4bae0b5819aa5d3404c39052e7824e0702972c05301dd4b8e14980f0a5c3156428652df80521d1296ec31124954b6e000819f022d4b661cf828904a14b5e2f786e4a0ab4a4c2b79054a5ab11842638462a5a717bc37e86e2a48f003c92352d19026115a967c7cb104e0a9427292cd85664b2e2798102a59309544c752c7a0e60cd480451878bee461a91bc3bb03ea48dc0f952c5898e13c490f84eea58713ec20d4fff89ca3ffc36452bf8b8e124495f52c1847a43c295fc1d703a6024a95ed2bb19ce175464e52bb8bae174c65352b98dd220aa95bc1d703a202f295ac5d718914ace219804e9fc33f8415252b18d4e19ca957c80d08a1478e1f983ed07ee0f948f18cb6a55b32dc21b8c0e8f2706340d7879d0f254aae63785d318f94aa610685e8a54f1e0462b52a58b5a0ee40d852a3871a1bda950c4af01794a7e35385e8a53b1d5439c529b86c21b7a94cc33d066a082294bc24d03e94a5616581f2a52715bc27350d386ee0d7c18b4259809a014c26b90d284ab09541f58258a523008c947c4a122614a3619a81f2a517014c026854f2513135c1fe5287850e1314320476d8666152409c876d01a54a162018401096216fc295528388064a062a7852aa4ff10045e94469897e163c420446788ce11a4420527d86661a8293dc021002e350293cd27920120efc0e15279878a070a93bc56f09c90916125824506ed49d6121824906ed3fce2718ff3082143261cd90c8a4e71bf436f52718bee1742937c5f5095e117a936c30b041549ae28b84e2a4d3135c0775267843246540f98c8924cb08241e183350351498e19c820899b701348668cdaa4c30f340e1525f8cb6394a92ec4f52459496e36c8720a4b30f1c3905257883a10642aa925589920ff2929c46d081d49468f686f6a49f07d419e81f0845708ac0f9524d8a9a14c2925c26d04151d663ac803ca49307c41cb81f28eb31d643fd4cf5890633d2923c437081d49161a18128a48715ac91c52418a2a441a91fc57509e148f61128206a477153c5f6523988ae407c2735237866e48ca91ac3c5024e0712919c29107220dda918c21b0bd148be0eb81d5245d482e0e881d5241548be10c804ca05b074c0ea902ca45b104c915cff309c948a61b7817a95f7074c0ea80fc95cf075c0e881d515f62a3c04f8ae6a44f185c912c39b0e0d488e281841d0836110c5f65221898e487e2a683fca43b1c6434b521b85ba04b290cc57508c1485e1df81770381485602f85f708c1484e3499182a29b17f48a652098a9a13a429751f58a5213b28eec3a7064242028d7d069047d457e2cc80750c02063c41886f8a29b0a0431f418b80da062a89ec3c70d2a1c82590c48323b92abe1cf86130e112a5e54b806d00ea2aba54bcb2100de2a5a891c54f0aba04b288fc19901f543de1cd90e98ba217cc3845095888217a2847c57509dd423632285e30cd6185a83fc645208641d61e5862ea08719143194e4b812e024c14980ee99a3040c07e833f2055330632286189977088c17d82089957393c27a8e4a8353) (ReplayFast.packedGroup 6 0x1cac2d086eb038e15240d081d307da162c5a187090d9a074c48e891b0ba10686427802f90d61902016c1d703a6061c0ab8a95123a246c37580cb03a20f4c1dc81a503420ed41d887a716522ccc3128b37167e2d04262876d005a00c40178741163a1edc5978203040232a431487191675061e0e881d305de2e1c0c38be5081a0ee41da87a70c4a2f32206c1d305de2cf40e88b87141a282c0c38be50312483c1c6859903aa2bd42068be70a920ccc2dc81d7157e032c0e388730f4e16b438a88af1162213c3f784bb04f22f7c3138bcc90e7075c55f81d1170e071c3128623179a2f7c13c85ab09761fb23dcc5ad1699069e43e86a483130fb4874418783aa0bbc57a840d17ce152419985b903a62cf40eb8abf03a22e1c0e383ed07ee0a1c26287b9241e1c240d38189070a0e240c38bd5176a30040188a9d1759069e5058a0d03a22e1c0e983b90ace1e9a0c4c1a7098a0a1c3f683dd03121dc45fa8b61033e04da0d3c287034d1ee6143854906660e343dc81a7834e068c403c3dd17ea04da3dcc38d0b321314143854906661fb40d08872881b16e41778a0b141a075457a81d3167a075c55f81d1170e032c2e183f3038e0fb45a3840d065e0c941958bad17b22f542ee8b3717ca1e9c26285ad0f721c2c35c85e1241e19ec5ed85990a8e2d9a3dcc1d515ea074c59e81d1170e071c32b866d0cd62f8490785930a8649422dcc2ef141628340e88b870196074c392872718061e9c2b3920e881b0bbc5ac8b47081a075457a81d3167a075c55f81d1170e032c0e383ed07ee0f748408c570ee22fd441f88990f722f6c5aa8bad0062201c5f085b90e16483c2ed859910a608545f281df098a17f406a8bb500ca096a5aac2ef16b22d1c2068b5496b3282c50681d1170e074c1dc83b10f4e2cdc5ec4b4783a60bbc59e81d1170e0fb41c2838d17aa2d1c9074b5583aa2bd40eb8abf038e0f7441f85e117b520fe5fa854710d916e632b8669241e166437b440d83ae2afc1418287175a17745f242ef8196075c0e881c703a64bd4177815506fe256c5558959081a16c42dc85b70a8614f42a3854917422e8c5c98ba70ad21e0c3d387bb106a1fbc141828716ca177c5d2483583a20cbc2f08b648f77170c1f981d11162228c389867b0d72195c33488348f070f9434792e88ad307444ac895b03a60e9c1d68b7b166e1e9a206c1d105de05544ac81d71556256c1bf92f5038e074c2068b6500620a0c197883f0f4e2d545d2872b098a15a41d38b7b166e2e9c600832f050600c40e881d307da0fdc032806b0e6204ec12d878303be1eec6524569865e15a25aac1d703a22aac0e386230c4a2e7c0608b7309762edc1d48bff25f520fe97a832f03ae07440aa8aab06fe071c39283ad0ad110360e882ef02aa25640eb8aab12b64bd406581c703a60fb441f840d07a20c94199832b16f62e9c5bb85dd174a131459b87a70c4219ec3498ba30b4a1c4c457884f25fa2d1e335870a8c4307440aa81d715560dfc2e190c723064bf45d486570dee188444f4b3787ca1a44974440d85de05540e881d3081a0ea41d68b730f4e18a459b4b3b87ca1b8c3904b3783a225644ad85d0965f0fb458fc5670e11188686f9286881b0bbc0aa883f03ae074455580cb038e074c1f6840d04f20a1c5b98ba50c42177c313862517262e7c3d386e5098616a4384871525fa4292206c2ef02aa20fc0eb81d115560dfc97a81c718ae1e044368b93081a17845d348358dee2ea2206c2ef02aa07442068b7725ea075c55581c7107e0dfc62b878107ba21b45c985df174a1e6c3f7883511460fb458f870b0cae19bc5d08593164d10360e382ef02aa20fc1bf8c570f024bd4206813a964f04ec0c884f9005a00bc8b64b1f85de0dfc0aa80cb03a2074c1f683f725fa2ea442986f70cb617f45bb8731153b07b4129486d806604ea41fc1d10e561ca45d285dd174d10360e882ef02aa25644ad83ed081a1c9c8748ba8881b0bbc0e8815525ea075c555802d005e1d143fd803317260acc4ac895b06fe032c0e381d30b8e0f743cd81910f2a20fc5d0840d082a33849388490907f074c0ea84f301fd208628b84e68ad300c414192a702750bbe0e982ef16be074c1f68709126224bc80945678d9a1742177c1d103a62c4c1d581d7153a4bd4373838105de2d7419985490ace1b842b48279050e2cbc3128b5a8ad31b9c37083330e4e074c0eb8a9d03a22c4c0e387ef0fc6208443687c1199240145ad86230c4a2d5459785ab013e129c2eb825e8acf074c0e880cb07ca33cc2b387210f4e07440e98b130b5a1c9c0eb8a9d038e15a45ad8287098a1fbc3f688870dde1a922b4c1d103a62c4c2d6872703ae2a740e38715115622bc458906d0fde1a9413c86ef165e213c31384bb16a9159e39381d303ae2a7406581d1038e19ec351887b110e418c3f78279050e2cbc5ad86250e221e9a177c6e725ea0bbc37080cb03a6075c54e8567184200cc0188b470bc22c7a2b3c1d703aa0f642f0804c87b3075c0ea804e869f01540188c2085df1b9c1f282ef0e4217cc37142ef83a2074c58992f501960754348868f166e04bc084871918d1032e0e881d307ca075435d83d90e420bbc348868f025e032c1a792f50ace05545ac8b370226317a2b3c1d103aa04bc5bd8ba3021a317a1a7c1d103aa04bc1f686bb0e12)))) (q (q (ReplayFast.packedGroup 6 0x5544ac895b06fe4bd40e381d307da10542d885b70a7a150c2a4854717462e8434a8b930f0620d43d387ef0f761aec97b86690e0d10560e886e110da05544ac895b25ea00b42fc81d3082a0c94199832b16f61a545bb8b370f4e1e5439992fd25ee214c45087ed0b4a2e8c34986290c421e5a3f6c1d703a21b8443681551556071c42784c50c521e5a3cac02d07da19ac96b8706882b075c0e886e110da0554555837f005a17e40e381d30e6a1fbc84090df1146401c439841510fa1fb497e85970f2a1834320879690fb1b84436815503a2075c555837f005a17e42d7863f0f2e21f439986f9030e188c3128bb7173d21f60eb81d10dc221b40aa8aab005a074c3078ffb0e6110560e3886d06fe4204439873521be1d340eb81d10dc20554555802d0bf2074c068806b00da1cc43ca8611082a1e5a439c1d703a21b84436815515560dfc01685f903a612fc26287950f2e1844398806b235d21b65058a0d23ee00b2428c02d03a6246c48e91f68f7b243448791f68f6f00b4498892f23ed1e5e0e881d316b605545d246958dc21a545f347338dc207440e987328d2b07440e986948e870aec3a184e28ed7016c230472d8c8a178a378c5d318dd1bae38c86e48dc307440e9817f18d91b362f686450c61190614384c520061052314c645005916f625784628b7307742e845678f4a22bc8054415850e18fa206c831031d0fe62a49152870b17c402d848708c10d3e0ec8ffc805b07440e9817f005a31b2197c5c708020ffc24842ef83ae0754117804c84b70fe406a421580be12bc95b41a5845e07c20d0c6a70bc5062635385e4830f061c36086bf1755061e5c78b8681970fec1ee402f8fd6401c0c6402d83ae07440e980cb030e00b40ad8159152200bc58a8287098a06240d087a7075a080a0d0c18903a6061c016815b03ae07440ac8a91005e2c54262872b121e24340e383ed03424a1c435884f0b162c7c58c41a183a6074448781d51596243429e854916221e0c58b418983a6061c016815902b60744487890d03120e041bd8b1921ee2c1a0c4c02d030e056c0ac81d103a6167c3d3859d161e18b458283a903aa2b2c487890d0b362c443c18b170666075c548802f162a131414381c7200900be0c3802d02b2056c0e881d3005e167c2ce87a70c462c3a017c187005a056c0ac81a1005e07440e9890f121a062458c83810b161c9c0eb8a9103aa2b2c06585c307e6071c42785bd1142431437b8657034a2c2c0198215162e177435c805518421c64370421583a207540e98acb066604ea0d2c1a103a2074c0eb8a9103aa2b2c2ed85df162e2c041998031027506860e881d503a62b2c2a385491616176c58b402f805a07440c3815b02b2074c487890d03122c641c0872703ae2a440ea8acb0196071c2d984bb09862c3c58586230c4e176c3d38b05162e0eb413c8333234900b60c380cb03ae07440e381d307da1bac016894916122a8c4a382ef005e2d0419981a10b66131425d8b891702188c31390e90f4e2dbc39683b704f20e348d241a1830e1bac0178b410a920ccc17781d103a600b4584858d03ae2a8c0e381a50f4e167c2de90c5034221b41978b7d0062177c5b141a585de061c375802f168215240e881d3005a2c242c681c7042a16f4862876b109e2214199894703ae2a8c4a481a517020d3c312818916de1a9439682790142196443680d11706096c5be434f83a200b417781870dd600bc5a0854903a62c242c681c7042a213c4358b8917161902197d0c50275085601681d1030e16745c081a58c46068601681d11712061c375802f1682152419981d3161216344a381d7154625240658189250e1cb44358863071a1e6c44c81a710a6196432d85fb0bfa2e0c5ba8b7f042a1cc2017c2ef03a200b44a38949030e074c0d2802f0342166c2cf8b850f061e9a177c1d1005a251c4a480cb03a61c943938c030f4e159c5c6402f83a200b40c386eb0a86151c5c18b7d04b6176c5c581d1171206940eb8aa30bc22d8c01880d50ee200ba12dc1d103ae2a8c0e98b090b8e0194036879716fd06960e881d7154613142618b890bb62df20d0c18703a2074c0168b090b1a075c55186eb038e213c3f585bd11421ef4803882f218a06845c485dd0bb62d8c5be832f10d906860c381d103a600b4584858d03ae2a8c37580cb07da171c31c82870342195c385872d10a617ec2fe8b7f0e6206945c1821516ea0cac632886d00ca1e5c5be421583a2074c584838d042a0194646421587da171c1fb825b093207b420a85e6834b07440eb8aa303a62c241f683f70cbe21445ba806504b6077c0f68b6300620cbc10a41a183a2075c55181d316120fb49518b8d0e1619a43358b8316ea0cac1c2886d164d00b60eb81d3030e055c54a81a5167e131414381d103421e9c01685a10196080e38a9125115906960e881d303421e9c392802d03ae061c0ab8a95123a246c2d086eb019607540c487150e5a1b8445588af1162162c679906d034a2d042ee85db069e2c720d2c1d703a62a540e383330a921a9442786f109761fbc59c82790c4e2ca20d0c1d703a6061c0ab8a95123a246c06581d103422cfc31286231652030404e901318b506860e9818702ae247448d86eb019607441f281d503422d0459b8783166604bc0848c690e324ba20d0c1d703a6055c54a84c5050e) (ReplayFast.packedGroup 6 0x4cf63c78164a67709c43195339878609c2585cb0b08254cde64c8b0b9616139299ac3571ec54cce00f8744a66311d411e90fc9fab15b47ea532f8afe1b92996c29b05320142995c46b20414b46250927d25a14ca61df81c08f33145c3cc532788ca3f62992ce492022391a991c5d71c554c862eb8f00a63f145c44d531d894202aa3e0c7c104bd4c6e0c38bf7027110ae215889aa63341b40c353179fda2e4a98ac4f5162940862b69021240f13d49034d91802a004c6c8531380fa1d7c3d85311844a440a961c23d1f9501ee961807aa61f13d4935530d88ea45ea985c42f084e3fca984cd8b00263b02398c2970e614c1e02690cd00a54c1628b8e1ca6070aec5c953019e0208f46ce52ff8eca029a97ec1650f221f3a97dc2dd24954bde00e80271a4d4bd62eb8e78a5e3008c974c74117254b9e0998116a59315ec23152c58dce332292bc01d24ad4b0e10680c500a14ade0118740a54f145c951c02721714a3606b8090a4fb008c3a2527b8dd246aa92dc225242547ee8fd8c98a32f007421b9196a4af009c68f474389ea1d0a928c04f248b0134219820d21c5486628b90b8a4270c4410451c3844a470a907c7d11129480e013851716fd2e3e21b84f5171e1042414c56d105147fe2b68fdaa3bb10c43a28800a3af145c88346078c0e1fd28d7c0271f99468e1468376a2bf146494950c1a182061a8a9c3c90381449e231845f0ac64486232922ca22f0ddc2e1852ca22341fc07e50eb832603f2874cb6d0cc9434e14a829b0129431e2c08462a18b02448908096a14b0e5c129508d85b642061cc80fca0ff0cfc2a9902aa0d316fc258504383a6075c0484ffd830a058a633c399072e319c7fe500384460bcc1024ffd87d60e641cb80ef01211d5e3ab87b09fcf009c3a04cf3871e0b6a670c56d2045336e2b592b8999307ac3d6c60910961eb2654cfe709c5329621b8642991b09ac1054c7f844a0394223805098d30f2c34c4c67812e134c0484c6587760dda631c48107f9316e1059127040d315e112820898070eec6014c33a5aa0ff2610c2f9248a0822601c3bd0415300638c86dc97ff08841044bfb879218da5f3c6490c5d2f96049839d01292f8e1e481c497c307540e980fa97bf0a340774bdb85ba08125ecc52307f92f566f98bc78ba637f25dbc1e923fe1eba5dad1170ff5221e3a88886975b093c1238376975731642e98c50974f1c3434c4ba5909a19925d1c7470fa22e325bcc54d16f12e7e15d8b8c97331c6434c4b938f621f3c5c6cb8d03d12e3e3fb8feb24d51d0e15d801509c61d0c41187a90fe207ac3008c98971b08348e182a297170c1c1564b8997ee04ea5c3c30505592cf638c8b3c970b20b43fd84e3084a10425c1c50d0ab203ea5c0c69f0cc92dfe3a2882d11352df62b6845696f717547064b798aa604025bac05b0952120422f4b7382022dbe099803e96cf14942764b658aea1ef4962846296c71fe464c4b3b967637ca5afc56309e12d762b68fdc96b7204c22a4b59804a46245aac2bb21d52d3642687ae968f15ac5a1d18d08d62d068d187f4967f1aac34b4b3d870a461a59dc5d71bd52ce63e785630ff2118459bc46519312cce28b8a9e965f16040164b2985762c9e1ab856f1fe12c7e3268270963b1d1441692769617158c5854b15804e145c8ac4b0b88ca1182582c237012d2bd6232843322d920a641484e487f307341fc4abf8432336a11fc543047d19060e7864095570eec8694aa38bda423254ec1c916cd2a562cb8bfa926310048eb492f80b230ca3c3c1cd0f0d21e62cf887887a30e9c1e84469839e11a248ec37b23b9243e92b845e914700b463f486f839a21ba1aac39106a9227601392f090fb0cdc946487383b24b22436c00b2221062e2cb818a90d30e2c8af48538e4e21a20c3c549030d21462cc92a2907f142c20d4835804649ea40cc44125851fb62a4927c8fc317b482147d98bda41fa3dec5f724311eee2cc88528f6f0f0c3f047a7878a4b9a3cdc3cd0e411e5e1e681c48f2b48bc93347838aa2484a3bfc3c124b51cce2b1850f09e11cc626680ec8dc30e7c38446db8c8a179234ac3e307e20c4a314c26504151886188820a8b6f0c2415645b18a8a1a8a2b4c28904e1105612681f087a30dec190873485e304e417887d90ef90d5636d836e830f0ccc351402d83a2074c370818706aa056c0ac87bd00590d560c386e110a2055c0e8802d128e25248fb423f827613e4417877e8323004c8bd418783a61edc370802d0bf2074443692f502aa061c0c8841507a20d542b486950a9208fc39992fd10a622743c0813b0dc221b40aa81d103ae2aac97a8187032210541e8802d0bf20d5411f92fd0e66214c450883f1726227c86f803116ca177c8568796847f1b8443692f502aa061c0c884150ad21a542a481d103a60eb43d383a916e6075c555837f005a17e40e386250f2e131411f87310c262e6403685970b6221ac3b88819109e034423c84a30c5a2e7a2d8c1d703a242b4555423f898a01ac11f906910c618fa0c8c1d703a21b844368155155600b40e9872b0e4e1e5c5d4860d0c1e2e6404c806d17f9061e0eb81d10dc221b40aa8aab04f20a1c5b987970c4a075c0e886e110da055455582870f2e00b40e9827f0e6218445cc860f25fa1ccc1bf85f9030e214c450879b032110560e886e110da)) (q (ReplayFast.packedGroup 6 0x15b42358fd524562d7440784f30f9a3fac9b7889b05660452233c6a709ba08941038209031232ec16e830d051e119c90e86ff222d152e26e86fd2742119c27982dd166e0824112854a86a3084c1a88015001e499a2a5cc15232a34da1a8c2131672152c1a892670a9700649d9882886a3084c59c8d4d044a082416e8f5f10fe481a109c1a31672084c00a800f06a2152c1728eb5277a35022a5c56d08ce1bf42a5846b1faa338440784f30f9a45a49b7454b9dba4ef46b74467a7424ac427982b31fdd0d46109800f002a004c59c83511e42368475a8d41265608bc20a8f1e86a30b9400a801316723d7c9959207105a1f4415182b31b5e3d7494b8ec28427041459c81a304260d44353829f16fe20a428784f30d2e1a6c9b7871b066a0c4a1a8c0251df50d360ec903884272ce41098f5f09ea4cac90388291046009400c87f11d6a3c7c6a08413045e11b420a8da0842715b47af84f5240e0aec41488231fe24d4c00c87a910920d441a68c9b193e07a40f58665066209f410941a3967215b433d8b291ba207dc363800f1ae60d5c0d18ba71ebd068e2b6835709ea481c8108fff27a22c9c82b882308121c9c32d8a9f0392068c084854b0bb2119a363cdd10ada3b646b886c709e64dbc9eb82d91dc51b1e3638829003235ca76cc56d09ea481c4148827105a00643c687d1279a35ca6e8c56d1db2003c6e88f250d8e13cc9eb4f25a74e3b8a6e8c0131ebe13d49959207105a1f4479282a705460d5c15993cf1f6e4a5c6e84f25820a0b949a38f2527463ad276cc56d26fe3b6427a92071052209c41680250f1a1f449e68f2496532ce42b6801527ba2ca46b88fb909e64f5c7b14fb98d8e3d8a594cb291ec535c67dc8357231e35c4112820905ba2a7c15387cf0f224e0c3a053dd802a4f7476c937f8ada4dfc279936f05664d4c79293d786ae4f5a9bfc6c726fd4f7600a84f516524dfe41480251e493b667dc937f1e412ce676c8b391eb12cde2f78b36a66f0acc5c64b0b905a1fec58551cb8d56487259cc5f70802054c082829f09ba2ce435385d103b61c6490e86990d2a43e435387190d320b7490e850f053e4dbc9d082b307360cd415190331146472c3e74b378d4e1bf49d092b105662cdc16e869b21f315342964b37802a0a8c87c87cf046e1fe459b861a96731c642fb84010ba207640028f5f09ea3d7c76185f705762ce41a586e50dbe158c373882a96730aec7f88b391fbd3eb641687fb266d3b667b183570ade4f7476c8ba79f5a1b1e35383570ade49dc5938827105a0acc44787d125620a9c37382dd174e1b1a7d6c4f327ad256e0cf895a9db30d5c7d68ed909ea49dc593882d05661f4415381f305ca086c78d53dd86ae15bc0a984dd080217d42e8829f06ea160450553a386ae15bc93b8b27104e20b4159878d0fa24a5c15382e51b42043e08793a29db33b645948faca7b7016c59253d9820a1cf43e69386a7af4dbc9d082b30dce4f56152920f0d914f4e0ed8bf388022fca9b2c6a726de1a6c34b833526c935ce77187951ae54f462b7835724ee20b43e882a70226415a9e7cf251dc62d547dc53cd86ae043a9e5c6fd20a14f262e98f46a78f14547f953c5804237829e1c5d31ed54f062e98f78a77f175c7574ff3802a3fca9a4c5f726914b262fb92c8a77b0b648d4434984660d225c4cb890d494eee0139180a773052c1fe53b78ba63b329dac5d30bae3c12933ccb71d86499c6a653b389ea3d7a1aec7dd06b94ec62a6869aa75f0c34134820aa75b07240e68116a757009c3a253a99d7a46a46a3522ba45646329d3c2d9235235ca9d2c5d31efd4e8e0098744a7431a9c3385347a68e39829afc7cd11220a949af86c8a73f08bc20a539d8ada3db29cdc5ed0c353ec62b78fb0a7331bf430a5397852e03ba9cac6450bcd457619b83149953146427a8ca922b9460628c82e90e7a42e43bc87cd023e056c8c053938dfa19e29abc57f00594d4e0129356a20b003c8824ded804a007c6f6533f804a4d4a8c7c019231e1cf485c878d0f9a4cfa597c343205520de41b8520965313d4594437187ca0fb41b88b2ea72315b4797538f8526429260dcc1b0d414e361ab938ba302007c8c453899c560ba47825387854a0a8c1ab8e4905ca3c1a741c2e91d054e161598fcea70704440b251cb8ac6472a9c0c01f033e4de69bc873ca6ff0094172918aa6fb0acc9b7537b8ade0d5c99ec01f033e4cf439e52c585664b129bcc779023d4dde3538698a6b70b749ad53758a3242e29b9c357054d4dc680581b30ea31d44458536f8d4e19da9b6c2d9069e07cc11b86090dce178433a536b80264c329b4c6a70d2d4d9e40892658ae211528c5c35723151b8635381f50dc219ca8cad195043607cc93281f0821f059408782a6a6cb0f1c18952bf843607cc0f892490412081c94c828904ae0f0c95f9274a6c717d42e84e839c360b94741535f8dce4d7a9b0c3571d9d4d7e1598678968715b45a1535d85f22ffa9adc34b054d4d660108744a6af0b94899535581c60dda9a9c2e52315201635188050871123624683fca6a306641bb534f88ca48121c2c57b07094d3600f8740822b045415152fda5fa0a9a9a5c3e304a52d065a08412a69315ec23040ff830a03fa9a3c2e51e3d4d16012917a8c0f181c2095343873e1b7a9a0c0d701254cfe0b28113054d) (q (ReplayFast.packedGroup 6 0x142e684330992135421e844708be179477c8d3b22923bf4106801d08d607a43218f010f5613cc30c875520822dca3d7c7fd08ca076c0ec8eaf1e06077477b82bb000a173434f87af0992135421e844708be3be48a48efd08d63c0430c8615046e1b9c0f58b4d969a198a3d7c6ad0ffa11940ed80050b9a106477c87af08be3bf4235846d1e02367432886190bce136c14980e520f11ebe0ed81d91d5e1ff423284191df20054356869f1e063bec0ee8ef70576133426585e7041a2e040f489c30f5e101c5d247fd83b63bec0ed8f030ffa1ab40ee8ef703b23abc15d85cd0c962d8c26784d3098e179c5c089c31396107c4e8868f0c5d2e0610681db03b23abc78181dd1dee0aec002904105b60fac1cc90790122013c6ce813d002238ac8d781e896c7076c0ee8ef703b23abc78182bb0b9a271c51b82db072e0e6c30c898f147617f478047fd83b6076475781dd1dee0aec32585e30bca10cc21e8447041a3be48a487488c0711440ed85d31e0a324c2e681d90d4e180c279936f0ffa0ff426484d5088e1794319833d051608d23fec1db0ba63c1430184f326de0acc35384510866077477b81d91d5e1124220854f22923be434d840f05ba2ed2301c1db08a2324c3018441087a0ff2301c1db1df211440ed85d31e0a1a9c0ec8eaf19321fd442587fd0de608342f286390db63c0430186e70ce215547db4a4199260ff23fec1db0ba63c1435384510866324c0ec8eaf000a1734159936f0aaa14142858eff1df200547f9922d0a1e158c90e8f0707fa15ac96a8efc88a3076c2e98f0503b23abc22887fd034218e43228f0114820acc95886e7107e180c77c8b6310b529060ed85d31e0a1ff435385e9041a114415f81d91d5e1bcc2858ef88ffb114415f81db1926077477b81d91d5e3c0c15d8b811df210643fe89c3084210944e5922113a11ff60ed81d91d5e114478181dd1dee0aec5c08ef908320afc64980f70a0e1ff419e82db07d608d402784d307f91ff60ed81dd1dee076415f8eaf08a23c0c15d8b811df2141c6498fad0bcd0afe0ed81dd1dee0764757841b1df21ff42e982bf08a23c147818a1d0576108421289cd148229447928b8199321bcc3fb820d109a2e042f44f2583b63c0c20d8ef91926077477b81d91d5e11947928f010e8611ac77f8efd0a4612a41fe4f258b9a077432285e7208218623fec1db1df51146792850f03b6076475784f308363be400a81dd1dee17342e98f05057e3c0c15d84f51dfe13bc29485230ac638ac0138fb90bc6179c34f868f041a18bc0f4849b0f561ec43d787fd10221f344268431054a198c203834b0dce114436f8efd270e15dc73c4fb983b63ede6498fad8c960ff215fc1db0ba63c140ec8eaf08363be400a8c9303ba3bdc9d081a126de1a9c1cd864d056617a4106833d03d20ddc3d7871f0f9a0afc34c4f2583b613cc20d8ef9192607742768eff1df613d42e98f031e0a4e849b281a126de1a9c1cd864d05a61a6c18783769e43076c00440a9a03202a2775c2cf11193b8e11792948d8f17d476e85d70d8e00547614b0b89ea2c2a363c5f50d8e3b760ec8ed98802174275ec19321891b1e0fb85d70d8d19063958640953b1c9454e4dd1880249c25b2c5f716c936860ed91b49ae701849a44d7180c24b225bac5f516e932a619e82348d8f04543638d710bea006488287450f9e17546544d7180c23a2a5acc19302f51dee19f82da8d8f1b1c03081151d151b1e76184010ef6002208ec11d0d8e0a8a3bdcefb0b9a041414f802516b21dec28785190e8a3eb42798f5f26ca3d823bdc2e5004a1dec27982e5004a4d4c363913a9a83064c07d477b9f5a3fcc8fd877b0fa212f408e82a306561e1a654cec31df63d845aa8fad26a63d7c279937c993f00549014c9b87220db260ac433269d2e9e037803c9673017c13684af0382030a58ac563267921fe25091d68b7b174c775454b8ba6355a08ac5bd001e00542a58467167216f400a80130a96045401385170f2a089462b82dd10fe4c7c762487f904a417408f811d026601346c580d7033e379a2dec1152776480c2de8b391ed516f65d381150b7a1a9c7f38b150f9e13cc9b782b310fd2e9e08a8b392406009c28b90b90ade3db22decb39022a480c2de4b398802152c59bc1db26c5152e08a854b27692ca62e98f04964f174c75e454b822a152c00785d716522c9c69d822f03e60b640098d9d1e063bf420a932b1e012ca608a854b08022c9c0ec9362964f175c00a8eae8a9704542a586a7004e3f9c58a87cf09e64dbc15993d910ff0a8c16e8b988d8f0acc09981008a970454901854b0b7b4c547b4454b962a13d428b80272172158c1098f0305ca4e046fd42138802017c00485cd0b79045608a800f002a499c1094467981e4654698411584260454233851905d24e048c080190a96353428c8105053e1e54112820718ae0f0c18b92990d6617a4219867709e63fcc761454b8a9635322ecc40103b649c22a5c2130f2a08942a58ca91d85152e8818e0a88cf04547b043519f9a4432109c1151ec2175477d41a388024d8a08ac1051672068c1098351022a005400786a70ada152c2358fd508ce33844048d3709e6215c9b69230822b0d4410981a3167215b408281150a961a9c00c910516fe20a43e7850f09e61a6c8e4936e8a97152c2338d6e822b) (ReplayFast.packedGroup 6 0x114464980050b9a0ff47f9866b203243a422f8bed223b13442f150e98992408626585e2a033180c0ed8eff0afa15fc367816b0d2e04ac7dc4ff383b6324c5c4860301fa0ff427680050b9a0afc5f684d50992107430a845f1df23c0477e857f08d6064c7f0ca3b10e617f451b4b899fc214d4228865703b6077477b8ff309da148c29285530a9e3bec18c9389107e23c44f089f51df20ccc21b8b889fe73f845d286030ac611440ed81d91d5e3bfc7f9850f0a9e139c41f88231df21ea400a92a903d13fce0ed8eff08a23edc1698fe10ce2180c0ee8ff30d2e1a6c36783c70b020c4c0a080fd02d604aa7f9c1db03ba3ee40a090189fc311440ed81dd0aa21aa481084ed21d13ede88e8676974b11441598ba51fe6142488e4ba59fc2076c64980050b9a2e945f6925508bd2e967f081db03b23abc7db8ef9002a180c64980050b9a2e942bb8eff07fa0afc27984a9224d2e967f081db1f6e3be45d28f0703ba3bdc159860308a2324c73c837506ae27ec8c086790206281486e840707fa11fc4ff51818a0a16027f0cba50c0611447f085050af93f860ed8ba51dfa07647578fb71df20acc30185630b0622346ce846d1fc145a62368454a1d33ee477f4fb783b60acc2288c93107e142c33b841d0ab62fb25d2c1db0566114464987ab0cee04042af8ba51df2106c5f6841c974b076c22882b30f5619e433b81010abe1bfc0818c93000a2e940cd90e91dfa2d9477f8fb707f943a60ed81d91d5e114415987ab0cf21bf478086030ac611ac7f0c45510121fc49028433057d3ede30184dd16ea15fa5d2c40503b6114415987ab0cf21bf478086770c0615ec4468efd092e11ac8c047ab8c06158c22881db1926076475780050b9a13cc28585050a123be477f801509ca48b4411882d08ca1fc420884330f563c0437e8615174a3bf42368d9d07fa15fc26c819301252e968d791268f57076c0ec8eaf002a324c23587ab1dfa0ff477d84ab24fa37aa301c45103b600142e68fb708c23bf48b48ba521d2142c2828ef91dfe15ac7838fe1056619cc37e8f0108d6180a7f0c1db000a17347db84611dfa43a42288ba50a0a3bfc2b58f0703ba3bdc0ec8eaf0a163be400a9169231e19cc37180f9069647247f0518f83b600142e68fb708c23bf48748451174a141477f856b1e0e142c77c866f0dfa463c4e351c983b6076475780050b9a08dc04b861b260143a67db8a35174a13cc0ed80050b9a118477e845103b23abc28585051df23bfc00a846b09ca3c0441187f1082210cc8b4872c974b45a40ed80050b9a3edc2308efd08a2077420e86710cee3be41cd91c908da11ac6ce8f010dfa43a45fc8ba5077e0dba874c1db000a17347db84611dfa13bc77f845122d219c420e8ef9239211ac78086fd1e0e15ac0ee90e91ded47260ed81d91d5e3edc20e8ef9002a45a42288677056619c437384ef1dfe00142e684611dfa28d42b5856d1e0e39e437e8f01199208dc11e91fd1b3943a673c837521d146be26583fca31f11ac780518188a2076c0ec8eaf0cd61bf44468f011b3a08f4439516983b6114477d85d30d4e3c12874c3571415051e0a2814720ff17a482bc5e3053241e2810c6b50abe4066096812b1fff0f1418a46c58ad61b127f9c4510566142433b4ff18a120ff27f7d2d5215d3ee60ed8e2b03ba3bdc7828319271214644f54fb783b6119422886038c063bea7d6c3751e4b0dbc1df817c974b0014520c19302f9190e91d841c88a31144321854f14812d8e27a8ff290ef15541fe464390ee11443218b63020604042ae8bd096c721dc0ed84ed1dfe07740ec8ba505b60cd41a0833f16c604b434d8e2b0a323c125d2c4510c86076c649839901fa15741fe4b8186ae3c1a5b1c1db03ba3bdc19a8341067e27ac096869b271121de2288555148111460ed8efb03b607647578b631a76077477b8f03057621dc4e1843708a23be25b1c1db0c86324c5c08ef91872076c5c08ef9083613cc43b864303b23abc78181dd1dee0aec64989d11df62e9477f85170a2a38ac7828b6305ba0a8c3e388490cca1a7c34b8507215d2e9640c83fc970321dc32181db03b23abc78181dd1dee0aec6498015170227345d289d107fa15644778053041a2edc16e810d16c638aa5d2c8771702076c0ee8ef703b23abc78182bb139a15345204b8183b621dc3218c9309e64ee4080487783b63bec0ec81dd03b62ed416d83eb1d5e3c0c77b82bb170241e42f4869f174a3be420d84f301ee140c3328eff10ea21dc7f687d124d6138c1518e2b0a1e486a5d2c1db176a2e040ec81dd05b60fac83c85e90d3e3abc69d800d07323c0c77b82bb086e2e9407e84f321d210425dac33d068217a25d2c1d903ba076c781833f01ee0b6c50e83eb09ea41e477f85e909da154435c91f520fd2e060ed84511df22e040ec81dd03b63bdc7578f03057600142e68053041a410411982db07320e6c07e84f30de6119404b861b1b3a11d47804451883211942284b81829629060ed864314812dce4e189cb083e27425b1c12d0ab20ff23fec1db03b23abc00a800d1df210fc69d464383b6190c3d7cf050ba63bea3d5c1db000a173423284191df2117c3d5464383b600142e687fd08ca1ebc32185e30832132c3288ef908be3c043d5c46b1df9190e3d781db1e061ff42328efb03b23abc0ee8ef70576))))) (q (q (q (ReplayFast.packedGroup 6 0x72c0e482a30f9e1e4408d8cd303c631743bb817483c707340e581c9027a23bc07d8adf0012059c0bacc6b06ae057208dc2dd02c232b40b98403039a073c0e4811b18ba04f447780fb15be2a2400480ad00fe049c0b3923f00c5046e15187cf0f221f2482e81cd039607243bb811b18d6143c3c54173856605846568403039a072c0e482dd03c62bac57080f911c22b2c3bb8c5d0012049c0b9817523722b3c56c8cd321921b0456d4ae185ba058465681e315d60cd415991d101fa334c1cc8ae10eee3172570c0fd23a207340e491f515c2076c7ff88e495c3064c20181cd039200240b6816721562b845748cdd0d821c1c5764777839a07243bb4aeb856607340e4813d18ba1dde3bb8025003e0afc8d98c4a83c70acc0b08cad0396072416e8c6b03c603dc277856302be1e343e582a283c705846568c6b056607340e581c905ba078c56587a705461f3c3c8878b96be057a0f1c40301f20e640cd81e30f4e13b20f1c1cd039e07244728b1a82c30b745758c6b02c20b0416381e30f16066c0e681cb038e073c0e48acb15060f1493c80dd06ed1e2e0e681cb039203dc09e84ed09de317428785630236417c0af41e38596320463581dd080607340e581cf03923f2462592790f162b2c54880f7027a01142768c5d1602002428793810102078c581478b83ba100c0e681cf039203cc58d4789802a32c20b0caeb18d6077420182dd20e60d2c0b084ed09de040c080850f0ac60e4c0cd813d1f92317485d8c4a82c32bac58b9073077631ac0e581c7039e072416e85030a0a32c4666816109e2143c3c18b09072a1c2c3c4878b23b23a7c5488149027a0ddc62e80dd2702312a3c5c1dd080607340e781c90f1603d458dca85163301fc004478b8396071c0e781c901f62a440a493548f13004c00a8c2f252e32020b0c503196241cc1a581dd18d607340e581c90ac605843c5878920ba1d6c58c8c4b1f463e9c07d8b1b027a4b6c62e4fa789fe07340e381cf039203d454280e507f92c6e839834b16353e8e0ee8c6b0a0632c40e481cb20e60d2c0b087890eb62c646258c2f23b2004c58dc0fb027a4cf462e4b198806072c0e78fc9001230bc02f801300f23e8c65e4b17a0e6077420187a724f213c47e4921723b204f407d4aeb83ba100c575907325e642640bc8cdd09e213bc66687830e0e41f4584c1cb03922c2407a8b071632196c58b4b09839a07248258ade95d7100c0e681c9058e0b3c1548ccd1f4e15e43838cd322362c2407c80f309da2b9457687830cb22baa584c1cd039607245658b09163203dc35f84ed227a2c6a88dc1dd16a13e9e15484f109de03e40bf818100ba48d25e4c33917913e8e0e3846d244632c27d0c56d25dd3cd602d904307f9319619a8c649e5315fc9694ef185ee0b041564ee584d649b2752c2ad20e60cdc2e44259827a0962750c50509da4dbc7db85308eef0a8c3bb81169d3f066c07d4bc98aa62f22742c43d0bcd3a06172911a9cef03a4118844700a939d673a8e770ada15bc7d14e779f4e15c47d04e759d4a3a842b58e9e9ce73a0473b8e750ad639ca740cef10ae215bc7724da39e523c5423a8da29cff39fc79a8e810ae23c9a73fce850ade15ac73f4e85a7223a12893c4590b05432e294830902613fde7fb811ea0330cfc0944ff182f60f148044fb9838202ea5d2c37b174930063428e26974b0ca43f14b89816606fa5b9c29b01d91ff691b90728f570f0c14783768cdf186430a839f0e0d180e2a68c3288a317cc60042bf83b217340ed8eaf08a2180c2b182bf09e61ff45c48ef9002a2dcc33787ab0936131c26586151e0212a477e918d08d64abc3fa47ab88a20afc5d285050f552e960ed81d91d5e2e2477c80150ffa16fc15f84f3174a324c00285cd08be318c23f84651b3a3c0464c823d21951eae30187ab057d2dce0ed81d91d5e2e2477c80150c060afc2798ba5000a17347dc8efb1fe22dcc2748eff224e1eae3d5857c9fe3076c7dc8efb174a272c5c48ef90ffa16fc64980050b9a2fb426a84d708be271c4ea88c11dfa11ac23684a123d53ee67dc87fd08a2132426581a09f73076c3d74b89857e142c22847fd857e11440ed8c931fe10afe0ed8c9317120ff430185631f72143c0ed82bf1dfe139c41187a917122e9422881d91d5e1ff480c81e9041a17a4353852aa033180c2b18fb90a1e076c15f8eff09ce208c3f887a9174a324c0ec8eaf000a1734219923b0992111c21e84d508be34ec77c91811dfa435c78042bf83b6324c5c48fb907fa076475786431df200545d280050b9a40640f58237057e48ec26a84d70c320254980501983b6406477d5181802a07ac0f48237041a186491d85e6a033076c0ec8eaf19263ee43218ef9002a1ec47f38e2b0ba614a47824ff386ae4d7a321c64308351ff60ed81d91d5e00543fe841b1df13ee60ed8efb1f72076c2768b890c0611446498b290d4e4e8434b86cf07fa12a42be4fb983b607742768eff08a23fcc9b28fb89fe7076c77d84ed1dfe2e24301856308a2324c00285cd2032139c28a8f051fe62fb422f86a7274215f436786969fe7076c2768eff1df6180c2b1901909ce14547828ff3174a11445b9833f0d4e06842f48299027a41e280cc1db1df62e940ee8ef7105a1f4415182dd20321144353869aa033076c5944ff381fa076c27681011712) (ReplayFast.packedGroup 6 0x11941f683f704a6121c3088ada959f101411b84650b8e11342488493049a18445678c8295bf075c0e88ae0959f2b3c56f4ae184da02ea56fc5c7080a170c22585e7041a4ab48714add8ac60d2c016492f925e0dca56dc23719162b3c6458c17080a170c2e3844b19c610dc871820d0bcd2b3e0eb81d524a12b2e0a0850901f92b1e28383fc8fb71f6c3514a8d8c52082c1e48376951311b45a0412f8ab204ba542c1f3246607d24a9c56319b925262ad9182928f13c492684ee927b0c1c31448f58aae13b2473c5530ab213b2471c21b03e522d614b80f0914b016402d8582913b0f1409681be90fb04b40e048778d361c82421c6d10f350af619082a1057916ee2d286bf0e26229437b45b5898e124a2b9c5731d4e3ec47d545738ae63ed42b88ea88ae715b42b58eac8873113c2c487eb108615ca1edc41f08710f5620f84a6840716ec1ed83d50b6a080a3fec28b00991e2e0ee81db06251e2647988f500111e0e1ce82508ebf0a4412841c78786468a0bac95312a200220afc93b127a002208dc94712920022074c08b033501fe26c8b7280ef05d462e813d00fe03a427981cd0396073c0e482dd02020acc16c82cf190232b415187cf0ebe046c47288e7150a00243c18c2f002201e403b8465046e08f4663841d1962101c2368ae3197a135c2f8805f16e6186208dc2dd00fe03a42798101059e32b415982a30f9e1fe416c8c8105ae0cd407e81c7078a078c1bb811b196200545db820d00a6013421988770536103c617846508ea11b46638cbd0be2186208dc83f087e110c0e383fc81d303a4667817518ba1e2403f817518ba071c09e88b5020214243c582f90616046c1bb821d00a64a24026411b838e05d462e878b05f20b74656811b198603a466787fd190204f445a80fb0616078c03f81010a1632c444e87cf054e0d2c43e8c2f07420654635835719a6238c0938acf039a2bc448084e3047a3c844138cc70f1a057c96948e3839a07240958add0a1e08f48fd8cc708ca414244ec11b198603a444e8cce916b0b74656811b198603a466782b305461f3c44ecfed159e138a3fec07f05b22b1c0b942cd859a1ff23c4c3050f1121f603f817518ba07340e581c7039e1e2c17c830b027a21dc0268a83043a4d423c5c0e9199e1e262ea8c908f0707340e581c911ca239c58c8aca89130f148ae40e980fe05d462e811b198607340e381cf05ba0c2418882fd061e32b4648813d01d2320424487831896008443b8a8d0f16142c3c4487781c6238c16b83768f1707340e788b3116a0024843805b18d63e8465e4783827a07340e780d700ae22cc45a80088913071c648813d01d232040e681cb039e30bc008848905660b5c15183770f9e1ddc62580dd151a03e4541477780421d02244c1c7027a03a46408c2f0022324408080fb0a1632c4244837707424ac2244c13d01f607340e781c907d63a7c244829711662a1445a907a8913014c026843301ba104462593590ff5078e1ce837705222272074c2d9069e07cc07d824524ea0a448ea407f999a046c661807f09e613d48ad8cb080ff05d462e811b198607340e581c900fe0c24667848901d2078c3bb812715ca03e45654777839a072c65a851515ae03e457e448982ea317409e817518ba01fc1848ccf0236330c0e681cf03922a140938acf151d03a60ba8c5d00fe0c0417a81c703c6040407d848906ee03a414b887700a512261f585c920e507be976882683c705d409e8c5c80ff33340ba8c5d023607340e781c9195a04f43c582b30576040407d8c810eee04ac4738a850f06153459281ef161214340f1805d00fe0e8438590cd01da122420c477782ea31746668cad027a1e2c15980fb0576320443e81c7078a2a2402682270eed2a2607d81c703de1dde3bb837683df0a4c14b81ee91c7447c9aa478b82ea317416e8cad0236330c09e878b19220a8c3e78fed09c61394287812b05ba32b415187c90eca07340e581cf03922a244718a8311c200240568c4b00420294053825d093632d42508cbd00c217d456cd2610c6d2a262b182dd195a0a8c3e388490f9a2a2456c8bbd0326059c6258c2f00421cf40098011196241646404ad98ac63334635856d0ade32f466985f70dc61b9437383a124c246ac0cd870b242a123c6584a8982d20e4c819478b82ea317408d8cc305ba0c1417c83110616333c6568ccd027a2a243c58acf8a2a32d23c5c78b09c52a260e384f3020203f41cc82db06ee0864644889d852601323c5c1c7105a1f4415182bb232a32020bac11b19860b740ba878b1962001c00281cb039e22745448025003e324462593d31f92017465e8c2f18d611b42b684550ec201e2544d139275922763c58cb1002a004c6408c2f235201641658c6b022a32b23c5ccb5088a227482e882524d613cc20d41758236330c0e682dd02e63c841ff8cb50f2a32c401385171902005489d4173992205be2eb8cb482c3145c65a411b82c232b40b9811b02ea1e2c64082bb1d4233320afc563039607240b7815f18d51e2e0b991a882eb046c0b98161195a100c09e810101f6140c2828cb1199a0aec64081d9164a05d40f183c50eee066c7e481c28eef0e740fa41e381f604040e681cf03922a14095807f0f063a7c1d08b0882eb064c8d98061185e312c65e801308da4a4465a411b85ba058465681730806)) (q (ReplayFast.packedGroup 6 0x2bb2556c5712679209e5568065114a2d2465f8cb308da004c413856308aa204c5b4805d15be2d7c3a24b69914a32fc659846d08aa204c0098b1b26663132413c82709de31342798b1b003e45ea5a4ccbf19aa33142b58c24914b32cc0098b1b03a2074c4528b2b00c233140be8563162a313400f9219196d22964528b1580be49ba452cc6d1966004c4528b1b07da0f941b98c4d162a00b2581c56b26e92a860eb81d103a62da4581806d15412b0e0eb81d315862eec0358b4897c3074c0ea8acd00da2bba413c3ed07ca00b44138372952f40b461548a5955a0d2c0168563152e2f844528c13165630960e981d5196630c465f846d08aa20243f8902d01fa30946414c13955a0d2c54b802d17c2229480482dd20e60acc2b18b1b0b0632cc02f8c6d18623134009801f26664e045ad87fb0a1e13b4279902d19063f2c03a8c9897c30d2c54b84031e4207440e9834b02f600b42c18be10bea117a5f0cb1b03a2074c1a58aad02f6324c012902d190632cc00a9073005a160c60e82b30ac6126c2578c6d186231340cf8b5b0e723f2c03592fe96bf2c6c012802719392d6e00f819f23612a5e01681d103a6160454b857c96031d1458540a981521cea556caad185a0fb41f2836f005a0fcc0e881d3160205ec5af8b19114a24bc5f082db18622d6c009800b034a304a61bcc1d186130b655683ed07ca0dbc01681d103a62c040bd8b5f163222944978c31185a2d6e0168563163632cc65f8c4d08da4ccc5ad4c2d802600441a78c869603075c0e98aed160230a46184b0187da0f941b78caf15da00b42b18b1b03ae07446598cd518da004c1ab933d16023132038c0710e8130760eb81d31851301e00290429763001c8214b958bde43b25afc1d103a60184603817c968b00447e54b2b83a2074c2bb806102f906b684f81ac9637117462f4b1785762eda562cb17194d28fe94e803c904f07440e98b5e88bb07440ea812908ba00b451f8827195d0f6622283d8904f0aa45f0445d83ae07444138b0108b92ae600587768ecf002c3a2445d96361d9c58d88270802077486a83f7104e0fb422e825104ae2a4e2f88edc88bb2c6c1fb83e5241609c4413840103ba2ae46248c2d08ba2a4a559ca9b156601d45624a93880207745a28a929573175460e4a9383ae07440e98a9315722e545d8806b16552e5604e80a11729307658d920b194e175c67348279636482c2b181d103a60fdc1f281d5125e30742bf857d216e42fc02e8059061204ac138850f186e2bec27988270baa33bc62c8c43191243644074c898ac63222413c3f707ca09c46518c49185a1384413880d1913115422b849b152530de67685d5194130962798c98983b2c6c0e890cb24164af2605c01503d1301e2bb857b15592c6e51f8cae810f075c0e99043010e024a578c3ed07ca15d4016836d16122bc258cc05d15e12c0602f92a0947f28fc58c81d103a6075458080fc813324bc04c4b19853e0fb41f2802d06da07440e98a3f02fa0a7c1f2802d07da0dbc0028b0f8806404a584c3ed07ca01841b64b0189d204aa57ec1d303aa140c07e4ae1801a083c7e74adb89ea3292567cfdf001a4622560c3711ba22b6a558c563217128fe66281d303aa03f45f084f3056607440ea812902560b742878a3e955b0dc40e881d307da0f9457e836f152f01840bd461fa05a187a315c1d703a2171c258862b0175187e30f81d91632404c1ff840315491d9e0e881d51635187e81681d9000e404c1f68b010e12171c49781d703a62bb483884950ba201740f881f503a20fdc1f281d515fa0dbc016821b04e212c43b3812b0c3d1d9e0e981d509d203f230fc3f307ca0c4c15984ed0d3a1a6c279861f0d3e1a9c0d285e108321d9c54b8aad161e075c0e88a93018e2ae2556cc0b1822301c7408c1c9527075c0e88ab115822a4c03a8aa101462ab2549c1d703a2074c54980a315212b060e881d300de027c0368b0295632a640368b089533075c0e98ab100ea2a6254bc3f307da0fdc1f28c05187610dc61b47678ece075c0e98c2518aa2a5c560492f95c2478c567892f15bd305e2be817c959f171c25891e3159e2b840ec821b04120c1c4978b192026403c1ff8645257d2dce0e881d315da15f45afc05d02f92b3e570902d159d2cb628b851b19dd2b3e5af8b2d23c62b3c5928ae0965b2b848f183f307ca2cb25b8c44f217124be003892e96bf001c570892f83b224ba596c317238124be49785d096370c24094492f800e0fb41fb8b010be6095c452892e96332bb45788afc962f0b9466c4b0fa56a3142584c1d103a62cb404e8b0e95db0fb41f28aec960317b47f24afd87da0f941b7857d00592b6e1f683e515b52bc60e881d307da0f943b9922895db0dcc2c1802c95d715fc1b5857c95c32b841fb83ed04a2094c0eb81d301260014003805915cb40e45724ae9846a179a572c583125d2b8e112804c95c3116c1f683f704a609442478cb295b70db49ab4acf8b8607440ea8403025204ac188852a956f0fb41fb8cf486a3006c1a8445b8b8e1014043849308020fdc1f6825103b20f940048c8508b600b46e883728ecf075c0e88766865f4acc8b64087959e021c126832f164924be01685c303a20fb42e383e5125d2a962e181d303aa2f8407e82d90a191d9e5b88767156e028c552476783ae07443b34acf959e) (q (ReplayFast.packedGroup 6 0xb4647445d805a30e21fec02d18450fde0168bec87e700b45ee43ed805a2f5a1f2c02d215d0f66016884486ef00b41fe4371805a0dda177c4f51681075e27a902283ab3abc0e9c5d71d85074601692d517b213c20d5c00f171d05761849008810f0234971406783e2106430885e6805b021c0e981d700ce31040168059125e0242033c02d00ce2c6c0e981d50356017417780fd09e61d1441681d124d607441ec8067005a06ac02e82ef010e2bf43a2881302ba119404c8c5283a30f6401681ab00ba0bbc033808715fa1d043e781d503a603ec15981d106e2158c0bf834b19ca15ac67482a506d6335a1ecc067005a06ac02e82ef00c2021c57e8745105a07540e980fd09e62c6c675926b19c506ae0ae83e500ce2c6c0d580270e8a204c23283d90ac6115465f43e5805a2cac0338b1b0356009c3a2882d03a2074c0be8563104233120d5c1ab06e108562f791f2835700b40e881d30ac605f20aec3e5189a0f94177802d02a6019c58d845d0b86075c0e985c7042a30ec5fe83f30356057461f852d0a2e0fb43a2892f096230f44008ae709424a442188bc116a62b24261854715290fce0438afd042a30ec1f28b1b08ba170c0e885c7187e14b428b83ed096230f42508b9c87db30ec58d851707ca0bbc0338ab10b7108561f282ef005a021c22e85c303ae07440e983ed07ee0fcc0308b2b0b7214b42b18371042a095c590849b090e18ac5cb8b1100da2aa2243c087083210cc0eb81d5090e18ac30f8a8e8c572c6c28b8cc48c3f074c0ea8ad700da2bda243c0671636042c8ee4215810e2c6c548861f018e121c085872304290fce043845d0b86171c49784b115220fcc04f861f15fa14b230fcb1b1522187c08581d703a62aca30fc1d703aa2a2c41387bc8b7300b403083d885df2c6c01382ee87cb00b402e81d103a60f940be4487951601bc5f043f383a62b0c54c806f00da2c8a1f2c02d162a017404381d703a202f431583e505d62c621f2cb150ac60dc4016805d090e2b7c22e85c307e60f945b98aeb0a5a0c4c80892ba890f00b402e81d103a605ea1ecc02d03a2074c0be437195c6019c3a2882d010e074c0ea8afd19ca455c07e42ef803e314210ac067217230620aecafd010d00b60438afd05de05746738c7d005a33dc0338cef0ade22920aec087005a019c58d86f10ba633a45718745105a2bf48af8ce4805b0bbc955802d042a021c1b8815d0ba62c6c0339333105a2bf4672851909c613cc57d415d96360dc40cf808703a6075c0168c4105de170c22e853100ce07446738c4302ba2bf45969381155201b4063806b172e307c5b58ab7205a48bc562437185de2eaa04cc4a108a500b604c802d07da0f941b681dd22ce021a04cc099010d0bbe1b885f305de0774876808686e30fb41f2837106e600b21b8c08707fe0bbc22d8582862f15ac22a42ef810e2bf422e83f307ca0bbc189837108ba0fcc1f683f707ca445c80842ef810e0ffc0ed85d10bea021c1ff81db20262bb204ccafd0afd019e03382ef010e074c0eb8c410132123c1fb83ed04a641c45768c0722cd0bbe03381d703a6021c620892f20e240745764067810e019c177801100160f6460442ef80ce021c615800d07b23012033cc3105de40b40438afd03b2019c2438ac080cf002c60c8c11163611742e183f307ca0c5c2978c1f0a320ba4033448783b2321430f406783ae074c59a80671579116e2fa85b8865f191430b41078156442c9c04087810e041c659845b0b86171c1978f3509310cbe65b8aa1010e041c2438a971636009c659846503ae07541974aa18b8e170c22583f307ee2a8483c93949543021c2f88ed8952f041c659845b002a004c0078c2b034a3012043c5c7020e124c659808700b2116c5d88c0715ca1242543c2bb168922969538b1a904f01d454347bd83ae074c0ea8a8b159a01bc541415d9636007c39e878f02b91dbe201834c820f32cc08380150026003c3b780991856301449781a48133075c0e980988edf041c00981d703a61dbc6148a968edf209c57881070026005460e8aa51855041e58d83ed07ee041c3b780650f7a22940cf8a9104a207646e88826914b1ef43b78827020e35cc20088a515e2423c0ee84f31636007c986903918ed229641381071ae62c6c3de801f0ede01942fb83f303a60fb41fb83e503aa31cc5698aa1114a158c0168aa716112a865508b1a95a72c6c00f83e507da0fcc1fb8c7308c2158c4528aa18a2e31ba452c3e507da0fcc1fb90b918e51ef641381071ae62c6c1f983ed07ee0f944528c4700be48543de8c6f0ac64a9c63948a58ede019441381071ae62c6c0e981d5114a001402f8aa118a604546278aa781fa170c1f681d50a1a0b3c74f4aa188ba2bc484784f3154215d494d894695432c6c2008c49004a4dac8fb8c54914b209c08387bd114a2c5462948a5820e2c6c4528517162a3142452c107104e17dc230856316364a8c65b476f98623074083c8a5163624bc5488b5f1516041c0e981d50ede45ea548ca9115412a2e0e981d515a6075c0ea8aef00d62a2a0aec19f02ba2b745ad4a9183ae07440e98a91161a01ac5534a9183ae07440e9807500de2a425afc46d197d2d2620191f695c72c6c0128c931636006460781d703aa2b8a54bc015152d209e4138c37104e22960eb81d3013230c2413c8a5104e) (ReplayFast.packedGroup 6 0x2eee2ad8a1d89920dda35bcc6d06ed0f461e883450d6e314a01aca1d006a22ca50dc1dd143645e46944a1b83b6077462782ed1ac526964f281f9135d25a661688f087a30f44631477f86f640121f3c37b070e284a1e8c3d106820d1c1f3877f11de2eec01b88c109ae270a1f3c34518ee0d1c1a08345143625a419d89bf09660f4426b84d51182275414183e71182272c0ed8005134a02fc0fc80a11a190f9e7e3809b07cd286e02684d700a51dfe1e880050b9a0d1419d834707d20f8461e8c731f8e31f421984d7099e135405e862f0d5a10f40fd81db03ba1dfc1508f110ba63c2a3bfc5cd000a117c0ed81dd190600c450d88c511921dfc1b681771e1a113c4694c838b9a001422f81db03ba23ec3c488f906da05dc42181691906240a3bfc70d0b9a001422f81db03ba286c46288c90efe0db442181691907113c30a80931b4531f61a28c778c96179a61ec8f1187a00c426b88c292d30d1c4b48341020216fc3598005068a0cec1a383e10d5a11bc3258c730e4245dc7428fc709ae143405e91b910f925a60ec81dd03b61acc4b4846f0d1e31dc2ea8d6298ef0d041a381010b7e1acc2e681dd06760fa41f0868f0e42192c63985310a5645dc7e38129036a13a426b809b06da3a7c37180650e1617e463b82a1141e47ac4624c7793e647ac4614c738b9a192c31949699a7a351415d8d2e88df1734325862e87a31acc1a2834106760d1c4b486ad08de31cc1e8846f06ed31ce237834518a731bc1bb446f88de0d041a289690d660cec1a385510ab6014c6294c6f899231b626585e698cb13643174c5391d207740ec812d1876346468f82bb1a4d11be356846e92e71734317446f868a0d1c4748c6318a61adc1a0896906761acc1e8c46f11d207344b585cd03ba0fa41f0864b0c6614c44be91771f8e04a439584d7036a22ec1b68287250e25b486f83d088df25cc25988e9039a17344bb85a30a7a192c319897d22ee3f1c39584d7099e026c45d8971050e4a1c430886b10361dc442784a508de0342631c6b706ed317e1738c599c9a14547274c558bb618ba629c4cd099222ec628c03312dd313e17482e51a8d313627486788eff230c46f88d305421dfc4624a1b9436135c4654035806a23da30dc465000a17340ec823703c201bc30080950c36365257dc98f15f628ea624c9ef13a60a845054c478bae34da621c3571ab128760188037118d150e2a18547143931060aa8e18987f259c0f08984987b25ac01b89e0987725ac08689769873264c20f8996986f30dc4f5810912a930de085810d128930ce48f892b083e2492618ce311c6e14547194c2d91d207e44764c0983b6077419b8c089857154c614c64b06ed30960ed81dd22b91d460d787510e2519762d385ad14d10cb632e832d0d41308e2eb8f8c983f175c7d94c1d800a07741ba83bd157930662e68636963f2c7c3174c1389fe13b2608cc051ec1303e19c8c09878e0c52603c54d0a4a47440e04c058bae0afa600c28b04e12ff6367861497db15542a784ec97c317341bb83f70c8e1854367862e97bb076c0ee812b239e04c25ecc1db17af38dc5e0c5d71cc52eee0198031138617844b44bb1898e025253ec4cd0125276653e8a590cba27625d6c0051416055c08d4bab899e44725cec14b01f92e5e2ae834320ad2e3e09681d914ae294447e89e9021a30025c4c29120f12dce525841f144d227644e81c296d70e541b74b698f360f3429481c096a307645a84b658bf208f4238887296bf00548c64b5b83b20a441c8825096a70d0c002809701260a4402290788c1f0e7c0ec860f16a30a541294b35800a07747d64b2d896a113c2524b2b87220602592d339136d2c8e324863295d72bac7384b1ba73a3dd258cce8d0ad63a3a588c005251920c64188850961b00140ee838f1f592c267c2846d1f1d2bc65788dac95fb07645758d8495f707644ff8a3d0d7e3dec6dd823d1d9d2bde32c81a695e311ac6d84aef8bae15ca576ca13142219645024aeb9b0e08f47484ae780d601b44c74ae58b9a18ca3a5c59b09be14dc3a5884095c700ac09c44398b3a12d421c4adf800a0764049938f012d2b766da8ad79ece11b47a84ad3926a18044914acd877e46da564c3310d45034e14380d2958f140c50c4ac5a27a18da12cc1db08060c44294813116a213c2040c13d04b202040264ac3836a04aa560d0cb0a5205740bb84f0957b05f41c9836e956f04f40954221843a08841b846eb8be61baa559c4c7156310f420c4aab8832131c22e4aa98b0613c2553c50114312a962019038953302cc2668b8903860f8c1e280ef01da1efc54c805b09612a6626680ed01de143c09e84b10bea10045508009164a158c542845901fa10745e885250a4e2a62550c60308c2022c07e4a99857e2a5c2eb8df31e963d6c010801521712a5e9db8ec293cf27944f38008952312849214a198c8613b250bc4c909aa403a166ca1714321742016c02d0599190e0168642838f00b40e34a8f805a2b1a3d5c02d0f55180e0168602951b00b47f74a8b805a30ca542c02d243d24be0168c64921f00b454248a5805a2a320f1c02d03c51236016848c908b00b48ca4827805a2d92410c02d18c51ef60168bac8de300b493a462b805a2aaa122c02d0489187e016928a8b8f00b491d45c3805a48ca2dcc02d121d06a601681a8890f)))) (q (q (ReplayFast.packedGroup 6 0x1392052c0b917c501060208c0d00ee0292020c041104632c205bc437001e007421884570a1e158c20884f309d502b609e8128814b315c8a840418082456c02d850319850106606805b1986140c02d8cc3008231748fa80b6808300740e681cf0392106c21980a5185e3fd465e80ad02321dd43bc87530ffe01042eb8431041a32442509103189502b602d8cc30a1e13b2052c1cd039e002c0b0405b996a016c62e915d039a016c62e80a5039232d4013811920ba209408b8cb107fe05bc15f8c9124d613cc041841d202630342328cd30016479461784851979016e65a915100b632b45c3817880b705cc056811719620ffc0ed8009014a0a7c3b18179027a086407e81290732059c63581ef197a24c402d93d307c20f8c55f82da82f302b460685b902f11d8e056811719620404081813d181a05e4006800b190230bc20e808f03e905e665a801d022e32c40e681cf0e721d548c9803a82e732d418880b78ba6333a056c117196232d42858ccd108a320405682dd00ee0c146068cad003a003415d9132815b02dc4228c81022e32c42858ccd0a0e0ffc0ed8009014a32d426e81cb039205cc09e80f5181a007400680ad160e0aec65682ab02f20d2c6788c6a815b072c0e7812316622a6c15d80ad195a42a4155417381f604b409481670a563eb431040b7822e32c465a81cd0396073c07b80f915062a3c26b84cd15a2108456a40a5996a1454667851718ba05cc909820d0c42097418881db0a1e045c65883ff039a073c0e487bf0262002460680b7003a312c05287630ea600e42dcc00d108a3202021c05b0b7101060218001008107be0e581c90ada07bc44d4179a132334c08b8cb103ba43bc1ff84dd0392321465e856b02f203d40ca909b02da1c1c5d48ba116ee197c666417987fe072c0e48b1302f232ba08bc117196922962668bde822f045c6068823801e07340e7801d086e058694e803a822f045c62e8077196a058427984f5199a454410cc13d02020b5c16988a482c3045c62e80770f7e143c65a84e310461fc48b98c810432175c0b04219843245428b9c015022e317409e8cb5082210cc029822522a3175c6485017859e16da0b0c2091921045e65a8117001e30340009151190207340e4851702324174412930f277a333208bd1511902058460680190e7200640e681cf03921d5482e8039022e083416e9017041232b41728c90a2bb07340e480270a2e1ce482e8118a2a345748a88c0ca2bf0b3c156515d802a32d400c81cd039e072428b8437023200ec3a98774a2a300540b0c1cd03924544012873920ba058408c515180ee315c648513ba492095a89cc5f3201e18dc1479338a23b0664817511b8d4e1432233c00f002a119a134c26924d9445e1dd83c502f5442e64183c902f5438e16a8370a1b30c4480850d580ae45d2866c22903e1432e2b785711ec942ee2e98f72a15f3d747ac8f5b1d163d7c9958f4a8107089404150ab8512094c8f08250a13f005c06392ff0e712e2e0ce850f026124f621884df08ad0c1e7788b8b060e24f48048c8304150f761bd82a1123a1f7c1ad427d84fa0e0c1ee508d872605c40cd507d864a043409b507b82ae0632753c27f0b32096a023c0471d4d24be1c7892ea0cf131c1bb411d8ef21f3408e505f877607d40f983370b8533de2ab93b0815f175c7ae4083840e0ffc222872300a2134c79080af010633da102c263040941661ef83eb04e141463758e7ea097100486a46b58d6a14248b9504389da148c1bb4b6789fe2d9a819c19f0a2e41520b6c67903ba0ffc8398103072a05b40cd502d88ea491a5efc0b517bd408e145823507c209c27fdc335062a0f7c16d4fef83e6014c07b841a8eaf1d5c01e4fb587a20bf434d4fb18832106c2638a8e861749b418583c902513eb605b91d29f5742340804cc988ea08f46644fa782fa328c0c04fa38ac62d027d0c3eb07e20b6a3a4c437041e1d2279ac0db01253b7628291d09db3476c07e4c6381be02f25c3c13d18c62e1a756cac124f2432a754d073258e06a2753c28d24d13a861e681c09c671df43ce81ae9b8f04840e24da385320cdc1b8425b9ff601ac12d434d84ae0d341284d858e3217cc3184d47a10e070a6a2c04702a10f5625b83d49a5f16b405193709a4f0d0c11a4d1f8e2645443514d0d86ce1b941e39008831f16641c6818e99f70ec42d581b299ef0a340764cf587961c82677c61525b21862676c2e7226533ae2a7837697d70eec2e14b8388060ffc5c1810281a74a1c5f580d2805b00b48d04ce98bce178c1458ce7868a0dc2672c50509d9338e29f840720cd3366220841a99af0a1c802488180da220266ac6ab06ed331e3588376998b0eac0d84cbf8cd21ae265bc60d22b61262659c109064a04e2657c17b02fe01842be432d8a820cb2653c4df0b361bb2652c3470abe40aa651c3bf0389328609081c0810f134c0434c9d80ae3f641ce80929927157c1a386b887ab168c1ea4c8f839a15244274c8b8d1e452a069c4c501a532267618f5d047a36ba5c8c4c706ee2e4422c849309f6185c2f7857c990f154c1bb4b91898e2e4230ec4650c02101c30e84171b8d320e1c783bd06e131f63e68feb11220a94272865f0d91318e94c8305058e2296452812898a719145e54c3d89f60dda2dcc5f5090a16e245ac4cd116930b6007801319f5) (q (ReplayFast.packedGroup 6 0x27444958321070e219c42847e9867a454a3c9c8e706ed1d4607a89188407080c608472783b607741de905906d91c4e17282be8b5f076c0ee8cde8407080c34b83d10d3a16bc1e1878b0256157c5dd837709960f442f38ab7051641e231ec5370b0e1cac65345af8d2e0f4434e85af07be0fac3c5812b0abe42a22d7c7270b5e1a5a29fc5370a7e287a2edc5930b1e248a2d7cd850d4e191438542038d2e1c9c1e8869d0b9a080c37283950c6e1eac80742038d3a173410183c30c6d080e39386d503ba076434b866b07a21a7433d81db0d761e2c08285af040619742ed8a810cf600140ec8a4f13b624dc4c183a1201e183c3d589bd01862b540518de68bb7080c39386970d3a1aec31e89370742176a31ec65d0d3a0f443c581050cf60ee441388ad115e437c3d281b30136424448a83a106e2368c13982970d4e1c2c2fc863d11ae027c524420383ba076434b87270cd60f4434e867b000a1aec08d895512c624344a083ad0b4a0e84389837120c6080c49c85db9b46403a101c2730e4a0eb45d281cf040622e414d895c8b5f1a7434b83d10f1604ac08287270daa07740ec866b0cf6001435d8185039616bc3a88725106e16943c9811b075a1c4c83185db02051e4e33d81db0d762a022edc0f70bc2176c4a0893912ba0a145d247518cf61c9c36a869d0d2e0f443c581050d7616bc095855f12c61b5450a815507560dfc34e869707a21e2c0828a690b4e0fdc51e85970f2516be2d78a6912c628545278a2b0b4e0eac0aa841f0a7206bc290883b0f4116be2d788370fd227ec3a8894a906f2554504875182aa1d423f4c0050a721fa408d894f075a107c5bb87128fd314e43a8882702aa22ac501883b083e1482393c69707a21a7433d85cd0d761b7c36e83bb0f160414095855f2256419c39385b3106e16bc48f87e91452299c4b08a4d0a72107c5bb8826923f243449585af1866247c413853916ed16ce0ee8171207516be2d785b28fd31c9c2e686970d3a0f4436f83bb0f1604ac2af912b20ce19ec35d8599106e1fa42d9c5b30b4a16a454e8a1e8fd31a5c2e686df0d3a0eec1e8878b0256157c8959067106e16640e587270e4a041433d81db0d761fa4540c3b9104e22bc3d281b3013644e23f4c955129e1fa44a54837a0ce176c80747278b9a1b7434b869d07a21b7c1dd878b0256157c8959067020a19ec0ee8a6912c62a0452785a703921c9c8ae836d072620da3f4c539083e12dc3f4515d8e4e419c5278171106f0fdc1bb8937145612cc2cc8539083e1fa641b87e88ea319741dc87508c0317fc3008a76a2a313340284a9d9486253c5278539153944ae2e6869707a21b7c36e869d07761e2c095855f03ba44ac2bc837706da0fac851c64b214544ae34b85cd0dbe1a741dd83d10f1604ac9b485cd0dbe1b742af915122560fac854515383ba076467951518a1a106421e8a8ea2570f440ee81d905b60db40b88102a223117c2bf50a99852428a29fc53f0a722942851c1db1b0a403c138905f895a0dda81dc39306d924d62ca859712692eb65d6815902aa25627faca3b131e3a9c4914fad8e561ca453a4cbd8c8a32f2671c3cb077a1b7a65ec6fd0bde185433886b1272632f46718d2f87ee179a671c6b10dfa17bc30a848d208d337e1dd831495a30ef40d44925833a143c61b811311e1245649b891515a22492669c725199f16b454d4b57839e14e45ab4ccd87fe133c2254a7989920f9246ed0df0c7907b653c80d311b9023e1cb83d903da001c1f183c1079a0944047817a997b17bc37e832e9963146417689ea995f061c2a48bf797ee04da635d3a121460682610c44522b646a41178c6a840b0c1402e81b5184232bc804836506e208141318297017532be0ca835f02f524f63a28801102624f45c242fb861a0bec1b84c81a22213b2164c2c305920dc2590c48319022c82656c69124b1324605c8ca29903107420c84c9151d31ae07b805498bb11ac0eb4c4d89ea312e985874517090bbe23682ee911300549b792b1034213cc37384330d9210443f88888987f0b640814759803a491c0078758985f015c06b8fb8981b0a540c44067845e11140334bf1832641c25efc6fd0c2d2ea609e804e974302f48a980be970f1d6c3f8807d08260614965486d847a11c44364b77915620ec29047178d161c5a5abc4c30fd52d3e20f809f1c19214e32f8852960f16945834b4b96ae2d2c2c88593169d2d2e5ab8b4b0b322fc25abc58f0b2a165c5ab49dd86c61b7a4e7c401016612c24e4c0b123a527165778e7e928727144e789c913ba250c29f84bd0b1e2a72598c6690a192c4e00a931c960f1c9484b466b873619aa56acc3f03c224ec4d1899315a30ed46974abf880e163c11f4a9b897a163c6714a838e4a469242ac58f0a7e211c40b88548e2f0ecc38b4931880e169439283b30d16337c84b48318e4a169434590968c17182c384466b868219ac16d482787721c4a0c7c831031d208e182816e8fff153c2a8872c8ef316fc296477583b22c3a3b1c4d106ed16e62eb82bf0ba105e60bc91ba89d70084687416f855a40241c78c030c5205ba12dc2c72255086602f882683df11ac8fc845482f30b2c82f82ac82e709fc12d416fa5320dc20b3c6d51899058626484d701790466353869b0a4e0dda08bc6e71fd61f342f9871908a21b7c2b1834b2076) (ReplayFast.packedGroup 6 0x2e3a5ebc1db000a0764145823518c609c25c7c5950e5617ec8f686f896e72dcc49f80a111712dce051809f117d2d3e26c904e904f136426a80508d1b080c38c8b73104e1b641d584b70b7e055c0ed81dd063224941fd8343205600ac02580450d1a044c4f088c30bc6132c5a789e48d1b1a344a2895f12960c9c2f184b30996253c20f880496e712dc101800502c220ec31285e295b71c64101483b800a02ec26680c2906f1344319482784061b641d5871917b11b6641382028d1b14ec29c8a268757080c0ed81dd0cf60eac0988c0f02550eae33d84b702ae080c0ed81dd06322b6c26e91b909e213b436c83ab124a146c07a868d106e3a644a289df02aa2462346c2e9128a277c48c81551d150eae33d868d075514762e684c7099618521d5c1dd03b60c64002894513be0eac4f2862d099a269c46180bb013a377a1d5c9450756076c28e8ddf01462dca28ec9450b4e001404d8161036627843d08539083e20ec28e4adb8cf6076c56d815696e7027c4d388c3079629661468270896f12dc52c8af7951a0dda56dc5d515012a362af814b12b92a066188a811e46145c7994a818a32146c78e42ed85ce0bb462c4a59896e1e1e2ae83768b23076c0ee8c3118be2f6225bca811882055c4928131096e1e1c25b8e2d0b22178c1018a811882055c492813103b62b6c5468a591c612b6e71685910bc6080c5408157124a04c40ee8a591c992a361738e6314b3188c5b9478783b61a145eb44b7950223c471689f502ae16444f085e90bc608341018925026212dc31189e4896f0ccc0ee81d9083e12dc7268e210e9e0aec5db800d0f0d16467168203150231040ab892502621aec5d28a8d0d9e1b641bb85350aaa33642248a5911e227d44f489f713be0ccc1c0859115ed296633881db186207747278a1b1a4632ac52b8b8f14b21a14107865b1cc62b6c72e4cab9c9e32ac27a82e71cb9348e72982e71cd92a360ab8a81124a076c1018c4102622e946188e2d000a17340ee8e65151a11842aa8cd9089211946918e4f1cb6137c4818e2514e1396e52b88fd1c4b1a141938cae9a47076c61881d913de27a408084df0566389472f8e5b1cf6348a732c1db186200140ee81d917b2316417389ef1cca0f9431686230962155422485e50176040419e829720b5393e73582e71c9d39960ed8c3103b227941bb855519b211244f4810109be0acc7128e651cbe396c691844f1cf700543a44e2d86ee0f4470dc1dd1c2b076466fc5570d623eaa620ccd50d352e965f68376924b249461b88e49503080c0ed81dd174a0ce40958a80974b080c1e381db03ba0c4c18a812b0d220ddc56ac55d028d25765cb85e882af080c0ab88278262076c0ee83c702560ce4403c71906290fee2f484d50bc90e1e002838682af080c38c8156870f037c05d415782ae080c0ed81dd0d760c644f5880714ca0e1c36783fb104e228615f82e71c8d209e35d8157100e299410183870d9e0fec0ee81db1caa175471643fb9412299c1c081dd03b60c644f58955021223fc649865712ba209c52886790b2203cc37b892b114205541fd495d83ba076c18c871313d50e1e0ee81db063227ac5048955000a29740c1838718822e92403c1dd03b60c644f5880702ae28244aa8203000a2b544ae86cf14ba060c1c38c4182b63a0a4aec69f03ba076c18c89eb1412299c62089d10ce60a8432d895c9883299c4aa81dd03b60c644f5810911fe1a7c504800501ee1f5c528867102f624ac32c81551d063a6a56ac69f100e055c5048955040600140ee8ba50d9e337c56a87d702f631044954ad594ce1a7c0ee8ad513a1337e0ee81db063227ac5048955000a0a844e887d702f624ac0aa8a9c8faf07740ec83990fae0b6a5d2c1dd03b60c644f58a0912aa001452e8183070e056c54ece1505ce386a403c95502ae28241d581c904060c7c1e88a65153a23fc5d289d1066a0cf461b897719be201c1be8381132e299c70cc60f0bc9337e13b82851366189453048078a921ca44034ba58406076c0ee8a8105662a7447f83d114ca055c504820303ba27ac61b869b05420e1c3678a6715ab19cc92f4a9d87a229940ab8a090406076c0ee8339067e27ac34d89d105420e1c3678a670ce6196c729895d9e1e0bb47cb4387941225540ed800503ba29740c1815b1d3a38641768e7a82af25744aa820307821b6452e81570da2299c2c581db03ba1aec54e8ad514ca2ddc4f58695062624bc18f833913a223fc1c38549034d2dde15f81dd05ba0b94176869b1e8d2b5615f800503ba0f443c589eb186e0b9447f8e871e8a05f407980f50cf12a7615f895d12aa080c1e086d914ba055c3688a6703ba2a744f58c3705ca0bb447f8e871e8e0d8c34d83d10abe32941b883770cab111c11886550bcd2a760ed81dd06321a54348892f14ca196c4e8495d92aa080c1e086d914ba055c3688a6709e20d2c00281dd03b21aec7208e391c3a385c0be8a9d0cae257254ec1db03ba391454e89eb06321a443f24a9d83ba38e415f82dd05ce4c920abc1dd02a6055c1b6839312552a0638c831892bb0aec7ef89d10f9e454c7f683d109c6196453242038406175415f467f942a19fc508493986ba1f8a48fc5150a3238f248ac67f0d0a27e2456ca7f0d1627d2433c14106ed20de0ed81dd1c9a0bb478548278cae19a433680f514ce))) (q (ReplayFast.packedGroup 6 0x1dc41c584650df2026c25684db0fa60af429d91b909e22f843678253012a066c49a8816857b080c140847910d61dc41c586f901361f4c0ab86d9095a119486f81cf07a23eb41e687df057a0fa41f884b3000a15043ee8065012a2d8411b8a490dea168c48647dd88ca073c2e681d919de094438587dd0b2a205e42385a3132629240378b608fa70fa41f881d914c22d84032806f04a2265a2a0c1d90a7615242a08a6111fe29445b0806500da01bc07a825112251be60ab83cd04060f441f881db0b9a17f613886330992178a2fdc13f025a0cd4080438b88f20a04101815707d20fc42e785cd03b20e2c2fd898f146e094c1a685f90c2a019442186cf23d6026c5fc92608bf70f445d5438b90c622640ab83cd0fbe0af410183d107d21aec5d5838a88f705a4371438b846e00142e68a37012a18643858a3b0bfa0e2c3dd86f91246162c9758a3488f30a0423c928714c111e614082030a7611e494383d1175628da23cc28104060f447d68157079a1f7c15e83e907e211e423d846507d20fc40ec86f5215a17ec2fc82530e16268237ac3e907e217340ec899d14da2ff4129447b88ca00142e6823700de025430c870b0c0236d223cc465039e12cc00285cd03b2158c2cd858909e24b54423881708f208dc03780950c32322438587d30c02101423d447983b211e42fc82530e16196e4ce85fb134111e62c485bf0966173c856899d069a019423d8479080a113c2868a4914aa13242038a248503080c0ab83cd0fbe0af41f483f10b7e12cc2e785cd03b21aec46788d7050222f4129834d0bf2123430a88c90d9e234c2cd85890cb621ac31d465b87a223647d684b3191e22cc31fc34307f50a061e888d911ae0fa425985cd046e0a0432d88db0e1617e430c863f098e133c43086331196231c40d8fc701360f5232dc5fd0716453443188990dea1eec32d8659116e230407c88cc8fbf136462042bd84060fa40ab80050b9a0af426584d109aa18943238b5108be025420c80bf24c246e42bf87df132e28c452189b300de02845788d7e8fbf1f7c4c68993130a30e40508df28fbf10642e6800508be076464487d3059a107c51647d380de2bc4596457f83b2233c45e88cb118e0d6620f8c88857b195c10183d1063e0fa41f884b303b20af437e825306b2233c46b88d9117a14ec140857e8e9704342c8457f87de1a921acc1d904060fa41f882bd0dfa094c0ab884307a23eb432b831f0d76179419b8343067a15fc3a58a611412265c4f5835913a11d2e29d86a51106221486f8bf5250e27cc83e89068c370d642ff85c193fe133c4fd457f9f5a27d453a8a11133e275c1acc37d050e073c1d382a1123a1f7c1ac42bd84060f44339833d07f5080e0ab83cd03b600140ee86bb062a192c62083d70cae080c750926110fa12b40708371096e0de437f82bd162a136c2f082d719ca19e42bf80f51146024c2e08c9b0fba186c46488b71196234c45e844f00ea36c230dc61b250e218c44c86f510a217ec491461b946e25f44ce861b13a90af60ed81d9099e179c09e82348407055c1eb8657079a192c62081db03ba0c542e686bb02a646e415e84c7099e18cc2f3828b06e20ff4243827106f21bfc0b5809b036a1704540820305da0d6a15ec15707ae0f343258c41000a17340ec82bd06ba0dc437f839d0c2a024c12a435d85120a446378c72857b35cc8dc815302ae0f5c1e6864b18821aec84e835d02d605a4243864b0b9a18641eb8657079a31040ed81dd062a12cc0ec827301c21e5c09680f30fa62acc07a82bd039e225c3a58c8900de2bc42eb8da68fa703d43e982bd91862304462837b05791f4e2e686190966073c60788970e9601bc3e98db1089e29723a5c74b132d225e4f18a3713fe2e3c4e3474b933a266c4c789950e5616243a547d383b232246d884a11b0214546be435d82ae0f5c32b83cd169e0d7237bc64b0bca178c14584c918e50f5e32585bf0b9a1ae48bb85e5096e1324145863286bb001404b864b0b9a18648dc815302ae310425981d90d7617043ee835d031e248c45b891315a61f4a0c7c18f10a22b9c44f912511ad0d760a985bf0d7609cc1e983d706e20ff425b83a318621ae43368b4b0dee0d7444b4c418b9a13343a680b10c652d3e00288430d9e060253bc64b0b7e076c2e681d9192645dc2f284c9204618ca3eec5cd0c32076453b88db14762d3c4d047d3991201bc596435b92320eac4fb42bd874e0af415087d30fba0d6a618ca1313fe246c434898a981f27945248a0313962e3e39583a707b92d3e03785ff19122cb66ec85151ba91d360ed85cd099a296431940d18e9a207c86f80d1094a11c48564adb85c64be2486cb2d0b12453a45cc02b01a51b6625680050b9a02fc26c863281c312b4002826701c202fa346cf8d0a2e3e4a2e0ca61119e299c943892b10c6226442844b78c96076c0ec85e50bc6111c11a42038cae0de40ed81d90bce08d401582d704060eac53b80d311b50eae42885990b81080e0ee891b122e246461982a11f19055e0ed81dd0406055c25b85bf07561b6434683d115b60c6435c8bd9124a32940158b4f088e179c022823111720f2c3168bd6917312cc00285cd03b21aec38e8c7306e2131c1bc86ff05ae185433c80f5012609545c788b912c22434753893a971f07242d3811313e627844f189f70a72) (q (ReplayFast.packedGroup 6 0x121e21c81db03ba1a5c38d83130d350fe603a820306ee10e40ab886b057a0f341b883f90abe219c0e28623090e16460a58b9687f3055c435816902d61664101837711c215542ad815710d60f3421c82bd06e209cc0b4816b00ea46e40a981db03ba1aec0da80b301720c4c34d862313363eb436883f90b2223fa1fcc33307f21d2c4cb8a0906fa0e9c49c43f993d626244ef89a713e627bc46189e906fa0ea42cd8587098a0fe22c8c69b11e22ddc2c8491f934a2a02368c1cf0da123860ab886b08f601d4101837703ba076447085610cd60402470c557100f188c2f146d1839a22ca2ccc43902ae1e5c37585fb0259121e05980b9053901d621c8157100e06e403a8359922a0dc203ac20306ee01d42ab855f02ae03f415ec3a108f50a060028293051202fa0d3c6ff13b901d636880750cae076c0ab88070372077421c81b5062646e410183770a6a076435d891506e2121c1bc86ff02d619cc33885590aaa238411a8aa30b8a0d6415e82810b32266c19981a691c3080c03a8157100e06e421c891506e21bfc46d86708da301d40ab8807037210e448a8371073e0e5c33940758872173436880750c5e12d62e6860f052a0ff436f407583b6055c40381b903ba10e40da83130da2214410183770a6a1aec03a8a6513d629a45218327076616a468f4075900e055c3688439037201d448a85cd07fa0dc424ac7010dbd01d60ab86d110d6076c40381b903ba10e40da83131ae246e40a9820306ee1aec03a8491092a43545889079212901d60ed869b1502214429a800503ba025c48f899d07ba02c425a899f126601d451c44b583ba001404b81db1502267429a8729064e23844c98913130a263c4d185a903960ebc25a8597212d23860ec8c8912d230cc2ae874b11c125a60e5838900ea28b44d68a3d0b520ebc13a8a82923f27d44f289f9123226244f187290b5212d454a46d183b6055c40381b903ba10e40da83130d3635c48dc8153040600142e686bb0da211ec48a837106f225a41cb891f0c66185c0588091092a0f744348a81134a0d6c4fa49a585da26766c182e51b8121a64958a67132e21a4518491f83ba25a40ab8807037210e40ed81b5062624541b8839706f20ff4368847b2372054c312899b0e52247c4f5892b14ce28244d98997064e072c2cc83a704ea032a48fd1b902ae201c0da81db0372077421c83130d3624544b48371072e266c368837908f635c40a982030d762a0448f864506b61a14346c2e50d190d6e48c89f713120d6c434865913c627a45478490923f1a6c723891f1c81266e34d81db03ba29944fa8a8105da2ddc723496992d2080c1bb899b0aba178a4cdc80702ae06e421c86d108f603ea4b4c1570872201c0dc81b50da211ec48a83fd06e20e8c0ec862512d209547e8902e92d318943f04915800a1734133919e8da3173436883a106e21c2c1338b22900f080c1bb8157122a1e5c403812111ad201e0ab89150f2e0f3421c81db03ba201c09649238a1232f248ec587194d24560ed891522721a7248ac15704060ddc21c85fb11ae07141e48c1891af04b4891855f028d17ee0ed81dd1ffd10e610184390f0e10e41e883430bd100d601a88bb18a223a221cc3d10bf61b6c21c48ad8dfa19ca2fdc33d04060ddc83083d10e5a10e61f483e10406055c46b85fb08720ddc19b887d08f61ad438545fb87d2080c0ab88ad0e161ad41bb443984060f4448a85e9174a487446b83e902ae076c35d86250c460ddc29a8555212a17ec0a9816b08f635c438584910cee0cd4096891d087223fc4b48a80887307344918a6514ba290c21c8a30924707340ed8a81134a1d2c4fa89ef13c610e63948438923b04b448e45fb8bf63a8248ac8d707d20f441f08157122a1c2c456847b1d4221f47da8c090bc9245648a83d1067a19dc10183770aaa178a48ec8e912d625dc61d8590922b0f442f248fb81664b9246dc8a306ed235e1018377207a0f4407e88a38aaa17a2101c8a30996080c23748ad87d20f842e681dd0dbe1b740bb836c9147080c431815686b30d6447d465b83b20f7c9a543dd8cb60f744c7489f83ba46f244bc5cd273121ae2e6816b02d21b92431c1db0b9a18c431784ad07921324138828b0bcd21860ed81dd078a4732428c851115a2992428c91514d21a044f54847878a3092101c7190405210e1998cae86b3076447f88f706b223aa40bcda70bae373a368c0050da11db661c898c8da31b3c36881808df300c43b643dd8cb61be44894159933a2624489898b117a261c4cd872b050e0e9c0e5815907b91f762e68619000a02440c081d915d6196c3ee45ff946a29b42ff8db48fbb07746d88dab1b6615b4624465b8fba01ac32d47dd916e01bc49147d391860a84462447b8b9a05ac23d465b8df22322300c6010cb51dc60ed81d91b4e36541078d068df32b9c03a88bc8503076412a828114991bd67fa88c88bfb22f401988ea88f3076c0ec8297008a08d21edc53907b50af60ec891318663222140c1d914ce26841ac8a288407192c0ab83cd04060f441f881db0b9a0a0404d85fc8503080c1e882bd14ea0a041f483f10b9e076423c899f04a60d342fc854180ca47aa23cc20307a20af453a828107162eac51c438b80de17fc8f542bd8502073c10183d11f5a055c1e687df07d20fc42df84b3000a076423c886b21be) (ReplayFast.packedGroup 6 0x1d4542871b0e161cbc1e88c8a8e5f19442f1471b80ea035423e854d10d63b7438c852a88fb03542cd83a102b201d400285cd09ee066c0808a850e360f34372872f08fa120437e865b01291c6e03a859b01aa0e840cd8101150a15340ac81c30e361c2c2468647095a136a38dc0750b3604042a682030a0a19a45cc852a887323a421c897e8b3703540ac804f00ea076c2e681d908f604042a683770b3619cc1e884f70dbe4984070823518ed13de1df84f68b3701d42a6837708f6173423e86dd0dc60f3427b447d8a9a11f206ac159009e01d400281d901aa024c048859b052a1844268825306ee0fa42a8874a8b37166c14885e68c37131c31944398a9212d206ac15900ea173406a80fb0bfe186c76c854d06ee10e4371847d89d21cbc286847d083110e606a81dd03b203ec0ac804f08721c6a30dc0d501f60564027843903ba076430d871b8cd617a230dc07501aa03ec2ff8159009e10e400285cd0dbe1b8c93085e70c3619c4542872f0996134422f461b8aa20ddc31286d88bff0774566459b809e076c0ec85e307a22ba22ccc3770b2b15442f4451f809e41fa280c2950bcd113e03a85cd0dfa32f49e586170a9a1d8a21cc1db03ba076419e9057046a3e843368ed881ab03542c380fa85032e242f340d582a6056402782030d760a0421c80d5207a415a206c2e505ce4c6a06ac04f0da207644bf896b12de23a445d89110e520ccc01984c301aa2594206825481ab076c0ee838904fe01ac06a8cfd15b63402206c5f90c1e18444c089710b2a0e343dd806d081910e60ac92a88503178c0acc0750b9a0fcc2a7837709aa18cc03a854f06ee147c0ac81b5036e16640ed86f704e105662cd88670e3601d42a7837709aa16647d682810a3e048c2e6800507e6133c22f84b30866080c0ec86bb0872227c37186e524c2026c05f8cef25b21c2c1ee81590cee36c43ee85ff0a0221f422788e115e2278c30d89c68873153c1bb83eb07d210e483c83fa8b37219c38d85cd0b36066c8ec91608b3701d438d88670a9e0ddc26a83f3099e0af423d859b0e163374434d00f0a55166e2e681d90b35219e38d828100ea147c09185cd000a0fcc2a78377099e117c07d816b0e5e476a38dc28100ea147c09185cd000a0fcc2a78377099e117c0498095073a1c6c435889f02021cbc372471b800a01d42a78377099e025438d84d50b9a18542fc80650b323eb428f81230da212cc1f983cd0d9e219c0e1809b10d223848f58a75120e29242ce8a3691c31b4446c88b3119623242cec5490b3a2432227c87d23d6232c22788c890fb29242278a3690d3234c8f58a6c90cf0f342e681db036a20e62b486328e37001403a854f06ee133c04a8093073a13541f985cd03b2094c14486328b3733bc319459980ea17341f9854f06ee1354317859907a201d42e683f30a9e0ddc26a868f191618cc07091d31dba4a022ccc3d1050201d42cc868f079a322c1b886ff2502141433c459980ea153c1bb84d507e625ca21cc54f088e0dda140c00500ea153c1bb84cf07e610e426a85cd03ba076433586150502025428f812308be161c2cd871d0c5d161e0ee81d90cd60f4403a86350b0e322a140c1d90cb6095485282810b32070a21cc0750a9e0ddc26784d50b9a077421c88970c3241041fd4439887201d42a78377099e0fcc00281d90e36025432d90a50502070a38dc43900ea147c09185cd000a0fcc2a78377099e117c26a862f079a166e03a85cd1db213dc39791ad230a1b8a21cc0750a9e0ddc26a83f30b9a147c0da81b703b607640ee84391f424cea21cc0751dba10e4940459983262b7a2c3c1dd03b219b4335847b01f9147e03a854f0a6210e621c8074840701d40ed81dd024e0c6410184398a9e285c1bb420380ea049c0ee81db06320f14189833702af1a4c2f4407583b607740ab820308720ddc28f855f00ea0f1435583148a3f080c1bb843902ae48742fd8599151a01d628f807502ae173444e812d0b0d166628f807504060ddc0ab85cd0aba448c44e85879d424ca42c384af265d161e2e68ea117f6070228fc07504060ddc21c81570b9a13b44738bed09fa155c90e85fb025a21f4750932907be1b7c396870a89ef07741b68393071e03ea243ca7114ae161c532859b09be121a25ac33317ee1fb2243c51f09ee20bc41c435b879a157c348887c80eb055c03a886b079a10e41ad839d06e20a4423d860f04060ddc243855b0bcd121e0ab807510d60f3421c835b073a0dc41488e1908f501d610183770b3241dc0ab80750b32080c1bb84b50aae1c6c24380b308720d6c027874b971217a238dc43902ae076c0ee81b70e3604b225ac59906b601d410183770872055c0ed81dd0ac212d40db81b5025a15a425883151ae615ec38c86a91b0a18448c344b586b610e42cc807502ae121c059804f1712179c31184b48b33080c1bb855d0b310d6e101837706b61d2c2af8ad48e97055c1ad8203036e0ddc21c81db03ba04b48e583148e37487418a435b84060ddc38d855d06b51c6e38d835a890f01d4101800509620fe62bd8fa686b70fe403a91b902a6080c1bb843902ae076c00285cd03ba076435d80fb01fa155c284848705b6454c2fd83df06f20e6c0c081c50dbe15ec05986230122266c30b8b9106b621a41ee891e8e370fe410183770b3315645ce855f12b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2540ec8de71bea37e45b28d788c3b173431984d9013913de11e8df888df10dc069415581aa01d40ed80050b9a07640aa846f06ee24cc26684cb0c62408c1f9834d00ea013c0d08ff888df0554237837682ab035403a871d0e3230241bb81550c5a227c5eb415586ee31cc06a807506ee1c64604871d03b607641f98623099a131c29585310252055409e8d2682ab039c0028095069a0fac0aa818f9dba066a0aac3eb04e603540738005012a0ddc259834d089e195c0ee86bb07ba1dcc1b6850519ba1b3c27b893b1226262c4d08155031d13de57e861d1b6a13dc300894c8c3b27ec5028a130c3a27fa27bc15515a636d21ebc1c9039a23921a6c72707ae0d3443380d509ee21f4323434d87be0d3227bc07509ee01d42a9854d07ae219c2e686df0fd204021ebc86701aa01d438e871907ae0d0c19e88a487af01d438c81dd03b20f5c2a687ba8cb3197c4ec865913ad0f5e1eb837692230f448a548a5914a1f763ee837690fb00142e68377126621f40ed8910926712b4632835892230ef4600472790ce24443f4807511d203ec393886701aa01d438e8719114a0dda393c00501ce219c1a184790122035403a88e906b224cc49c87270daa13a45428c2b0a1a285c8078b9108311c9e06a80050b9a1c9a49cc00501aa01d44748867068611e41ac89330b9a24e4393c6dd02fa0e5439386cd0e1524e69048a85027a29da499c0fd02060cfc8a9491180ea2444474864790ce035403a83770c8e0f7c1f590a31149244603a80d510ce1c7438c88a506ee23a62a6855301f923862778532914b16fc61283d7113f0d0c09485308bff07740ec85fe90cf01d4433854f06ee173400283f309aa285c06a81610c663f1c1eb465f8cbe2762413c051104e225e06f874c90fb18c4434c4cb0c6d191e07385cd0dbe1c2c323862f098e1862433c0750b2a31dc1bb434d87420d3241cc377150a1eee2a98faa8e9716b40d9471180a2187c2668c8682b315442a98699025214ca073c07502b2039c32dc54f09ae0dda2d9c94513ca028c4d340ef86ba178a073c0e702b203bc03a80e506ee02242a68b9c81df03bc5c4863507d20f443968b5081df039c0ac80ef114a16cc06d859900e90d762a8837681df056407780d500ea20ec1ae837681df0a4c2e687e701de133431946359712184e1e885e286bb15441ae415980ea05642a785510aa6013c1aec35d0bd116ce0ed85cd0ad2338c38e860f0c5d0d762a7855117121ffc2f183e916a1056611b80d500ea076c00281dd03b20564373860f073e0d641ae82890ad2094c3ec86fd07e6179c2f1820d0d3e184c15f85d71e7a16cc7af4613980a0764761435d80ea17340ec86330c6236141f983e522ee131c1ae889704a516ce15d8b4d03c90d6682f80bc84071ee4388895f0d0225120acc0e7000a07641bb815909a2434c049839d0c8e094a0acc37701ce03540ed80050b9a056432d8203098e02f441c434d8b9a1b742d986de840700140ec80e702b2024c1ce825306ba0dda0acc5cd091a1852073c0d503b600142e681d904aa039c3088613040605641bb851d017a18cc67185688407056410142bd88ba124a101c0e709a60dda0acc1d904aa039c308815900e9039e0ec82550c8a039a04ecb73129e232c04e89ae81cf01d4073837702b315442a785e281cf076412a85cf0b9a18541cf835d069903561ac80d500ea0af4073871b0b7e01fc0ac82030af221a2101c5cd00fe272431940e786b20af40ac80d5000a219c1bb84d301ce025c0b587ba81cf0d6406a82bd0f76035403a886706ee039c0ac82030af214b429581b70c6a1b3c1cf869907a20dc231ac07510ce03541bb84d702b215e426c86350e96178a433c15900ea15342a9886710d705ac07e486786b20af406a87bb8b9a272456c435981aa2a6406a82bd099a0ddc0ac857b20d1056615e80d500ea056426683f306ee15441ac87e70bc50d6603a80d5057a0564266871b01c601d406a82bd02b2133438d83770a9a325c1ac471b86ee154c38d4159857a1eec06a83cd00ea436c1ac88670fce0a6c30f823302b1219e3dd82bd01aa0f3423d8ae48f77035415e85cd0dca0efc23d8c188e3703b407582970c3d11ee0ed8a5886b30af42e681c324c20efc37242bd80ea0af41ac85530a9e171423d85510a9a17a42cd90570cee0fa427bc7ff0e1511ee1ac8075057a1c6c1e68c070aa6153406a80b3000a173407e847b09ee022c88886e286b301d415e854d0aa20d64338855303ba07643dd83e91f551eee03a82bd0a9a0d642a980fd08f6066a1acc7bb01aa02cc38d83cd10ce0e6c1ac486780ea2de415e47dd8a9a04023ddc0d500ea0af42df85530a9a0fc4078872f8c3e0cf4080471b81aa02cc0588c18857b035405886d906ed0566002837107fa0af40c040d5840601d406a81230aa605645cc85308bff36546df82bb1bad056603a80d50aa60ddc091800502b206fc2568ba08b0f23048f589d482b301d406a812302b2154c23e8ca500a20f442e6823107fa1b942bc852c88fb1a3c29840d580ea17340ee81d901aa11f41cc871b07a215442c3866b06ee17fc36f83cd24c203841b8471b82b2013c23e859b976a41fa23ec0d502b201d42cd83a108fa21ac38d91d10e9619dc385872f0ffe0dda3a5c5510d1e14aa38dc0d508fa21ac2cd83a102b2) (ReplayFast.packedGroup 6 0x175c7c04c5580ea303c61d8c6b18aa12a42c088f591ea0dda62acc8118d6173462a8c8a991f09544c58ebf03ba3d0c11e8daa9917318c03a81dd06ea280c50489fb083e3cf2640cc0f18d601d40ee837518c628244d48c3b000a17340ec862d0b02117c50184ed0cbe155c4fd8b511042107c6448c6f84aa262a635c07503ba0dd463189a9181e30ec00285cd18d618b4312858108be13b432f85e298d701d40ee837518c6282434b867f18cb076c0ee8c231e21318e0ee80750b9a2e5c2e785b898bf13443174c59935a26c420389aa98a313244a54c0f980a30ec6208c0f00ea07741ba8e99172e3e2c2b78a0a988300142e686029877303c03a81dd06ea30e46028c3b1882282c2b88e98988301d40ee8b969877077479f4c3980ea160a618c5d7172d30b64738525185722740954c2980063f2c1598b86981f077403a8f488c0713bc30184f09813076c8fb4c0788ca13cc22a901f2161264e15d8992980309344d24bfd89aa0dda5fbc6e70c292fae1ab82a4895712ac1bb4be189b202fa5d2c5f508be12a41bb4b0f80ea2c3a5cec25317ca095240ec80310392abe5578709073607d25cbcf3d266a3a2a5c8c0b3009d2e3e7fe8102887f10fc1bb4aa580ea2a925bbc5ed134a1f8432287d9048a33ba5b9d1f50a5213cc7d184f096cb204c3fd84530842103a51dc81314752d863cb835c86a300341a84b59a0120e3c1564b5188fe0dda5a7cf5720a63a225a6cb4d0022002c69a4b4d9b1a00346814b31802e42d227bcd7909ee379a596c6ad04661b6a591c0d719392c469b792c527412bfe235860895fb483c1534139866604e2097c54d025d2bae37f867295d30a44673418da1820632453c213095e229c2c04ae7824202ea110cab304412b6e1c8837095b3096c8b2837095ab13d49e34ad3852e013a566c8e70892014a55fcb5f08d643d20b6c2cf02d92ace16392f2954701d48094aa1a0b2422a54ec665074e1f6e19387da950724f42038b848847108c2294a77830a40ba52cc56d2459295600a8a438e761d144068a3b8ff6471a20bc48b082d28b609181c0906314e44184a17867a320a4ecc04511de00224ebc5ab03612756046919893930cfc0d449b380ba030a075c4d301d526be2a7852c931b0f8c4c649a58bda33024d0c221040d267e02c8b58933b1c0430b46e3a0121b8c839839b066a0dc24cdc25b06e20b0417a82ac93270d5c374857127a9263614b8fb8930b154c2e249818686498a4b9c01725d125be0068d20877f0efc05d496988ca33820a8c0f705a2054420d49679902040a4aec46b231a103c279843318d5254655b813d1139253632685e4929715541bb493b9b0e36ac1ab8dba92730c44098491d87c6442a2ddc537123907462fa81d085e30c941784381870216ea3acc5091f6d196632c8a9c865310dc3ac427d865209f2489c0131991242e005909e8def134465b4659820a3a0a25bc4f30cb10eae37b84b6871b0e341d548e58b1a41ea0b6c50b02d922961b28ff08e970ee43a5453f89e614fa44fc40127b5219e2ab8b308f730f146e34779878a32823b9c557197d1ad600a8c2c88b7100422d4411802a1042359c33717d5197e2aa83f680b7016c6614041808232d22cac6a70ce20e6c9b7422384461acc2f2444f84aa0a448bf404989ae01249cb435d8d3a1a641a6c77906b908fe2e98f18840711c42b58fdc82ab134c20d849081ab0f241e1812880eb035432f807502aa15442a780e78c4e178a06ac65f069a01d40aa855101ce113c2a785bf08ba154c29a80050b9a03544c289bb11da26ac1998203135a124424c845900ca2a8445f84c304fe332a101c07502aa153406a89b10b1e153c4d584070aa623b42a889bb06660d3432b86b5047e00ac01b905712cd035632f834d00ea05542a8854d0ce21bfc06a855307ae19dc073844f0a9e16fc22e85350cae1aec2ca833d20ae23a4015804f052e178c1b88623074a1dcc3dd82030776219c4c7894d147228f44ff82750f721ca4452486790ce28ac53f889f14b5219e39288671296263451389fb0f7209d4452c33306fa4192433c86712be254444fc333157d219e39285ad0f722a6c4558a5720da0ccc35247bb87ae239447b88fd15fe242c66788f88ee7022c24c42038d6e04ec3be8bf520c6221410186a514fd1ade192833313e9165603a81550a9e165232fc34d00ea05542a8854d0cee154c2e6865f0d6e026c3b987bb0c3e1f9c31947bb8ee601d40aa834d0aa2153433b86710dfe197c2e6833d052e40dc1b8477380ea05541a685510a9a19dc33886ff0cbe1adc04d8fc7038e2e643a682be8ec7175c7a5474d8bae1c9e2ea8f608d6f01d40aa834d0aa2153433b86710dfe153c2e785cd0bc617a45da829906e21c7431b826f0b7237ca32fc54f0aa61544323c04f0b35055661481548c3b28b44a6809f1191063e2508a2c82ab0ddc07380050cbe191c04d85cd0c5e1c743a68155099e025422f81db201e035430e9059069a113c03a81d92502063c1ee8db519ba1b3c300898f145a32242508db0831f063c1a6415582aa179a32fc1550cbe01d2323c15500ea191c32fc3f30d6d191e32387630c8e0554697464782aa035403a80050c8e0d6432f865b0bcd197e00280d50c8e0d6426c83768c8f0ddc1a680e727961734002845f0c9618bc319871d08f6)) (q (ReplayFast.packedGroup 6 0xdd400289591a3a15fe3c489fb0066231223fd0e9008d118e02384cb0b9a18c221ac047099617349308630883712c4265863082b7056c15f840b8bae3a2a1f3c4c70961056e22c804700ea07741ba82bf02b60f9c61c8b1b14160d5c7b68dff1eea0084258807503ba0dd450584c9098e288c20c8a35169e1024203882887cf056c15f845900ea00142e681dd02be1e4c230846507ce0d5c7ba83770ab2157420d8b97169e1b1c8cb8959028a310a1f3c15b02be1e4c03a81dd06ea282c1bb815b00b60afc22c807503ba0dd42a985590aba157c5048a05083627ec50884df1e9e1ca46fb8f5b08164adc21a933f0f9e3f8c2dd415f80ea00142e6858125a9056e023807511ce0ddc0ad84a90b05056e473837700ea07741ba80050b9a4b542778c49175a0f9c0af80f7138225040ad89d287cf116403a81dd06ea07649b08ecf1d8a15c4505415f89de116403a81dd06ea0aec0af835701ea246a0afc0750a0a3df2035cde509423a32023c06b008e116403a815f07ce0d5c7b68dff09424cd21f3c15f00d6011c03a81dd136d057e03a806b0b06291c61d807500d6160c0af8a47008e116427784f11d2e01d400286c30d82293c526913d2192279c15089ca82bf291c035804711a6056c61d8c49129d01ae2e6800508c6234c0358792814300144cb89890226057a035c5cd000a118c22f804711a601d40ed81dd03b216fc24084d109a611fc267858104aa24ec5cb8ae520b23f1c8e9862f033633d41e58bd7104e40ac294857f186601ac3b6404791a601d40ee8375000a17340ec8a03008e117c23183e713521dcc3c9848108fe0284637479380ea1e4c2c040a1846e00142e6845f03b21204269847f099e02842bf477383b2321c2a98b510902134c12a88c51316028605084f687cf1734002804708c6117c03a81dd06ea280c46981db03b24164855898b0ee618bc1f384d1190d1dce002807503ba0dd48e9811b03b20f2c2c0847b11ce23144108b51013e13da1f3c07503ba0dd4504800523a6046c22c87ab13be1a7409881131141011e03a85831916234c6498553008e0ddc1f3855318e60dda1f3c0751f8e33d41e5868f17ae0fea023c8d300ea07741ba8a0b14060014645811b0b56076c2e68a1518320ee482c8fc70f5618bc4ef8773115222bc80387a5008e2c942778cdd01ee03d438389c112360f9c472477380ea07741ba8a0b08b2076c38a900b0d7a19ec1738681142639fc508877309dd011e0828fc700ea07741ba874b013e231402387e708f244fa649cc8b09e22c940988c930f563062649cc9309e2322c592813103b61a4464d93392122253264dc8d300ea07741ba8a03141213c45058573083e27ec2ae85cd17fa18ca649c8d3191613c45928131067207740ed8bdd062a0f1c60c4c8b80ea07741ba8c391416234c61d8c49837e048c27848d38b9a234c5d28b1f8c6e076c2e680d5163d2e9603a9261158b04ac89e81288f57076c2e690591f8e1eac31748d3974a01d40ee8375000a234c3c48ac517f7160c5054ac5800a01d40ee8375037e046c5018ac51352028c6ff8de50ae237d2562c00500ea07741ba81bf0236303c4ef810900ea38fc70b85711c91234e5fd81bf174a116403a81dd11a625645628c0f057e0b944f2894502b626de74689b71bc9303e0ed81dd19152b164ac856309e206fc22c80750b9a0afc1728c0f06ae379456285b2981f06fc03a81dd1eda37fc74b815b129e26de2508b9692b3116403a8e1706ae3922469cbfb037e2e946078ddf1872291c4ac809f11a6312405189b698931734624907508f531267e381db20b2116403a81dd06ea07643d58c4919ba0b6a607cba500ea160c6074c8b8d2a4ce2607cbfb037e01d40ed85cd03ba13c44818959021227bc34a913d181d2fee5d285cd164a49845fd81bc964b01d42c281dd06ea2c9462aca0b187701d458ccb1b16323a5a58dd0cb00ea2c6a592c0750b0a116459283571eda3dd47248dff0ada067c4ac4b25857e01d42c2845903b607747478e971c2e3a346f2856b05ca291c4ac89ef01461a545924c0fa67218da5d2c075000a17345d290c695e730dc172892515e52e962e6800508be2e941fb837709a6013c0ec84d103b6179c8118c72974b1734002845f17da304c47484ff1db204042a8819901d2191a22cc075000a173461d8c0f18aa097422c8ba508be18cc2688377182616025d2c459181e30ec03a8005224e16046098ba4906f304c1bb44599876303c645845918aa01d42c0883709d209742e681dd03b218cc31b84d1190e0ddc821872107be0f8408082db0ce223a430690dc991730ec60780750b023154635837711ce00142e6845f07e620dc2748c8b191f166c0804c8b80ea07741ba8c3b181e16042748c5518d6410c0ed83770a4a0c6412e8b15037e00142e6845f07e620dc2f18623079e19342f488e70466013c1b8871b190306644744c6b800a1734254845e906f00142a88ba50aa20ddc12e85cd08b220da62acc3b00ea07741ba80050b9a07646318c5518d6117c640855116a220846474c8198c601d40ee8375000a30ec2e68c6b08be28446408bab06ed32066078c5500ea16040ee837518c626a40ed85230a4a33d418c8a1513be1a047a34c6b80ea07741ba8c63181e31542c084e9140a28640ed912707e627fc4fd84071e12) (q (ReplayFast.packedGroup 6 0x168c20f83d5107a14820e6c1cd1d42041439480d50cf6011c03a81dd06ea12bc31180b31872283c4628a0b098a13042dd89fb0aaa2812109c07503ba0dd406a81c1142a1a44508913d141214ec023871f000a084c3c5812b04ea030c05d862308f2179213ac0d50cf6011c03a81dd06ea00143168625140602f45078479097225b41f78ac88427001403a81dd06ea046c06a81c1142a1a44508913d141219ec023809b063e0ce43c4846304260ed44d4825f8c5a18945018a0f09720fd2109c5a703661e843c088588383035433d80470136116403a81dd06ea076c002870d0e4a04944d4826f030e284434b87a7023607242d683b9201622ac457906320da1e943a5810506260c7c19c83350fc61e244e082b90fd9061e06a86930e1a011c03a80050b9a061c27884ed0b06155c255845f18be0dda0c3c04700ea07741ba81db0b02282c10989c4824b1c3406a867b008e01d40ee83750b9a09741db86d90c6e12bc61c83771416167c80588ab20da1aac03a81dd06ea0ddc06a867b000a284434b8553030e1e2206ac04708b201d40ee83750b9a0764092879b142a03544d486d90c6e0edc1bb84af016614d461c88c51416073c13c81c113be1e9c2fd8a0915520c7c1e883351ce6284433f82b71381070603a81dd06ea04943cd8a150b9a035431b8047095e30e4505859f13521b641bb8535076e18c422c82bf05ce0b7c0fc900b12da22ac2ee906d0d46284206ac1250792035408281c081ab01d40ee8375024a011c05c8a030162231425d809b000a035443085fb108e1e241e8896d14220a0c37c40d580ea07741ba8125008e02e450180b10f36285404d800513be2e8412f8377224627ec06a8a090e2e477c1ea40d580ea07741ba81250f3628541d98005024603543c4425f80ea07741ba81250f3628541d980470172280c05888c50976073c2d485cd0c5e1c9404d800509aa13444fd845f13fe30e45058589121a20c42a38a09024623ca092c07503ba0dd40928a1519ea01d40ee8375024a2854002811b008e11644d480c3017620ec257862307ca30e492c8721141e14d450589df07c20f8c13d85a10e2604e603a81dd06ea277c4d483b5008e026c22c800503b206cc3d087a30f021f0c12f82df03f225b423c905b15c61e22092c00500ea07741ba811b008e026c0ed85cd0e1a16b41dc840d086a277c18c81050e961e8c3d287c3115e1c5409289a9018620ec31884af18720ddc50586bd1426183c4c5827504be04e4504812b0abe19fa09cc04706ee01d40ee8375095e30e4505852515dd0496002807503ba0dd408d80470136076c206843513be0c64082874b0f421e043d283b90e4a07240ec83c317ba099c18a8c25024a0fa41e8833512da1e2450889c10a9204e413e8c7b0062262c48d88c50112094221ac00500ea07741ba870d008e17343458681141228442a8893306ed1036002807503ba0dd408d83b90b5a011c04d845903b6402c45787a50e96041418c871313bd0ade39482bb056e306a204c1db03ba450c18c43d783b6077418c8ea1078a1a5c1e8831282bf1e943a5415b90760dda06ac10508b201d40ee837503b614d429385250a9a15442a785810c8628444fd8a0b0d0203540af815b1d463ea42b78fa482bf3aac7dd856f1f65056e1928437081903561788f19086e3c8a023c07503ba0dd4631815f008e0fcc21a84a906ee154406a80e71351035603a81dd06ea318c0af8047086a12a41bb854d140a15441f9845d000a056c3c480d5037e046c1eb89df021227ec22c81db081214cc7238c4105ce449c717840713fd1026508867b0d32188c507827b09810f5e0ad807503ba0dd40028c630f12011c0af83f313f6151c06a81bf023610d40ed913d181e0c643498a15135219ec50883b70b5a0ccc254900b06ee22ac2a6906d140a1a84196865715da48944e0415f886a056c023807503ba0dd4002889d07ae057c26e8c4109da158c8938c510832318c504811b13fe118c4fd85a7097a056c03a81dd06ea00143c4853d01aa116415f8e3d1c2e38ec630802908121d0439d87cf0f1a3f8c0b185970dd9118e00284630f11057e06a804702b610d40af837708fe19640ed81dd0d521a5c311871f06261b0619b85e4898313041fa46a983ba07641e885570d523eaa32cc6ab0d3511fe03a858102b6227406a845903ba0dd40ed831901d2256450589df141219645408e4f05ce15bc73740e9986e249447f40d582b630ac02380d507e631b406a804702b603a409481c307c60f841f9837711f6154423f40d5808e056c074812903860f8c1f083f301aa076482d8a99009d03a602383f3086a056c07484cd0996057c02785290bce0cdc83c83e3184903a602383f306ee30b4293855101d20cdc2f440e9886a1734002804700ea160423083770aa20fcc0ee81db062a0f7c1f1847f01d223a223fc15b03b6076402782350bd1035621a815b008e076c0ee8fc7095203540e18377025604a42938314886b056c023843508fe474c360876d02551b0636082be8edb3f1c0ed81dd01aa04a418a869321d11b06023843508fe1324266815b08b201d40ee8375181e1b041728c3113bd11fe2588046886b011c21a84b088c72824085811a886b011c0ad845900ea16fc26684c9086a118c5d2847f195a1b0423e8af3057d1b06027807503ba) (ReplayFast.packedGroup 6 0x1407a8fa709d214b209dc08b00ee2aac023807503b600142e681dd03b204ec1bb84cb098e133402790230c6a178c30c83d120b60f8c1f581c506de1c240c1815709d2446c9044157808e071400281830bc60f442e68619012a01d40ee81d91f561a9c29787210aee2bec3008adc827701dc02385bf0aa2153487581010e360cf4027905681df011c002817b079e05d2058c9ab11da00cc45f408b80ee011c0ed81dd03b20c6434a8693066e08d42f184cb06ee2a142a9804f21d61c6a03bc04700ea076c0ee81d90116097405883190d2a44f4349811b0cf6061c0778337046a00ac03b8b9102b642f429a854d0a46479c7d586570f7621bc53f895f144e295c6698a3881df076c0ee80b102ae0c62058c0b10e2204ec07785dd0c461a62077c4ad01dd02c6058855120bd02c6058907e827702c40d683770aa204ec83f412583b6077450d81251a7905d60cb8370827706b41bb85530aa2022c12e8b910bc605d409d8623079d04ee1bb85510aa6178c02985c50056153429a809b008e054c1e081b10fd2195c33886f70f761adc09d877d17ea1e7444286a514fe4a944af41b196f20dda0bac1ad06ee154c02980b1046217145c8802b0a9a154429a809b008e01d4002872106e20de40d8838f072a0e4c0be853309ba15dc15e8b4b02ea23f425b87ba82eb011c0a986b702ea1e140788918836302c40d683770aa6014c118837100ea1c842e28b91005615342a885350116097404d8aab008e054c00290bd02f6078c1cc83a10a6613742bb82bd0d9a2bec0d886b702ea03c44fa89e910be27da0bac00512be05d442f89608363013c02985cf000a077447988f711e223f44ec840705423cea058c3d1016217a20d6c5bf0a6104960ed8a1b189e346a058c12507a2022c12e833d0bc602c43ee411b816a0eec3c540f1876204240d68cb28117301404540d583b6076414580e707a208d205ac07503ba02d2045c4ad011502d61f083e906dd022e1bb854d0aa61544078808b135202d406a408b86ee1534045853309de011c0b888e881170ddc2a8808b100e1a62045c07503b6077418c869321d2022c1dd836f07d21e2a078c1db03ba0d2c08d83190d2643a4045c1b103b6077434a83190d26061c03a913d06ee14d42a685230116039c0ed81dd063219ec4d589bb11da22fc19984c300662012045c09b008e054c03a8005016a02cc07889ab137a24fc4d890bd02f6019404592a50afa26b462c879f089a12f42c7881508ed06c60ed81dd06321a4c0c3867b00ea44f404d804702a62e44029804f0f6e133454289bb11da26f449f854306664a9444386a2830f154c09cd02106ed046e08d81258aa6417a08dd05f1c7a15442a6811b01ce269a08dc0d5016a02cc4768109127d03560278c8e81a301d42e6862f0bc61aac39040c389ae31da023cc63008d02c600284cb17c1011e023807503ba0dd400280d5030e049438f80b10db20ddc0688a0f0c46030c750852706b621da068c07503ba0dd406a8187008e02c436c837719ee281429a89df13520ebc33d809b08b200142e6863904f618cc2578c3914160afc17281f912da034446280b3052e046c2d081b302721e841e8833d20da284419689c081a301d40ee8375030e277c22c80470162173431c8633095e035409286d906ee33dc61c82bf05ca282c3958a050e3e19ec00280c5039e13147dc85bb0a4e2822058c45900ea07741ba818713be011c13380d5024a1c7c0d8887707a20dc41bc80d10c4a283c39581c1039a02c446281cf013607244b683230e6a0b8c15f41c9917241e2068c07503ba0dd402381c10162231406a8125030e1c7c0d8887706b60ddc0e6862d140628242d18625141e12e404d881f01a20f542e041c180ea07741ba81250c5a280c0d88a090b4603540c3871f10ee277c023809b000a046c1d8811303661e8c40f83d513f6156c0b08376836301d40ee8375024a18b45018625141e12e439580d5030e277c33d8047013600143478a11064e070408d80bd039216ac1d8865b13f616c42a2887b110a206c3ce884f094a06c4226856517f5070603a81dd06ea049431680050b9a2da42c090c71632282a092c07503ba0dd40c389df01aa19ec02380050b9a285434e86990e4a04941d983d11352099c137837106f207040588a2d017223143c48a030c5e40342ee896d0da20c9445882830fdd070603a81dd06ea285409289a9030e035434c869d0aa2277c1d9867b008e026c22c800502360d642d680b52016280c45787a5057e0b9467d418781aa19ec023809b00ea07741ba81db000a07041e981871422084c89e87a7142a046c09285ad1352402c13788ab115e1e943a5810506260ce498c8788830f035403a81dd06ea1a440c38a148427070406a807503ba0dd434f8697042618b431189a904f6283a109c0d50d3e1a5c38f81c1008e01d40ee837503b6001410983d70626030c19b862512da0a14507421380ea07741ba8a0301aa1a7c34b8a090a76070433d804701360014082827513f6084c0e6812b02c21e1a109c5cd135218cc13b85df12d90736023807503ba0dd431280b1141e0a1c46241c181aa19ec03a81dd06ea00140e08a15227a1a445048a1104261de43c4825f1d42041429d80d50cf6011c04d807503ba0dd436c8377039a280c13a89fb17da16044538c5484eb)))) (q (q (ReplayFast.packedGroup 6 0x12f429c806f01ce13c448f40e7808e054c0bb817112c624dc2d38113184e2a5206acb5b0d3a0d0c23c80d50d16304206ac5a50e4a10640238153000a17344f088c313c6262429c84bd039e01bc54a8919023605c442a846115e1032e03680330116032c023402f8066022c023806d005e032e0c98b5280db00cc04584c706ee157c2c8402f80e601dc058869d0066022c1a184790832035401784f30a7e13b4036858f01ce032c46388c3097a24c2073c1db150207744fc8a2b05da101c7c382e51cb9032e29f80e713be27ec1d980ca81cf14fc0ed869d09e613b454083ad0196278434580e701df0b9472340cb8b4a1c942348803097e073c2c784070196214458340cb994a00ac21d406d80e601dc05884f309da14fc019808b068611e403a85cd059a278c46489ff147a130c34581cf10f22a3451a837718d615f2017c073016200cc045834308f2173401782cd13c623244ff8a2f147a130c1d981cf0ab203dc1bb89c709960c841bd8cd7146d00be06a803301160d0c23c8073008e054c03688c711be23144668539097a1c942d280f701ea230445b837b0396165c017406d816200cc039804702a607740e780ef13f2296c50a855901ee03d41d3837713b624dc26582a106420dec036859714f630d406540ef81aa01cc03b80b10d3a00cc03a80ef0b2e046c092891b126a24a407390c90542245a092c0f301ea28144e682a101cd046e3a889e881df03542d28725016200cc023815301de27844f48b5701ea401c0c5891881df035425f81cf00e601dc058869d0066022c1d98a8d01de20c44fd40ef81ce0a8407780f301ea2732077c343205600ac25f80ef01ee411c4ca8173125103be2d28725097e270c48b853906fe2202073c68b18c90356039807701621a74019808b068611e40238153119e27ac5348a311412073c39283b301aa29442ac80f706ee274407a84cb06420dec4958a610b2e032e14380ca81ab233c50f84c3146210640238153000a076429f858f080e03544cb8291089e411c1288783073e17e44e8892b10a6299a06ac725039e01d40ed806f04fe0df46e48d9f1b961c3c17040b1811601cc03b81db0b9a077418c87b70d2e1774318408b8bd200cc0508ca500a213341bb4073806601cc04580a18abe17a2045c077006601cc04583e106ee4544815408b80ea022c43b83390f15022e2af8ca5104e0dda039c03300e60f942af880680e7022c019834308f201d43168077008e00142e681d90b7e132c263902b01620e941f183c7079a0e1c0c1817b133e158c07a80f30f0613b430c90dd02ea3dbc6da81871c86076c0ec8ded0142322403992188163131c20c8033068616fc04580750c5a01dc02381db000a077418988770db212a40e2815b01ea05ea045c033068611e403a8077008e17340ee811b0782170c43b862306de157c1c9839506ee2fc430b84c700ff0f740ba8db4806701dc01980b1099a01fc04583c101a9022e03f811b00ee1a7401980b1099a0ddc0738ca30115039e03f811b00ee1a740ed8033027607640588297046a2e44045c0e91c362144723407f83b600cc09d81d901620a5c11a84cd011601dc0ee8377024a2cfc18c807f035a0a5c0ed81c50e6209c4077407f87be049405884cd06ee076c0198077008e077418c815701ce178c2b083cf037201fc284804703ba076416d8d4082af077405884cd06ee00cc70a4125816213341bb803303b207743118cdf0bc5035603a81db03ba0c4c43b81570e4102c6019808b027601dc023807503b600140ee804f01aa41e482b83e307d61a541b780b102ae1b6425481c5021b15f40c140b1806604ec027907907c6077403a83eb06de076c34a829904e6415c5c480d5011601dc02385cd03b21c8408681c11f4219ac7d88bf10cae1ac430b8377098e05d457d80b1024a35d46928d6f0a3627aa058c0b1036236d47a88473039228ac50f8a2913c20ebc3458380839307642fe8437191106c6002857e821b013c002810d024a15fc0ee82a1057e3d047a38cb11c71043636889a713c223c44ef88c313e6130c19583a90efd00ce09d807700ea0f841e88337016a0cf434d872110a2184c31381b1009e07046ab80b1021a2784478803311850436368810d11fe22cc48488f304f20722086c69b021a00cc13c8a1f144e27ec0e4c37b214d04360ee88cf0fa6043472a41c1809e26fc4e188ef118200cc09241b182760cf402382331a8222d20d6c04700ea00145c881ac811706c4045813b00ee01d40ed80050b9a0f442ee88f5098e1334027907917120fac30c80950e1205d46a185d71add022e03b813b00ea076c00285cd03ba00ac06a81b107a2177447a90791712131c26683e307d61a5430c80950e1205d40e086d9011639842eb8e34838301d42e687210c6106c603b85e3099620da0d6c183095e15f20abc69d0d560f9209dc5e7099638b42f4408b8d3a1e5c074407780ee1664636807780ee2aac045813b0aa60ddc2658157035a178c0adc343205600ac26384cb008e07640ad80f3032a064c3af834308f201d42e6861921ba08c41b883a502ea36d456b8186835b011c00285cd151615dc296418793c6271c4398a3711920c841c1864082eb173430c86011fc1056e26384cb09660d0c23c81dd03b22d4c081866b208e147437a83dd0c0236d20abc553008e) (q (ReplayFast.packedGroup 6 0xbc0a989e511e227d44ef89f9128a16a435b80ef198a469c3d040ef928a00bc4f2809b013e16cc23d88c281ab04a434c8075000a011c050817b07421c1c0178657057e03544f288f113ea277c4fc87ed075a21ec831900c81ab07740778c2280671a5c204813110a200cc058c55d1519028603a81dd16d501b6036837680ff26f44dd8681134d01b6036807507be1424383406d814201fc03a83df0e0e195c1f18049008e19dc875806d016203b432340b1808e0284017826f136501b601780470a9e01b409580b113660f0c1e5869d01d2214408d8438816304ac01783e301da4c1c05883cb078e0274068c0e91bbd02c609581db03ba1a5c18c80e910a2035421c40a180ea0f7c384802f079a0f24835407f87c201241bb855d0296415c0504049998e00bc0238075000a1734383870307be0e841ca818106ee156c2a8855709da15f422f860d01a100be09c80b101f201240ee81d9005e19ac07d402f827202c402483d1005e01fc09d851d024904ee09c80b100920f4401781d904aa049407c8005098e29f203fc13b0a3a01fa09dc139016201241e8802f024b0ddc2a8812b025a1aac2fd407f81f2011c26584c7099a427403f40f9827601242a8837702722aac017807502b603e409290dd02e62444294850c82e71414958852a82b7011c09c80b1027601242a88377099a013c26583d1005e076c0ee81d91f56179c0d090790a560f8c277831502d604a209dc139016201241e8802f008e00142e6812b025a05ac2fd813b25aa335209dc04907a204e4058802f008e04ac09685fb0d222b0c25884cb10c504e65dd8048816300bc09e80b0826b07744c4898b131e0a84584406f9182261c03789c6816301242af81db03ba076409a80b10cd603cc1bb84cb098e133428e8adf04aa0f740ba8816826b01242af80f506ee012403a800503b2132c26384cd0126049412a83dd026a05d43348702826b076c40b4125898e132c02480750b9a1474334866e816301242af83770092011c081819500ea02c433c870907a2173426584c705021862059c97b12ea22ec4be8977039e18f2058c049008e040c0ca80750e0e22342af85cf000a17340ec83770996131c266851d0bce113c0ba85b91eb9012609c80490166014c11980b1005e02cc0248053024a04ec14d8047026a06dc0da862306e21cc40cb815b11d204b20add2350d2e211a09ac02f009202cc02980b1005614d4082804700ea001409581290a9a149c292913d184a16bc1d2818323ce0404023815303b607740ec8ffb0cae1eec09a874f0efa29fc4af879d0b5a06ba059c13b024a012401787e7016604a42f48147866e415a09dc0b1009204ec2a9854d009e051c82b8157976a04020a3c0490bd104ee0928049005e04e4095812d0c461a5c42385e8827302c40248147005d049602485e281cf2af40c140b1809204e2025c3e307d60dba024c4c906ee0fcc0178105008e14d42ae855522462b0c09581b700960cdc61280490cf61a5c31180779f5a1b4402381dd03b203f47d5816b0cae02c425a88ff120e240c47e8077116502c67d68a6514ae29d453888d900ef13142dd404b805e011c1f9855d025606dc89185550a6a041403a81db03ba07640258335062a19ec34b862321020dc416d827301fa195c3f2816b087243742fc848706621a8425a888311ba241a025c5550aba0402017c04b03b6077418c802f07e62eec34b83c70f16188c360404b805e0fcc0258bbb0d35012e01783f300ee083402580e70ab6214431185e4809700bc5dd8077009600bc05880e717da032c08dc44901a9039e50e802e816300bc26480b106ee112401740b180ee27d4025802f09920fcc023815300ea02c447883770aaa2fb44f480d5124a1e6c4fc80e713be044c4f791e702d6176c48c837f0319044e36184df1f89039e023816901f903560ed81d91c6e389c1078d28816300bc264878680ef00bc2648377005e0fcc03b896b0bc202c44288bd9009627d42ae806d11e224940e280b30172230c4d382790bbe27cc26283f48163132403a83e500da1c8203bc04b005e13241f9807500ee1e6c1bb80b117b22fb4065c1db03ba1a3454040b190a21a2c2f0898280ef012c01784c907e601d45dd83770aba249472388510d0a1c844bf806d83b607641f083e300d9012e01784c907e601d40ed81d9009629a41f28bbb10ee188c1f083e3242225dc036c4490469012e01783f30e1a012c5dd8850809700bc1f9804b12ee01b4386869d099201dc3c3808a80ef29740238075000a07640c08b0d166a27441c88395132e299c0f086bd1de9012e036802f07e61c3403b85e110a2022c2ae804b165d022e52e870d0d3a27ac03a81db03ba022c50486c31f323ce41728e6e811729742cf89eb0766011c0a9816901d225542b381ae80ef1324023807503b600140ec8181166a02d41f5823500e711241bb406d805e0fcc38684c917760ddc428855d0aaa03f4386869d008e05ac019c0e91c8d00be023815300ee00cc039808b068611e4058802f01962d6c036841901aa287c4678a691462265c25f872501ce05dc0b889551256197454a853510f9039e1a18479119e28c40378725097e073c00285cd08c22974578859f0b122154528903101ea00ac0b9892a81ab2d6c34e834308f2076c0ee80d513f228f451588df1346) (ReplayFast.packedGroup 6 0x1403b802f03b61734018802f006613445724031a0ea09c2002c0330c96012401984b3005e011c03a81db000a17340ee81d90c6618bc67a867b0062408c3db828b00da026c83c83e907a202d419e8bab0bc6135c0b086d1006a019484e8093089e05ac2fc806f00fe18ec8f5886511664c6446c407f9f5a00cc259802f120e292453a859d14d901be51b91eb119100d601985e3087a135c002802f0b9a2eac22f867b096601d40ec825119de1c240ba92b1006a01bc56b813511f228dc4648a3904fe0fd201ac5ff0b0d00c601980c300da01fc0458047005e1734319804900662f8c002862f0796077403a81db20b20dbc0c1856903b200d401884cf08be427430c857d09ee1c24563861d02ea2b72045c1db005e17343178633079601fc2b490590066011c03a85e7099e427430c8709011501fe03f802f000a00cc07080750b9a18cc3178cf50796011c0ec809d006a133c0c485e507a20dc45f28b7704aa1c0c0ba8771032a0f7204ec0330bce133c01980e100ea00bc2e686330c5e33d41e5800503b206242f283d106e22f945bb82550e06022e0ba8d5280ff00cc070809b005e1734319897d1176034c45d897d006617340ec8035099e25c41c5803100fe17e42a08cee80ff00140ec8b9c80db012401985bf2056329431f40498066192c0248033005e011c03a81db0b9a18bc3198cf5079601b40da8271051601fc096868f07f500c647588bd0062259203fc03300ea32b41fd406d809201d456240498092012e3258032809301b40248033005e011c03a80050b9a18bc31983cb0e4214a403f90e509a6117c2be804a80ff00bc2e6862f00ea18cc1e580330e421a3c7e383aa80db0124098806d005e00cc002864f09b202f40ed9339006600bc639406d809204c419c8033005e01d42e6862f195a0eaa024c1050066011c0da8121036e048c09e807f07d60124327806d006600bc023807503b617340ec867b0fbe18cc811856917e2179c26786190e1205d46fc85cd0c32011c5f8808b07ba36d2045c5cd0c320014017845f008e2fc401984b303b203cc07a816b083a02cc3b8806f026a07846448ad7031e3b9a03fc02f008e06dc0da803303b609c463940778caa00ca036c02f00ea1734319862f0f362f72025cc1d030500ce019878715ee00ca024c07503ba012a019ce2d0066011c03a81dd03b20124036816b00ee01fc33881011f560cd41f0812919d603a434d8e470e42214203fc94b00ef17a4023804900da05ac0c98033005e07740ec8077052e03b44d9807f150a19c4080833d1f5501fe03a81dd02561edc074869b1c8e33d44284077808e0124036816b005e076c00281d9017a013c0a3902320ae04a404e833d02022a14068406d80da011c0248195006601d400281dd03b2060c03b879b079a0ddc03f81c50a4e1f940968fb506e23eac2aa808b15a6051a045c04700da00140c1807500ee1e6c1e6807f038a0ddc29380491f6a06544a6837080ff01d403b804700da00140c183cd06ee1e6c0178049032a24541b8807f0d3633dc2a7815680ff011c0248195005e01dc036800503060f3448a837106ee0cdc19a88a3020101de023806d000a060c03b808b00fe1a5c34c80d506ee0cdc2a785e88117011c0368bbd005e173458f407f80da012401981db03ba0c641bb807f1826214404581db03ba0c6403a8e47019627dc4ef89f90d7e3dfa03fc54d11c101de0238049032600cc1f083e303721f5c1bb80ed0202155428f406d808e01240ca802f00ea17340ee816902e20dbc60e83c10c6d01261bb80fd01f6076c0ee81d911d2155428484ff0a0e01247fd88d7176a07640ee81db1ff6011c03a800505b6454c1ef818110ee15f442882bf03ba391c7a38f730d8e3d52024c1dd03b23e842aa84f3056600bc0238075000a173467b892f0302158c2be845f08ca1cb42f4820d00921bcc7a88f4f1eae4ae47a9404980ea07647658ec91d9e4ae47634033808e01d4002804900da028401983770e4201dc0bd807f01f6432407e407f83b607742a9869b06720484189407786ee012403a83a10e0e01dc2ac80f30ced01de024837700ea437403f804900da00cc1bb80750e420e8438390dd0a6a19dc3ff867b005e011c0ed85cd03ba1a6c19a831306e20414561812b0c9218cc23d807680ff15543964033809200bc02385cd006601fc07780b106ee154c07881b5163d03c634c80470a6621ac27740b181e201fc024885101de13b434c803300da0284023807506ee02c407c8677023605ac5ec808b0196277c4fc89e9022627ba045c08b14d1046e03a90810e1200bc02380050b9a06042be845f0c1a2f2a07cc075244a0402078c07f11ae0dda077c07521920ddc07785590e0e0e8407d40ef8eb20dda03fc03300da012406a833711b601fa06ac1db03ba0c543c581270d2d01fe03a83e9066a19dc383403380da0284024804700ea076c00281dd02f60e84383837700662a1433b807f066a0c54293878a80ff01d40028047014205ec1d087070cee00cc2a9854f0a6a195c86e802f01aa03bc07c811b00fe292c3408a4e80ff00bc0ed85cd01e2026c051807f17ce09c208dc95f0d02258a078c3a7008e054c4eb888701e103e65088681142903c6023815301f22424078802b0b3503e619386a481df01d40028047014205ec1d087070cae))) (q (ReplayFast.packedGroup 6 0x4da40d085c70c29034683786148187175c02481db00d6426485f836b018617cc0ed804900d60dac84c82af18ea1c6439340c383ee191406880c306061bac8078d850ad2420c4d240c38186087a068c5ef01ea1bf41e386de818742440684075886633a2024c5d702e2076c06180491c0e003400d8403050a290c0238e088093030c03a8d13018605c400880151c0635ec0248b7a850b2b1c70140758186344c03a81710186076c56381531c02381c70183db1bc200943a08a430f9e38245aa82851c15059e66e8ce5055e0b3c0b3407582e2030c0ed815324f201d45638e031c0e37840128a43154a3822061c3d7018605c400a800d07bb2b1c6a543d78bae05c40ed8ac707ba3d6208fc5f30e3221a46c240c383b605c41eb83e50bae00540a985d507b62b1c01084091cae3e7c3e4819f05ca056c82e8f9d023e1c6415d850f0d2e030c27643e583b605c41eb83fb0bae1754010873d0f9a054c1ed83e5148610265638e571f3e2d540ad8f9c87f7076c1fac5d71eb10f5e2eb83d687e7143c55b43ef958e3d2a1f6c3eb1f423a7a1eec0210e8a0f741f2caa51eb90f7651d8f4a87af05c41eb8f3c87b7100c0048b6700c60ddc22380e517510f5e201901480eb04f41588075156d05c62eb817087571c8c1d5915a87ab1c642f9870b0dbd05c60b885f303820f4e00a8f4a82e3175c0b8421f839e1f84834927f043e1cb21e8c56d25a105c60b88f5a832341a40c840b3827a0ac4059899a82e337cc0b881db00420f447ac882909e610742328b5c87a33d64010874510260f3e7ae8fd51e9505c60ed817087733d149038f3a82e304e4010873d1fd6000c3f887410f623d642f78f4b02e2481c322820d1ebe3f5c11b8bde82e33d2c90393951ebe10cc0b843b79f9a4b021d8cc7520e50eae2798968874b11c45ae431b8e8a0c6a1c5c5d71db50e1e2eb8f5a870710040d6438189ea47c21bfced7002636621becd8b001634c20a5c449029617121bdc4f309be2e3a1bcc02900221ce43aa820f086e0d445d3919686b7174c7c343338baa3d52198c01b09d50cb615d825e8657121480d876b07da106215cc015002236b2142c505197905c60b88cbc84fb160c66e42758a2e15ac951421f8d72460c1a082ac80d73a3415c8e7100d609f414282751c2e3a5c745832b1d0e087c28b91e9152220b46f287d124960b748a3822b1d250cae13a830704f9012628184ed0a460ddc0248416857304ec142406b84ea09f404582851d1a39c4747813b1d2e15ac03582b9010634b215cce8b001a00747ed406b9d164b7403542b78a2a42e2142ce891ce2005474582b704fa09d4142801525ba09b4195923d004e0ae2142c32d050a0cae65d916506560bec6468370865b484c310916b1dca0a2c1128371065600740118d0886571d145c284f309ea1654749432780460c962b58fda864711ac5b2431b902645a2176c4650de50b9e2e98e9485c7098c8b142e1804624f216fc43712790b0e15d800d12e50afe2b580198a32006485c42b7856e3a3a15ec46b251d0ade15b8e888573007468b42b784fa09d4746808b1ce23a2c00a84031c2e009c52181cf1d210a1e15d92e8850b009c0118ddc811714a4045428385764bc213ec27d1d290a0600b8ace84ff11944d2427d8ba63a2a13dc403181109de5af8b6d0ccd09d62058e7884e7160c800425f80362b82128d15b180e1c8a115c3ff031a090428585950c164e8210fcac71d1d0876222913e842708f43d690f083ff00840c341238566048c9134005800a409a0fec0051a8d068e00281a283f3001484d41e3800a32120eec00517e5076e0028dd083b300147e441cf800a47da0e6c00521ed072e00291b4839300148d941c1800a43b20d8c00521dd06be00290b2835b00148434191800a42820c7c00521c100260028008831b00142e8418b83fa07fc5db4187802a3f3c0fd913282eb1a9c37e8f290ce60d9c07a417389ea4d120b8c4f308210216294808482c311ac00a8b1109e62afc86786e705664ac20adc005080617442828cdd0da64e820abc75516dd051e00283ff23ed04ee0029166827300145ca4135a4b21b32095c20d046e049e9ca8c15134904962358098824708dc3d9411b800a2d22089c057205103e634f872c81eb17bc65e82c3059219b43298bdf0bca1ef482340f18a1e1efa077c46d032103b68e9812881d313cc08e40e1a42618842db815d043e285a06ac645031103469ca89490db5032e0dd80ba818713cc34f8e80806700141ff813d0012142c20e90d102020e6401940b5800a0ffc16782af0a16040c1c9841d00660022059c0e304620132058c3e9205d0286167936e813b10dc56a408b800a100c18884f10d3a174436b858280ab46a48ad80f7045e1c8c2228c3d09a60152042c4f1061240442c1407f886e104203bc50526dd01d62928377133604f473b406f84364a52036c2d10455012e002904a8093110c21f4047800a40e201ac46125aa1262019c085033500c618d8370805f038c10e804c800b17340178033096616fc0248005005600d42678030806b00d4017804b0b9a18cc31783cb000a225c0194035805e012c0028033088e136a018c4d109a62eac018809b0c5e11f402380d3118e232c01a88ce808f00140198447005612cc0178a251492298401ac3d5103a0f6a018c03309a2) (q (ReplayFast.packedGroup 6 0x161e0c78dae885720447f68741085631122bfcecf1d7e492c96e82dd166638722b3c0112405159628a8a9e8ac3174c723455b8ba63efa249c1b500ba124c5de45478ba639a22a2c0d70099150e00e80271a55150601385171fed14fe1228618892705f41c984928307060c2e4817c8153005c054453d8806017a27dca1909f60ddc2458ab08a771ccc7ed45398aee180a297c4371661149e7768ef3177e366a292c1450a4e2b0a291c745016f200440987fb016d14860ec840a8a3f15dc4a3405f80be002228ec5290c42474c49c451b84ba2f6a27fc2c9055913de269906721c913ae29484f089d30b745c540a9801602a2270c01d004e346226fc1d91b1d09f61bb84ff2085059e0b3827c895717c402f84ab16a2117a26ec0c50125124e601836e85d3124c4d240e985d2146400f873d01d2456226dc5b520910c6e009831a89972a8c78340f185ba03c2261d11905491306009925285df004c177402f861600bc1b844bf802a004c6c444bd8cfa1b2a259c013096512e60098174896f004c5444227844e07c225acf7d228e3b3a087d169101e204c3c787cd021d12ce2368fd322d112be02582b8895300547a644a585761ba448944999b2237140088ed4892f0a5c86244879d6600446cf448592de387a234c4691a7e002c6cf447d88fa00540078d3288ff352c0068ec088fb3b440068d5a88c74524231447b88f6342c00a8d1088f700340078de888f311e4006801119f111e6685800b1aed11de4228e2a88e733fc0098d4a88d3003c009846719f9118e8c88eb288c30d5c2b892fc88bb0b440f944598a0a2232227c6e915fd110e1488206858b0dc413289a0842f0bcc17f82170c560dc41629072887f438c0fa4081810207c221ec46b22a910ee236926480630cdc01844399a1a1b8a21ac28b1319105e02c8ebc88230f8448e440d80024c2a15cc2b926110216560808488171ad45a643fb89d243e21edc28b142d0f4e26689ce8093077c024410b8b4e042c719885886f3004c5c3427786ae2e6c62241738ae23f6a0abc6e904ed03767b88cbd1edd02ce0ba8f3a80fb01740024049816601240e4804901660174002807d0187175c1e9407d81ba0f6c0b98763016601240ed83f500fa083c00d805d1eb610dc1bc8db307f611943a4920505661fcc0ab8d4080fb02cc2eb801b02a601f46d7801b0186097a03ec6bb08da01f4204c40922f50f6e06e81730bae0f6a1fdc20f0036064c8fe8093046e03143ab910c87b702cc79e820f00364e1484c43d58e321b320b9c5d71a99058645287bd21aa0dc206ec0dd0ec5052e02e8193268103761c385d707aa0fec02480b300ba002406e81f702e636bc0c9814b01ae2fc4049823708ca12341ed8f5d027a38f429682e521f63d7c0b08f61063214644f641738092076c032846d081610242fc817288174d148fd8e3d0a1e04f4561440989e613d407f43d581ba0a120b9c23d07a903762eb83fb0166012406e8daf213201740c9814b01ae2294838809306ee0f6420440dd9eb6426416780dd1e9611b471e81731ebd102626791408167175c05943db81ae49142e243d5892e09544c8412b8e8a1fec7e5812b1f9d02ce0598b0f1eb505d63a2881308da45f48b440b383b601ac02480b302ea0f542eb800d00220eac0c78d0487ab175c1e980b282eb02cc008801503b601242eb8174816704ec2eb80b2879f0aec0c540b387f602cc0ed806b0be60f3c7a5856d09ba3d7c85782bb09ea4974322882b08ca2fda1e7c5f30ada3d2c1e78645197a1bf41ea43cf9e960f3c7ae88090fe2215c2ea895d1ec10f5e27980fe877319346c242b78a2a145c72e41fb84ce0dc20bacf9b031e373206ec13d0562266c11880dd009905c61188c0c816702cc00a83da8167076c035804901660fd40ba8e39004a1d14416881302e215b42028fd507723d0c65e84f303f63cf20bac3f502ea0f5c901813b1c7505d62b68175005207ec96f82b709e613d4191840924063912204c2cf197a4dbc7bc4175880a15b426e8e3d004a1d149ba882d10263d8490383cf02ea3d7a1f2d2031c7502ce0ed806b00920fd4059856d02e2101479e92df03f620b419184f3077232f47a140b381660f6e2eb83d782763d2a059c5d707ae15b47af84f524ba20a4236801b1b5e02cc6a643d7a2be0c2439343d589e6448430a43a5847a11d461441719e76063c6d58f3d00520e940b885ef1e8507fe7aa818f1b7107ee01492df1fb620b43fd84e1083e1042024c5d702760f4c09d804881871d143a082b3105a1fec3d887cf03f5012602480798bae37ca024c76300f2030c0ed804900d60f540ff85d705763d6c76e8f5e87ab00843a287fb105a1ddc3e787b1030e0acc0fdc05903260784446834b09e60a9c64c81fb08ca2c147eb41e1911a46745fc407980f2175c6d740ff9ebe32f47ae407980f21d8a03ec0030eb61d1442e8471047a18247e5807d05760e3203cc1db07ea0084001875b0ea611b48bd84f30bae078410780c715c200e403c82b3026603fa0f0cd4d03b60124035846d22f613cc8e880c318523d6c8bd84f30e8a1fec902843310261cf427a81e105ca442408e41e183c23f3c181c2b3020204f471e41e1841a078489f8ced1c8e4a7c72242858bae3cf210fc5f30e324d0c1ea417183823cea061c5d701863cf207ac5ef0dfa) (ReplayFast.packedGroup 6 0x79c238806b26ce1ec21fdd103041a492c16e826d152e0b342268019080604d41fd806b03b24e941ab82a70f8e174c3d48f79258236e2215c40303190fee136923d072a00641f2c40303b10f560da817a859b4f4c130cf6b0ba63d6212dc81906ed060e5538f4c82d700540c1411180220034682403185a622b200cc0190222492c17f88232536440c12d8030822304447a09103041a492c16e811100323b1c7ad90bb02763d3c0b58015162e3dc20c1c00d1ad5044600c811103060f549e48f3c830704449e980191e7a3cfc7a18ebf03063d1409d8f3b002a11ac3cc85d31c724b747a34183a79205ae2f99103249609b49d792dd1b0a1c646d183fb0dfe1b72088d3d3003205ac13081112496440c16e820d059a3b0c7af82bb176e005400885871e95044600c8261022209b48b89103249617bc9d78d850e320f92088d24b04da45c4881805d0222060a130c16b27a6098400c806b24960b747ac9103041a09b48b88ec31eba04ec8578f4b002a04545a18bb71c7a13cc1598ee50cf20b8c37f837084c30064136910322e2098496e8d850e320a641fe864b0bba1bac90e83fb10710f5613683d487cb19246d183fd09290dfe1b183fd05f62ffa0c1c0bb052e060c2f786cd0c8a48f43678617010e1852166c5ef1e521bf4359832e856f1c044ee42698ba63f020b5c16b27a60064136924b220645c413492dd1b0a48f40af85dd243a2f24849854d0b123eaa134c26d04c201ac9e1923d04c7174c1108d5684c309b4088923d04da45c402e910301760a5c1fe817b0326081a110c00d003a2dfc0f2c42923fd00ce00680328367064c6a08981205d05ae0d9816a822309b408841b384da00643668719276d05ae9e98ec51d9200642f9910304da48f469885d31d9a361409d864b0bbe3b0421b846b09220b320afc5f323e5044e15d8ba3161504460da912880e332ec1b8401980e205ac00c93d300d6044418390bb1eb504462c28375022607640888f748227492c16e826d013607dc7ba8f411eb636cc7b2835708c200442b882a7179a1f3c3e583b51fce223c13086cb02be1f12088cf411eca0d5c2b88a0c80e33b1c00cc01902d64f4c038830704da492c881900300d60c1417f8111022606cc7b18e3d1eb23d841108dae836700540d9856f254e15820d9c0151eda480c724411380ae30bc21a8371058e4472088c53300d616147398ec30226174c0ec81111c4d044e20281130ba6389c1bf9202822712649538e2280e305ac9e985850032492c1ba82dd00e215cc5cb8a0d03b23d6479e8daf054e2ad48b440718032098c9e9816b00d6492c16e807102264b742b78015254e38e41ab82a70f9e10ac71f4113802a044c2e9842b0f9e4dcc7a341139e7e15947b540718032098c9e9816b00d64e9496e8f6d00e204547244071802a480c71c4033803a1d0200cc033060e05ac9e9858500e201ac92583050a66006473a8f4b060a0c1c15b8a5f02260c140d981e500220f920f2c5d31b9106ce24c92a71cb100669258305060e063c0d9856f03ca3d8471e8daf002200640ffc0831a9907960f285d303fe159c72341e58ade174c6e981e51cd106ce0d98f6283cb004495341b384d2174c6ed85671cdd044628b8a5e80e300cc1838a96806700cc0b5826327a6161404d81f706ea110c136924b220601ac16e820d00e23cf479f8dab0022480c71c8621279101c62b78357054e2a7c97e8bcd0f9e1f1c2d383b504c21e447f687a90f8a058c93b87a51066164c29b81b309f2145c08881e500e236ba019c16b04c64f4c2218f571ec63a5c7b68f491b7615b400892031c92492c96e82dd1efe145485c84e71fd200744168c430fa200cc25a444386ea161402b818f00122d3c73a8a0c84d3174c7e1426382d62a5c9d792dd167201ac2bf8ec28443146423691e48303174c7aa416b82d60604925910305fe0882102c05d032622940b78ab305e60dc4131844321a906060b5924b05fe440c102830700620b1c0ca85a482d74c440b58f4127a605ac02e8005030209a4136924b220645c416e820d08fa064c81782b31e9e119c5db447d9e9e36cc7b28f5b1aa211b48cb4269836a124c13690ff1dca45c410391e705c6267c56d91fc83033b1c0b5d311030205ac0d6840125ba15f42ce416b83020174002816b1e7a11f41368207033a4b7492b924b05ba38e428b937883031644136917105c6165c0da849304d243fc4cf837123ce0e448fe416ba62206042d185a10ac6017400292dd04da492c881820705ba08340ce816b0b4a0acc15187cf0f8e1ea42a085ab18163d2a2d5ced31a6e44147104541881615045db8e1c8b4b09b48b8902e8b4706042c885a1835a166e200857c8b2309b41cac591036a081a0c0c05d000a124c2ce840b0b361684761826d2496440c8b882dd041a2edc15982bb1ebe4ebc02e82e325620dc41ca83a103011686249859d0b36168402e93af000a124c2ce840b05c632ec1b8819503020d2c1c783952562492c88182dd041a0a9c5db87cf05764bdc3a045a180ba0014249859d0816138492582dd23120a9c1a58181032a167e8b282fa8b3b064c5fc8c030b31166e249826d0b2116661b7838f0161165e105917118b618ac1e2899e8b23082c62d83c5040d0fee2c483fb26d1081e02e89b3017622d41034589a75e0b8c65d859506e1))))) (q (q (q (ReplayFast.packedGroup 6 0x49f4409808b161e3d22131c3d11e7d07062008b3682cb4514900411982ca00340e081191a1d07060b2800d1a5904660b280170382003400880151a9e11fc67f8281154e142c20e8d510916098c43f8d1d06220462140cd4f09420f746aa8d4f1aa22df409d880f18862f3a0e0c01508fe060e2fa81c082cb05946f28165002e068c6fa8d0f003a1cf40018feb11221fc40198dfb030637dc1408aa71be10a0621b90d704f637e20c1cdf516fe4c7c2b6850f0a2a377c6fe831120221a746ff870d18f1059600b81a300d60a040b280230e8a1fec4098183161e0c0c0458d59086e435c13d8f7a8607008c3a28b0f256e1f3c3fd8d4f1eda01fc5f584f305664dbc130418380461d144098b0f0306022c5538f5682cb0a0400b81a3004601ac39e878f256e1f3c3a28813105a0c7419583031eca3db408a81651c7d0cae035831d0cae008c3a287fb06560f446a8843700fe435c06ec4f301b90cae0358f650ba604547b58e3f0e320c449bb431da56e1f3c011874510260c74195830381160c0a195cf651eda0d5c5f582b306f50c76011874510260c74250813b16fa3d3a18ec13b1e990a0600b81a300d60a040118745063a0a0c7b48d55094202da18ec0230e8a204c1418f691ea6022c09d8f7c8167008c7b48f7101663552140c01703460a04035430387a23dd2140d2b70f9e1ec45cf8f6907a23dc2088c4f500fd03ee7a98f77266236da074c5f5063900ce01993028167128416f408b8942311200bc0171d85018e875877b1119005e00b8f3c808f17d41954017802e37ca017c52d0d35005e0d180fb002e3d640178da107ae36846d7804705762e8c18188130ff611b48b491c51931011e20180e91ebe33742828ce5016607e447490d10a6100be07d8403002e011c0d18f5907023c845cb806b00c60eb42b88aad1c7a022c09e802f1ec206640af911f21a23d7c15984f31746130c44a84bc81d33d7c5538f4a802f03ec20180e9002e06b4088401781f6068c7ac8d4d002e000c3ad80e9050209ec7ae4281880621b40d68dae81d3011c0d180fb1ec63d645cb806b081203a45538280881315c45568d4d226a1f3c44982a70d961a247b0851d1c790fb65df876110d90b0e16183b78afa2fe2161cc0306de0e441f5841681f73d6c161838101f60eb600a830381063d2a07dc1a31eb2020c7a583031b5e03ec1db8e3c860715ac8b484b7102613cc3a28ba3003e0c0a161cf5b0702068c7ac82c3001a3532161cd4d002e1d1441690b10ad6204c22a858f217214dc7ed84a3093a44d4449804119721fac44c882f075a163c89a87cf0f620b0c5c68a9b09f207bc37d43ad8ad61b1436483ad0d0e2c1a1ebc08304e50ede00f934d26f61d143d887cf00d620b45c68193259a42c21bdc73b0f1a15bc58e837b217102c61db841704a6429405843b787e23e8481742819a9a0a047af43a58bea10aa1c0c0471ec505961ab856f25260594153430b8a1e2a7a166c017059905962748164800b018400242658c8a40d42f7916b22ca0dc43de899c80e3099403842f981c60a245f842b78bde0ada162c36305890b5e44685591a810b360638a3e84e700540088dc284db083428d420788da11ac6ca41e183320dc2023c0471e7906ce2328cee81d300540068d66808f3b0c09d8b0f008e3d2c6f98f5b1b5e03a46a681e11c7a04547458015226a1ec43e793370365078600b801500963d6489a82c30e761d143d887cf101a20b41368e8b171a0acc6a081e1027e0d2c10383fc84db20a47ea83d681d32c3c7ad80151be603ec71e8115003e4d340748e8b0e8a1ec43e78f61105a2e3415981e106960dfc103c2a705ba18a207dc04b1eb204f407d8f5f005e057e16b911e81f704f432b84f501f6439c90384e50a1e3a2c2b187bf1a822fe417c8cf281f70aec00a9316805f04f49ae802e808f2c3c7a58df31eb6011c6a680fb0bb23d6207dc011002e1cec3ae846d10da1022023cb0f1eb63d2c0af840103c63a2c08a8e3d040e3d7c09e801100ca4d7418580471eba322423a82c507d60b5c98380fb041a061498992c0840f04f400880650cae0aec1f69307041a302c5db87b105ba3fb48f787be82bf37cc0088f5908da057c71e801f03ce10220afcf5908da0044032813d1dca4d7416283eb260e08341c08f5f05ae03ec080819509e6296403540b388da2dcc0ba801f1c7901de03b8019080602cc0ec8daa8167006409a83fb00ee38e401393d31e7e057c00880b30022440c1068147076e3d0a0afcebf00ef00640af807683cf00441d2415f8806057a03bc26d247a09cc00c813503ce100c166846103b200641fd93d324960b74881820d0806148403b802704da11f4103819d0032009c221842926f111f68c5806a88c3006420182cd0a4204d40f39103041a492c16e93d3176e0aec7b485050b1101de5db82b3057601dc722427384da48f400c813503ce0fec2a193d308063db413981d908c109ce9e9827287f714f41fd446188c23d5c0ba8dba88c300540088dca888714ec9bc43fb8392022a0f3c26d247a04d400c8403059a148476081e7072b073c76441e7a5ba13840f38a4300310b369e9801904e701f413941e7a7a63b1209ac019161e04d479e93c9026b00641fd8f6322060834925826d152e0b342268403026a48f47ae8d4d001a07646448daf072a) (ReplayFast.packedGroup 6 0x89462b923d272a1b6c093833b078610cc3de84c11b6503567de80d50ab5034606880fb894203ea068c11301aa008c3a287fb256e1ec43e78b9f02261cf42f6822518ae19148b2925b19764e5409382dd061a0bec733839f0f7a145c068811c82274adc5c982b30f621f3c5cf80230e8a1fec2f68269044a315c91e864522ca4e5409383c304460dc41cf87bd01a219e2083d2b70f621f3c5cf85d31eaa3d4c06ac22501a903ee011874515064a42075c0fb01d6005c011807f022604ac7c784a122623f6c58485631b7e368403584f10a1e174c0838f950a3a3942095c0230e8a204c79d81251e7d044e7a18f3b0096008c0f38daa81f703ac00b807f022603ec01192b70f621f3c5cf8f6709423f6c2b18cdd1eed03ee0958023256e1d143d887cf10262e7c0928f690a0a03ea095c023256e1ec43e78b9f1e9a12847ed856319ba3d4a08cc4a1177d044e1d280eb81d601fc00b8f4102323cec0118745102604ac0898f8e82571d141918f3e82333cec0258f430046000c6d5823d258611d4159837881d7005c03f81a301d63d940118745102602647a7846b1edd03ae01192b70e8a204c0758b8509e603ec089c4a11506026207dc7b10f9e2e341598b9f0ba63da49b78f6a81d7008c95b87cf0f622e7c7a684a11fb615ac7a980eb1ead02c620080611e41022e200818c80ff020c019c08b006601fc23c81b108f501fe04580b10066072c03f40b18066003400a808b002e02c40b580fb1ad2044c09584a10ba604646b6412b8586102a08cc40b0e320994205819300b2121428b92390ac62fe40be8c5319221b32089c017016200cc00a800d011605ac07d8d690942102c2e98d6d0586102c0c985f30e32044c77281ad0622484c3148699082e2ba485281a71705044e205819300b2121428b92390217158c7d340fb8706102a058c03300fe0ffc0d6808a80ff00340088cfe806700cc6f780b1023600cc7a08017006601fc07d8d49094210dc170407f802e03ec25080b100fe008c019808b1f06042c1928f888217005c22685d31f0e1c6415b8645039e314c366903519d2001c0c840fb80663cfc0588401039d02c603f8017004600cc045810b0942044c08c80b10a463e12058c017011600cc03f810b0226046414080b1025603ec1ad412b88061aec0e040b1811601fc01980170216044c08c828109420fb46de835b04b2064c05841199ab6357c235809910121fc442b8b5f09e647446b285d31ac625746b0844f047a368468041138942008c08981191f0a0b7c7c8411985023cea089cd5b1abe357423585d30132358c40487f110ae2d7c4ae84f51ac1042e01981a31e7d02a6250832680ff005c03f80330116051c2508d4903623d0c1f68daa80ff00cc1368f3e806702a403f80330116005c08581131dba174c13d80fb1bf9044e6878df1022237da07ac64501e9044600e8437127a465c2148b70821700cc55380a900fe00cc00b813b1a1e00742e9810b0456383a085c5d3013a08ac70940fb8a0a0372054c07f034637d203fc033002e01fc05484a10046254c7ed40dd8d4e19c42ca870880ff005c01180330152000c3f880dd01f635442e98f7325d20acc9b784f3045601fc7a740fb80461cec40687450942174c7ed84530ad62a0c7bf822b1ead037601180030fe2195c0758d5102763d3c14080dd00fd03ae011873b101a1d043e787450942174c7ed84530ac62a0c09d8f550e321bac35380b7a6b61a62059d0d91c7502a600b80230066068c6a780030fe2098497482b326de13cc285807f1e9900d62f986a70e32069c2cf8698806702a401980350116005c6fa80b31bea2c3c2e982bb0806343c00e8dff1bfa09640e78df9258635e405b84fb1be102de0ab84f30326259a059c4031a2a00740e78e1114862b1c70240a9802e0a0c00b80a90066128401187451aaa02dc7a984a100463f6c2b190008153005c14180351ed1027639e8feb0ad647a42148fda8067005c04e8dfb0066343a04ec09d002e00d4011828701663d4a04ec09d0506005a04ec017006a04ec0118f6909423dc41928f7c806b022c01d80348083018429c403b80c217d429c403584da005c01a81f71bee343c6fd809d1be100d600b808b00c209b401a803b0706010405481f7013a0aec0118db3266204ac7b7409d886e0aec08884f5035602745b187fb0fee14443e8884d1fbe2a748a340a9989a3542020c0a9008217c408940418046352c15d8f57008236b40f58113018e2d1424d849f1f9e2b3c11b82390476117c10883530c8a03ac8029227157502a615d8023258636b201dc017011609b41c180611aaa054c07d8f531eee17c46db84370046031c16680030e8a465c10887531002119401d845f0936242c0548431076a042a07dc5f901f6008c08c403584da022c00b83030af600d418e83851ede3d446a98b3d013a3de218ecd7308ca35c424d85f700c20aec011831d232e07ae01181eb1b590c766a58b011aa1044e15d89731aa500d62bd85f7006a2cf485d80610226060201ac5f90af601842fb80348607022c13680171ae611946aa91971ea509b6002808a83d702a4899826d1f9d046600187a91aaa0aec0f5823d19fd022e08c808b001a3522140c4a1086e10f2131c43702c9022e08c8e870232022c6f741c195463e22045c1190382005c1318f411e7e)) (q (ReplayFast.packedGroup 6 0x31e1c383ff025605d42eb8df303b235347ac8daf00360602023c1f70baa011c77040398e9a026c03f85f9026a05d40c681910cf6026c0b580210bf207dc2eb8f591ebe353402185f50dd2069c6d7885b10ea002c06387390eaa00e411b8aa121fa18142328639083218cc318844114f100e60fa81f1056608349a98663108600e20d3cd4d157236ba0c8c179050906360ba809b0042175c7ad85d702f215ac226816b0bf204d47af8d4d0dd206046d7818d04921c140d88585172e0dd45f4418d83ea04cc16a8585172e0dd43828be88303002c10141758bae3d8a0b5c723034a275461041358a1620fc8cd824105b217845578674826707c41148416825708bc10e412780160b3208ec5bf09ed046602b9340822712fc243410781d2243a076c0191d7101de03b801681d704d400b40e9845a1172002c1df0009006600c801681c316040f1857c81ab01fc7b180d51eb602cc6a640d59de200ac1a8825f047a0acc83982ad0b6e40bc1dd839306e6064c6d740d186d60ec2059c56b04a102a65478cd906ed01fe7618017277d011e2eb8b26802f005c1838047000a3b32023c0050ba63b0a002c017060e2f5400b83070009010600a847e800b0104002803b008e008c20185d304c2073c7bc8ac714aa3d52020c041008e00140d1806b00462b1c13084a10ba63dfc7aa801502e5010600b8005008e008c20180410ba604ec0e78f5514aa3de2020c04104c1011e03f8047002d01fe002807f0152007c058c40314aa073c7ae40a987de001203fc1a31eb101064118575128d001600b8307000a01047b9407181c62fc2020c5d31eb60016054801700fe00142e98070800b0104054807f000a005400b80270a2e174c0588745105a47a41838e12816302a42e9807f002e4a6c6fe40a980fe37ca020c07f008237d203fc005002a01fc07d80a880ff01fc00b83071ec102a603f8041002e0c1c7b5407f8ba6005c002804100fe011c00a801f1eb22c0c7b1407f802e208c71e8017000a010428c801f002a05bc16e938100d60dac84c82b30be600549ba8fcf0ac6083488a843880e3377c0708dfc808f208c71e404188b6005a002c017060e01040c08004808300140208083002e0c1c006854a8083005c18380052176005c1838005178e0014020813b0ba63dac0548f7e8083005c01ac5f505d500160028f4b001a07fa002cdf31eb600141838016800b00d47a58017000a0c140b78016800b00140418f631ec23d6471e82bf1a9900167b18e3d0082001474540418ade007c9ba8f60806b005c019d04d02de0bcc56c401780663afc0198de700fe005c0198047006a01c40208ec108ce100c7678ec5057212840d680eb00d501fe019804100e2011c00b8ec100463b143a28403102604941ca40418bea01c40208047095e005c0198071006a01fc28e8e71256e1f3c9b08023054e0a9470e82dd056632ec0cf8c5714ee33c203fc033008e3b047388033006a005c95b93610f9e0a9c16e820b0412315c106807f01da04cc2978d3080ff4d8403f8e2927163bd203fcecd271a3872038c0331d8e00cc01a80b100fe01c42338017276e496c7628ecf260a2a42058c071008e12ba038c07f0066005c0d18ec701f63b1201acb0f00663b1c01980470bb217cc03f80b108ce004c62b923d22ca09ac05980d10e3201c401a925b05f60dfc37286df0ac60e840e2817b00b212646cb820703ad034600b8033276d02ce00b803300d604549db925b1c3902c603f8017006617642f980b300d6034462b923d22ca09ac058871924b60bec1bf86df074207140bd80070319034601180fb1a7216f421b8745006a1fec9008ee8816701fc00b80330bb2008c08a8745105a02c438c80d10166496c07d8e2281a31a9c9b486990a1e0c4444d8e228167008c07d8d3904c63ba2058c0fb0b7901fe01980471d8101c638c86450d9a0adc81a8070808f020c56380331d8e04ec03f806507fe005c0198047035a01ac7399361016212845be880f0f1e1f347f58163054e0a94272859306423b3c63e87d48163011c0198ec4808f011c03fc03306fa00cc03f813b0162364c00b802300661cec4068119028e3bba058c0170942008c01981470e76203422683250a4d01fe01980e91d8900ce01980b100fe00546f84033806602cc06a80d081d7470c13b40d5844a31fc566837681a302c403f82b88167034405880150066005c059807f1e9e00542548f571522145c0c0925b1c7502ce00b80330162034403f84a9057200540758f4f002a02cc06a806a81671284883887f0a1e02ca075c0150301035662b8cbb24b60474889899e81a302c4019804b01060ae2058c0d50162034403f8033002e068c6f880eb1b4237d40838d79004e05d2075c06b0806073c6fa8dff020e37e49d5846b1026499206acb0f0163044c0688033002e03546fb80b1178e19ec6fa8dff04ea03aa06ac1130066035406880171bee17cc62b9165178e1c6492d837f05f61b940d38563189a4a9c6f1411d86d20b12089c0d11bde03540688033002e37dc0d1806b022a041e2e980eb9bbe496c6fe40d581a201fc6f840d1806603440758017004601fc79d87450ff617b41128c57247a19149ca86db024e0f0c219833b22da1ef40d940d181d6046c0d180eb00fe00cc00b810700464adc3a287b10f9e1fec5cf80d101aa) (q (ReplayFast.packedGroup 6 0x435426387bd09210296047800701ae02ec0dc80a520e64b1c1b88197072e080a052c08f000e035c05d81b9225a172c201836b06be05a41b881190406094c24686110c62053c3cd85c505ee1abc4d7869a811f172c2018269000e10040b5826b07e20fa4963827106d615f4136825301be04640be848d0c2206d4052814f0c5e151404783370559037e0b5840304d20fc413892c7000e037a136c16b080609a41f8827101ae4b1c003907101bf05a406f814f0a8a0f6c752426b82d6100c13482f904e20dc41af81971d52080a0b5c3c302d509a63ca801883670b9415182a705660d2c0d9426597aa0c1c59d425984b21472131c073009201fa12fd3d3002d095e1ab8f6c84a338fc79f8f4d022a3d92127c15b1df50916411824484970a4c8964245802e4b7407542439e5a174c78d41958e02092c16a81950745090619f834303e508f619a90188477211400b41c387c20bd40a181c302510686353936f03421a6c2238a8481eb11945d940bf8e3203d202bc0d700ae06d41ac405d80ba02fa11cc0191d5d08b62eb86bb02b508a6880918503e9075e00a822882b701cc76180491ec5037673c8e2b022a3be2058c13d039614a461540a18a0a056c06e401f8046007c71840858966109c18d40298052175c22d8f58805308ac02480350052175c7a58f63002a15ac0428daf01423d7432280b1059e0abc1a58888816319142f68f630ad63d7c0eb925d049e11943838614814315ac5a38c5d09e602847af40858ad60c6c17780251ebe405c71e4029806a113411580290bae3d2c0588f5a805300a40128f5b010a38f2115c07303a508a603f801309bd08961068224844f0abc167850519ba42340814167859e11640b3421f843e0b040a48d40844b00548a08af51fb1088e6178fd1029612b4248421f9566064c45283710f7a01c210ec07300d5084e5ac900902622fbc0dd83728423034c53740d18be61c6406840df86ee037c1ac420b86d207e2104c3c318d1081e37490f310e1080e02b928c83f700a400d8d4c83af15ac13f81d683f30dc4122822683d70ef40ba41918c963a120bac3710de2089a0b5c365201104be117913b0349019e033822f034a111492490c300a103a613781fa80e700d42eb8f4b032205d4074812f02d6100c03981d9113e07ac11781a52352105411b82b30bae3d647b18f5f1c7a3d74172912f089d07ae0ba812f08060206004822f010101ce0ba822f034a492403982950c8a095a039c5e7088e01ca0c6c5f5031906ce4cf8d41033a4b9a0cdcb7504f905d601a85d71e9604bc201819b036607642eb8d4d003605d20d9c19b0a7a04ba0cdc03503d61d8a0b5c16b069e33740d9839d0336227c2c141eb8bae04bc19884031a9a06340e7800f0bea3d745218f58831b100c7f2417587ea175c25c8dae82d7100c66e81f9036504be0d1838702ea04bc2ea85d701d20d3c12682d9006a46a43708f631aae3dac7aa8f790ad6006c007846b245a2d74279888d1d2904be1c383f502ea03a42eb8f631b5e15ac16c91a9006a06340b59169102604bc96f8d4c831b0b648d480351b5a352c097818d105a455c9b741db8e0e185a0bac38702ea076c0f583f50406093494b82b30bae3d7c2b584f503ae20ac23286e72735080e2b585d71ebe31747ae417581d205d2100c19300b23c945fc41ff85aa09240fa405f849a017c94b41f78ad612da0f5c1db0bae3d7c7ad8f591b5e03a4177856b1ec5017e2f6805e83b7175c0e0c0351e9503a658780e88367141461f40e981d206420d5c37107fa069e0dc899e831b00d4199418b8de207c2097c01b0ecd041e097850c819709bc06540e9820e1d348cd822905b203a49b786a70a124874575871906e21a64187852c823f047c25841078be6022c01a85d7031a06043a680e90316041c6c2864d07fa42ba0c6c1db0bae3d6c2eb80e9006a07dc0d3818d04ba041c0d587d90e3a0f241e19069036641a42f9829f0d7600d433d8aa30dd6404434c86df0ac6420c2878bd30a5a219c4d284e7272a02b4412820d20820cc43da894304020a845008a0713fa101c7a541a7834e1d320d9c6b90db61cb411784c9089506ae12290cd04e1069e2f987190316041c08f84b10c6d060607481810e3a09140f881f50452438a0c6c6450be61b343f0871d0962131c29f418183021b320c5c7190be631d410f81f4820f03a41de810707b62b440f8418181d209bc1338245087d05b615991a882d7003c2394035827600d20a8c05709163cd20a3c2430de20ff40db899e826b142c41f919b05b246fa06ac48f1801031e8758151111900d656380348153140c8ad405f8c8a489a01cc029004a4f1201ac147006a077c01c80ae806b02bc01a81d300be175c3a68f3d0456010c7af8daf057600440c592c2806b00d402fc1d300be02a4222915b107e13cc2eb8f5d1ec63d6c7ac8f3d1ebe0aec66d40a980be074c2eb874d1a9a3cf4115832d1ebd017e0e980b501aa031c3918465015213442eb8e851eba3d8c6d78f5f041a017a063c5d71eba3d8c6d78f5f1eb2031c6a640d587fe07642eb874d1eba03547ac40b58a1605b477580b4818f11c4107805f8dd2084a01cc03903a617e409a80c700f20ffc02f412b845e11147f740c7870e031c0bc81750bae37cc7af8f3d1eb238f4374856b05ca01f45cb8afd0d91) (ReplayFast.packedGroup 6 0x1ab45cc40579502255a01cc039003e0a1201cc22d02e2017401c801f080610042be805700d60dd40c4808f04ae2bbc506418988060e1a02bc52500ad05c602e803902c7007c0b1416b880614ac098415381ae100c13485450b8a4a0c096815301be0c520b1c40304d204f42a285c52502040202ec05d0e99054e0a18337025904063df8489156d017601c801f00ba0f7c1f0830f02020b6c05683cd26ed040601c805d061e0f7c13181010d4e4ac49b781a10d362a1432887088203017401c830f08060ffc09e810119ee143202ec03900ba054c02e816b06e20e5c0b1416b80720bf40a1833d0c3e04b20b1c3ff000e172c20081990736024404b80e5065e12420a9c13d223e0dc417e86ad069101760b1817101c60174118815300a1058e07183eb00ba098c1ff80070b9610040b182910532025438386170c3612420b1c0e3226e00e20a9c3ff000e100414e809509aa194c248405d84c60ffc00385cb080201741f580e305120a2c1478051012a133c0c481db09210176201826904e100e602e803902a60ce419b80530892054c19c8337009a03941bb41538d5a100c34d852d0aa6153439740e78806039c112869b0a5a26bc4c240e7868a0d1c2a240398baa2f042018269003e0c64299805d07fe100407385d71f1a3b847cf82e5022a27b40358039046605242a240e78806307a02ec01f080609a4073831900ba17545e08c1f003e100c20085d71f1a3eec7d782e50ad615f44f840398072100c5e08c1f07fe145c7cf8e0d002a4d3439c87cf20ba06ca02ec01f02c6098c06b800700ba06e413780ba80bb098c024816b02a6100c06b809b0d76039c299802b0f7a070c02e8ec3051206a41298b23032e0e7c0f084cf09a22e0c32b81ed071a24b4493841f1241070e13181c3098e052a0e1c26302d61ef40e181e187fe10042488b228387098c0b587bd07fe10041b88267044505ae06b8bf081cf007c2018269000e05ac0f080e700fe035c05d81b906260d7438c80070385039e0f080070092039c0e1c26b0386007c135820081cf01240f0801f080609a4003840101ce0c4c1dd83c50219039e02481e1003e100c0038b610412039c135c4030b35094620180070802065c60b420988062d8402481e1000e100408683c106b907860b5820304c60782101c403000e035c61780bb01be3a841ae41e1803e1004201858506ea30c41018a0c80e30784038420388061004577416b803e05ac0b18071880609a40c282710ad201c20c2c40307861c7c104834d0d3905ae0b5818503c3100c003840104ce09bc2be83710387065c5958202830b007c20182690e3209bc189835c82d7007c0b1c40100d6100c1ff822d04a20e1c047c3750802100c2c2856d1862283200fc01f00f300a43a6401f880201e4035840304d20ffc047816b00fe37ac00f81c304d6058c78a8f1b002a313479585d3202e3cb20b1c40100f201ac047816b00fe100c1348deb003e070c135834b07fe15b40b18f130942174c39f8f19033a0c24056416384d60d2c2018269002a0f440b1846508d63c7c003813d056207820b1c56d08aa2d0440784f30f1e058c0c290d084d7100c13483ff000e100478b8f1d002a09aa0f0c7bd012a025c07181e084d73c9c250802325a21d1473f881306c20d9c229812506e2119479890d30f7a412200fcdeb0696100c1ff800708024094715801f033e09ac78b8f1d1e4e005425093ab19e21ce440981850eca114c053846509b909ae20083ff08060d2c715826d04ba067c1358f151e360054626851720663cac9c089571e5e0b742998367077213fa136c2431dfa09ae2b6887f267a005478942439e2e3c745898f2682d7023c03c816b07c609ac154824307e20f8c00384350b8604f47ec85c50cbe0402135c08f02d601e4156823107e20f8c2a2826b15a204f4617426b81e6080a121c54504ce035c0038ae7185d05ae0b482ad02d6089619c83370a8905ae1dd85c906e20e44101416981ae001c1c7811919060efc1b84119867e0cf42a2408f811e04620aec3990405046620182691dfd023e047816881bf001c06f408f82ba100c13481191c56100403c806b011e0ffc64f8ef882bb100c1348eae8233100403c806b011e100c134815d02322c9c75a4119880609a408c8efa82d3100c1348efa82334024180815d20e60cd4201826907fe046478c9241093612846f58fd103521454993904482330574839840304d2005462685d3059e3cda047c40100f201ac8399009080609a475b808f02ba090a047c40304d20ffc2008f15002a3c6c19a82dd000e38ac28b93811bd6035c04780df87860f1405d408f8802100c1348f1b1c56009c1ff8f15002a0acc61781a9044a3f3a03cc079011e0296200840304d23bf2047c40304d201e41ff8ef9080609a403c8efb014a01fc00a840304d201e46f580fb080609a477f8079814a01fc0478263023201e41ff87630b960ab406f802120e60eec9798403002a175c7ad8f63064a126c319864d0e9a0bdc1b84119814a098c0478401023201e41fa849b08060ffc2e584a11e963d6c7b186370c6615ac3a687e10c9a1c7c7ae82c918ba3d7a08cc0a500f210041fa811900420294131807f080600542eb8f5b064a3d8a08cc3ff0ec5037e20083f4814b0294047800701ae02ec0dc8fd103260fc41ff84010232)))) (q (q (ReplayFast.packedGroup 6 0x1f4442680570cc902467808ef91dfe3c0c22d8efd2656317473c856b01a23c1a047c19921a2319c081408d8326016488b831306720cd46a040898bda19140914071801e0a0202ec1d903262e0a02bd1471fbe0e9c34187da80a707246f5405180a206740568ab705ba0c2a028d05501e24bf2027c6e917d1013600381ac808b059c113403980b2064c16581f31a8207d41a186f106ca445c155402f800e0762004c0070011007e0e2817a800f007c03685cb080200bc0278051000e1e5c1e48056800f007c039840304d201446f5802f009a2a04299804f1c560ffc0038957033e014c52280a3013e26d44688039078627b408489011a8a011451081f303e203dc044808d14a605ec51984071cf9014e00f8051080212c493f80e518e10146027826f01ae013c06f809b005e100c134801f00e60134540853300ca00ac06689b4809b013c0178007009a035c02880bb0372080a028c04d04de013a026c04f005e0614026804f80a2007a017c01f00a200bc029804f036e0f241e689510b964a1431b404f805e100c047805d009e02b41ef85cb038e18da02ec02f00a64a1455b404f805e014c2e58401009e04c41e183c700af106c2e58636809f00bc02b81450a9e013a02bc4030a55014e06b81bb01be04c40b58553025100be003802f01ae032c00f86f102ea05740fa402f803e00bc0268051845e062a026c5cb08021c7c20d8636805f007c201826920b205d41e4802e8073007c201826920b207aa017c30f0159007e20182690b96015c038809b003e18dc317828f04e24ce41e480ad00ae007c02e840304d201c404d85cb0c6e18bc14793390d3a09c41e481590a59007e038809b00ba00e420182690e3e1c6402680e3003e00bc1b88051027a007a028c79704a2014a017c4030286053c3568339005d007e02e87190e3e01c404d8039003e100c1348007080202441f4836f00a20bf43cb810d00a7100c200806b0b0a05c2028c05d01221ab40288053009a196c34d409180a2014c02680e300ba1c7c00f800706e2057c0cc911f01fa40fc32f809680a3013407180e50b96015c028863300ba1c7c1ff84010c8a08cc1b88491000e066488f83d9012d01362e5805700a218cc04a8091009902562e5805700a218cc02e871f07fe001c200932d01560dc45f2864b0c8a1242048c5cb00ae0144319855d17f9014602e871f00e2026c2018269000e09c414582890122038c02880950aba0fda038c05d00ae00e42018269080200ac6f580d71fa201c487280b90e3202942c08e7f11a902e60388057000e035c05e85cb0c5e02e4090804c8173172c02b862f01ae01748278698814b100420187190c4a160473f821080e3015c7e8826f000e035c05e805d003e100c13480e706260d7438c80711d41017602b8039003e100c13480650056017404d80d71fa202942998319150229144f688d10976033c3b49063103602e4535862501a6298a05cc5a9076640342e984a6814b058c02e408f878e023c09881450a55023e1e683c702510176047805d00ae007c2e5813d012218cc32680a5079a0f1c05640a5827a100c13480a500a61124295812d156e0c5419a8d4124c102962018269046604041b88c810a55013602785df009902462018269079609c407187fc811f017401c840304d237ac02b853315021e5c52289570146027c4da88d10796038c138405d8072100c1348deb00ae172c20086370c5e0a3c99c8271077a0f244cf80ad00d638ac2998a81033e255a02bc01f014a015c02e813d0171017602b80a5012200e400f840304d2001c2e5806500ba026c06b80bb03760414318808f145a1e9c2a285dd0d310416200806b08060ffc31187190b0a0dd473f8a0d11aa29bc5a78b81172e47ac2378f0d03de3ac2047c0d70b9618c4827869680bb015c2008bd3096213345d4405780ae1004052806b012200e400f840304d201741019069020a424c04741058b96100418983c70835023e201840120221a742c28e7f0e3e023a02ec401014a01ac0488039003e100c1348065005614cc18c8a81136a017404d80d7019901762018a810a6638ac6f5819f037e255a02bc401014a01ac0488039003e100c13483e107d20db402e8e2b185e37ac0de819f020a14cc02b410588061004082811f0b090416201840120a2023a02ec3e1003e02941f4836d012200e42018269080200ac0828143017219ec17e86ad00ba161473f8a73137228344f889050a920ea417840b982a64a1461540a5812202e41e980a4819b100c2998a8111a227b413c80cd075e1f043b440b98122001c05c80bb03722fc40a587bd029204646a0414b8172024400380bb037244b41ff8401044502e6003840103260f9c04940ab80a20d0c02740a5832610040c480a501ca2eba052c007012602ec84140918936100c13483ff080202e404884ad04ce02940c9814b133e062424880e102d2419c4918b82814b00e400f840100d6029420182691dfe0ffc20182690ada3bdc06e83f32471024620182690172126c055827101c60242055c039080609a46f5807f04ba0ffc20083c3077a02b44cf8e2b00d602ac12180151e2a21fc7894091880241a42018269000e09c42b4828b012201442238bd08173001c20083c907a602e42b48bb1096106260038a4082e339fc047cdeb1c5606f44ad405d85fa) (q (ReplayFast.packedGroup 6 0xdda018c059032605f400f8bf1006200dc64b828d053606b42e583d30c6500de5fc836906c601640c9817d003e00fc0438039006e0b6c2848376806f007c1f88417000e07f2018c03117f20da41b18059032605f400f803f0396021c00c806521aa06d40d6837706e2325c497853511d2155418f814d067a33dc5408a5f133224b44bc8901144216341c48036806301640c9817d003e00fc0e58087003200e4131804921aa06d41bb8c97011a33dc023401f8706021c00f83df07c6094c02e83690bde267c1e681b124e60f841ef8087039600e416d8096803f00e40c980590062010400f839106de0fe4020819300b200c401c81cb010e006400f834b07220dbc131804d08ca3bf4085804a809b016c018819300b20134725405b8062072c04380190072064c02c8041003e0e441b7826306963e9c2b183550daa15ec77e804b08ca024c02d84d90c2a094a025c455101a3bdc9678efe8083021c01881cb0032064c02c804d0082067403183eb07d20e44633808f046a2fe416b856306ee012c2be82631dfa37ac77d88350942115c4058765014e031404984d12112179a031c04d010e00c40e5801903260164031908500e20fc409f834105a6094c87581b10a1a16fc2aa80911c9501c60e580870032018c01885690072064c16d83711596016c14a882106ee131c04a805d839600e402e40638396021c00c80310ad2350416b813f06ee0dc40d6805b052a172c30d405d8afa0802020c1cb010e006401885690072267c1c8836f0082350416b813f06ee0dc402d8295098e0252020c1cb008204fc19a82d321d606c408340418062072c04380190072267c1c8836f04c637ac02c819302fa15ec77e86bb009a01fc16d87bd06e22b2c02d837709163c04020824f1a760a0477c403180b200c41cb805d036a08f41b881a9049501760d88059032601740e5803100c600bc2df80db19a2024c28684c705a606a4060406380b2064c02e817d005e00e44cf85990af6072c0438019006242141cb806306ed01760e580310326016402e807101120ddc0a880db0a1a024c16984c709a206a404ac5f30c6501c602e83830396021c00c8039005e00c484283970b7e018e03887bd12460d044518062806f00dc57c40918c2217aa038c087214a06c404a405d839600e40188397013d00c601780870072064c6a082d700ba02448178ca507e20fa4129803106de12ac038409185ae350401c819300b20f5409f839106de0ff402d811d06ed021e0c980590136021c0be81b901221bc416882411a8102460438bf90326026c02c817d037200bc01c81b50b320d8c0c781cb21aa0d3c1b882d1012d021e04391fd0136024406c80a30706072c2be837705ae0b441fe81a70de1021e04d809101b20e0c01781cb010e15f40ff924f035502460518383013600bc0c9805920e2024c12680910921028e04d802f0396064c02c85bf02a2036c049811d098e3344051850d1a8240c48cd40a3832641c404d805905a21bc40dc84110181026e0e580390326016404d80a320e2024c1248201014a12042be40a580b2064c051809320e209340d8804b0921028e1c180a309a606c42488415009a4e5a051c09b039600e48fe8249013f0804025857c813701340d8819300b2026c2df8e4b013e3e9c2bd8491049a105424b8bf08137026c04fc09f028e04ca04fc13f05a2350204dc1b10396064c668850d05b2466c6a08343205d024602c819301222a3c1bb90eb0282031a048c48b0126135c20c407183960eda02bcef91e0234ec0388efa807f2fc426991fc8073072c048803f0072064c02c809b013e015c15982c1058e0b3c1c18efd114a087c7628f4d1eca3da41b88d4f09ea016c10782ec80af012c02b409f806a2c8477e409b8362024401f8039032601641c18efd156622947628f671e9a3d940248057002a3db415982c1059e0dc47b4805b24f613d407a4097911a4b846a040918396113402b819300b20b0416388a506e2016c1f181cb012211340c98059012e16fc0a0809b038a435412381b10921026e85b8c16812f024407b844d00b2064c0269029199a172c24683e306ee055426384d120e2272431940918396013487582c7058211340c98059012206c40b082cf058e0b040c980590a1a22942df8371012b124402d4091a1d60b3c04881b10a19024622690eb058e0b040c980590b7e141c2ab85551c96124445287bd06e22fc414b829b0bd502260e2802f19a1016e0c9805901260a4c8fe405780b2064c02b817d213215f202bc2ad1a820ce44468559024240ac01787b8807f00e41028016807b3bfc78184f5080a00fc3cc8413007a174c3fd87f704721d1c3e88feb109a015c78090e71e0a38ac78184f50a1e144402d8ef70b6e0c24808808880b70aec04a40579dfe3c0c01f85d31e0a101401e82390bf2024402b8ef6807f005400780131d5e34ec6ce91a9034a001c9cf82b3046e3c04265820724f500f677c8eff00b600f40bc8ef6807b3c0c27a84130fee21347f587fb0fa21fcc3aa85d31e0a10343cc8c9509c6139428984250a22025415982b5235234ec0f981f5041a08dc01f8843026e025c01e86610f023c0408b858b1082017c0648d9c812f104c3fa884b0652181c30484c5250e1bbc4454095854a2a74151405789ea00543a182bb19321e642888b850fee) (ReplayFast.packedGroup 6 0x2acc1b8402790460c1c037825f006601a2001c11b1e023be40018d9c801b0c1c00680051e79000e01380370ac6000c04283a51e7e098400680048007175c2b180031cf215dc0428efc806f009c2b180370aee175c0428261060e3bf201bc0030075009e0018027006e00ee2e98e95060e4bd201bc02700063a1c00284eb05cd009e277840308ea004c27984130fea203401b8099004e06bc1324027802611d427984130fea203401b80990ba600ec5b98027008100ee20181af1bf900de2e980370076078c7b5403b89d6001479f806103a100de2e9805300aa0c1c01d803680ab147c7b5405389d600ec7b54027804e03ba001cb0f00a6175c0018f491e0e0c1c9d240538bae000c08d800500a6015402d8f7b1e0e11d48cb87951ab1016e00285d700a61dd402a4053800a0a7c2eb80030026046c0ef80771e0e3c0423a8053004637ac03a808a80a7004c8bd84b909e6423c77e4003800615c40424041800a38e2001c6bb0006010402985d70ba6208c7824055848a3aba029cead061214a410940418006046c020805300ee4c82029c11b00e63c0400693c08083000c23a91970bae0104029800d0f2a152a029c18d1df9010603b801183463bf2001c01300ca046c002800300223d0c71c8475004e45b48cb84331a92175c77b804104bd00460028f3e8007000c00980650236004423a805300e638ac013919722da34ec219812f045e14040d24053800600442eb8e2b1d5e009c0f3401182364c82001c30700a60154009802700061fc42e9801104bd0156183826080a70c1c0d18546807f063c00b400d87f60962002c29f001a0014422807680231e545498d57205a3de2002c00d007e003400280551b5e00440298f4b154e3d7c15d805b041a4bec5db405b80b60032029c00d00a60154044829f03be36bc7ac846d000a100c0d7806b00b60834031856300be2e5c087406399ba13bc7af84f323e1017e0089169096e202427987a903d24b0415d80fe80b7440c0024055801a0f940024053801a077c12f400d874a0032012c0730806075c01a8273010d00360068efb049e3d6402980250381014e0398ec31eb2100c02d81cf1ebe3d744c9800900d5003600685d71dfa34ec03181d500a600bc6f5805f1e0e01540d2939f00b63be411b8f011e06113c906812480bf018c3ba81d480a700342eb8d3b00c6075477e8089004e36740368f0700be1d1440980551df211b421d809900a639e202fc5d70026017a036c4030be616e2031c0890bae018c6ce80270806016c0e78f0326022a1a031c5d7001a34ec044802f161e3c1c031801501523be2031cefd1bd612840138173001239e2015c063002a01fa006c05b011200dc00680730056003c02f402b811200dc00680730056017e5638ef88057022401b800d00e6009c25c8d9d0eea017c036400d8bae00ac013800d011a2b1c231408d8806073c75d874514762b1c759400d8bae3c0c013800d05761d147e7820d0806073c7808a3b1df2064412d408b9dfa08647834089811201cc23b4089853e38f403b9322810f3ad401a8ed280f706bc03f407596e62ca2012cefb1c7a36bc01284b880b7100c0e78ce50a0a100c05085310aa2016c0e6867080e3175479e80291ec101b677e8efb1c563c040138a4280d3160c4a3406388c600bc089405d8ada0174883842d2171017621781e480b713f433b855109d90166009807b1fad013658a8dea809711b400987f910221d0421184c08037006c068400180020f3a023c00f0221010611793950bce1934097403f908a3b0a01bc5d71df900c618b86e90e6d006e0188845003617bc01b4031803617bc0188037811600da00dc0730092006c587838a8037006c0248073188e098c0248073008e191438c8d85165a0adc074401b803604e43b1401b801e006c131804900e6175c02380bf0c8a1c6476f8d85056e05941378074806f0024020803f1dfa00dc09c804d1bd6008c2508059033a012c2b1857902ee115c0ca880b0eca029c7ed831b08d201a478b806d03f245bc0db85171c5d012e01b80230272016c09c846900da012c0ca81f9079a4b5a02ccefd009a37ac020803f0272016402e846900da012c0ca817f03f20f8c11791a901e64c1a02ec037004604e402dc745102602642368ef880b33bf401b804d1bd6128401180410272158c2bc8457101a1cec23480131e2e48e42878517156e38aa026c181007d012e1b1820a808300fc020876f1b49010601f80370272367c77e804108d2174c0368da90272367c2f78719056e07e41b486df0dd61b9c37e85631e0613d40b6882a808303ec0c08dea807f00dc09c85ef022600fc6cf842b1b4a313478185d3017e36a201fcefd027200dc01f8f031df23bf40898c4d0ba602145528f330ac61c6422886450d9a314c96c84da807f00fc05f8139047e00da01fccbd09e61bf401b84b70ac6174c2288f048073211400c40379df62114018c0190806085200fd2651fe6203a004c009003e00fc1bb40098396002416b80e1001200e45fc838f0401002604381cb0032007c01f91fd06ee0b5c004802f0326435465480310cbe155c2f440318396021c00c801f007e0ddc0c9800921aa00bc875855d0abe349c2f440098362007c8fe8087006215ec01f837705ae00e402c849112463e840048416806300c400f803f05ae))) (q (ReplayFast.packedGroup 5 0x3be400981df189a3c0c16c919b041a00342e993a9086e465c023812708ca013477e4007800a001c77c400d989a3c0c16c936f09e6312a003c00300223bec00580051dfe3bdc6ce800901ba00340078d3b000e00bc040400d8006003477f401180063bec0028eff1df23674015800d801239e402e80108017001422d807900423bf2002c0350016020c77d800b000a019c0058035001a01fc0ee801a801b00d4002800b010600349808445107e09541ff8f0115463c0c78387030dd22ee4210842517862aac5e2400d801a00640058083006a1c8c2228483107e3bf4781801b0576005a00dc00301063bf41ff80ed00f60eac035400d8032002c04180350e4611148ad8465090620fc2798efd1e06006c0358ce10019006e041872309063bf48ad84f308ca111403e8deb0942114c404884901f2199200cc12b0017000c01c81830015005e01a8405002e3bda005c00d006a006c09d8f071a763bec005801d0031006e00280351b39006604e8efc800b00140c7807f007e00d400483ff1546010c7838efd00d6000c0118efe800b211401a901d1e0e04d406a82291e060024021800500060dd42c28e7f1dee39e47808357009d005e001844d000a009400c8017001900660bc8003006a02d400c8f030012367411c83ff1df6174c782801b039e3c1c780930108e200c2012c44d0ec600860018021002e3be2010c021000a000c00480270032367423680251df6443c1678f0703ee174c279936f1e09009e00482cb005a238c6ce846d004b000c01e8efa8043000c00a80171dfd00560018386800b000c00b800507ea3bf2002c003000a0e1c77f40058042001403c80031df23bec0bc8239002a0172010c021001a04ec0bc8003006a08e40028efd1e0e008e0598d3b04423bea010c003002f01bc00c400d800600d477f4005843a39e2001c0030bae00946f980030e9a001479e80290005001600181c1000a008c8fa84f30006008400b936b1b5e001401191f509e614a4006824f002e009c6728f5f0576055c0cd8f5880471d34001401782363d742eb8003802e008c563819b0005008e0138ac7001a3be400a80251bd63bec011811b1e020af477e4027804a01fc006802500e637ac08d8ac70006005c0cd8efd00ae02c40028ee31ded0096013807303a6009c2eb802703820f946d7802702b600cc0128f5f094a01c2012c0251e7a0e94022402587ca36bc0198475001a009c0128005074a3d645b9874c8067009c08d80ae804f2b1c1f28003801a000c77d40178f5e003600b823b2206003410d8076801b003400b884501d5005e183882302de009c10b801705c605bc179802705fe) (q (ReplayFast.packedGroup 3 0x3c003800d0baa175c0058f3d1ec200140618763046e01242eb80731ec61a9c0d18f590ad600447ae8c89168e11ac00484f3003e3a2a008c1a31eb215ac00289a50e5a11942678433245a0ba420784f300121fdc7f98e8a801f001c2eb80051e96001c2eb800b1e7a0034003800b0092175c7b181a31eb2003c2b580091b5e11b48b484b30636202421981fb0eb61ea402c400f8bae01247b18f590ad601cc0358b97022a38f41a880511a99003600a800780063bfc0028ef9001e00140038065001a044c77d87af189a3c0c35381a31dfa012c04287cf0ac615ac7838719016e1baa007c00b1ded003600380051df6) (ReplayFast.packedGroup 1 0xc01c80070456001c2eb80051e96001c2eb80091ebe002c00385d71e7a000415d81868013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38587 : (runProg 6 (evenMask 217) (s38587,get4 s38587 0) p38587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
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
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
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
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h99 h110 h111 h114 h116 h119 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s38587 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u17 17),Z4520,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5934,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2754,(R Z7119 u99 99),Z2754,Z2754⟩⟩,⟨⟨Z276,Z3861,Z276,Z276⟩,⟨(R u32 Z1216 32),Z4730,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1954,(R (R Z6353 u21 21) u85 85),Z1954,Z1954⟩,⟨Z3006,Z7416,Z3006,Z3006⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4100,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1398,Z5057,Z1398,Z1398⟩,⟨Z2170,Z6720,Z2170,Z2170⟩,⟨Z3193,(R (R Z7573 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R Z669 u73 73),Z4306,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1523 32),Z5260,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6899,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3434,(R Z7688 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,Z4568,Z1023,Z1023⟩,⟨(R u51 Z1771 51),Z6026,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u119 Z2817 119),(R Z7311 u99 99),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z310,Z3878,Z310,Z310⟩,⟨Z1255,Z4769,Z1255,Z1255⟩,⟨Z1990,Z6418,Z1990,Z1990⟩,⟨Z3075,Z7446,Z3075,Z3075⟩⟩,⟨⟨Z544,Z4152,Z544,Z544⟩,⟨(R u32 Z1414 32),Z5092,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2214,Z6769,Z2214,Z2214⟩,⟨(R Z3260 u111 111),(R Z7602 u99 99),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z736,Z4362,Z736,Z736⟩,⟨(R u96 Z1561 96),Z5293,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),(R Z6962 u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3463,Z7741,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z166,Z3725,Z166,Z166⟩,⟨Z1121,Z4622,Z1121,Z1121⟩,⟨(R u116 Z1858 116),Z6084,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z7336 u21 21) u85 85),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z351 u67 67),Z3998,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u74 Z1336 74),Z4860,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2047 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3115,(R (R Z7502 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z595 74),Z4202,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1452 96),Z5145,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z6809 u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3325,(R (R Z7636 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R Z773 u111 111),Z4426,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u96 Z1602 96),Z5482,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2482 112),Z6990,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3536,Z7815,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3826,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1174 u21 21) u55 55),Z4678,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1922,(R (R Z6247 u21 21) u85 85),Z1922,Z1922⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7365 u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z389,Z4050,Z389,Z389⟩,⟨Z1369,Z4926,Z1369,Z1369⟩,⟨(R (R Z2105 u9 9) u33 33),Z6566,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3155,(R Z7537 u99 99),Z3155,Z3155⟩⟩,⟨⟨(R Z642 u5 5),Z4246,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨Z2292,Z6836,Z2292,Z2292⟩,⟨Z3380,(R (R (R Z7658 u21 21) u85 85) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z894,Z4474,Z894,Z894⟩,⟨(R u96 Z1644 96),Z5733,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2674 116),(R Z7059 u99 99),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3661,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R (R Z986 u67 67) u115 115),Z4530,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1725,Z5974,Z1725,Z1725⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7140 u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z287,Z3865,Z287,Z287⟩,⟨(R u96 Z1229 96),Z4738,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1962,(R Z6368 u99 99),Z1962,Z1962⟩,⟨(R u51 Z3017 51),(R (R Z7424 u21 21) u85 85),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z518,Z4110,Z518,Z518⟩,⟨Z1402,Z5062,Z1402,Z1402⟩,⟨(R u74 Z2178 74),Z6733,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3208 u110 110),Z7578,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z680,Z4322,Z680,Z680⟩,⟨(R u32 Z1533 32),Z5264,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z6946,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3441,Z7696,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1028 116),Z4582,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u51 Z1782 51),Z6044,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u119 Z2828 119),Z7319,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R Z323 u5 5),Z3882,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1281,Z4778,Z1281,Z1281⟩,⟨(R u119 Z2006 119),Z6446,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3081,(R Z7454 u99 99),Z3081,Z3081⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4162,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1424 32),Z5104,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,Z6777,Z2231,Z2231⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7607,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z741,Z4378,Z741,Z741⟩,⟨(R u32 Z1574 32),Z5305,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),Z6969,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3488,Z7768,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z186,Z3759,Z186,Z186⟩,⟨Z1138,Z4634,Z1138,Z1138⟩,⟨(R u116 Z1864 116),Z6118,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u119 Z2870 119),(R (R Z7342 u21 21) u85 85),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z366,Z4014,Z366,Z366⟩,⟨Z1340,Z4877,Z1340,Z1340⟩,⟨(R u112 Z2061 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7507 u21 21) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4212,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1463,Z5157,Z1463,Z1463⟩,⟨(R u48 Z2261 48),(R (R Z6818 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3331,(R (R Z7642 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4436,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z5505,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6999,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3555⟩⟩,⟨⟨⟨Z260,Z3830,Z260,Z260⟩,⟨Z1191,Z4690,Z1191,Z1191⟩,⟨Z1929,Z6290,Z1929,Z1929⟩,⟨Z2984,Z7375,Z2984,Z2984⟩⟩,⟨⟨Z398,Z4058,Z398,Z398⟩,⟨Z1376,Z4932,Z1376,Z1376⟩,⟨Z2110,(R Z6598 u99 99),Z2110,Z2110⟩,⟨Z3163,Z7543,Z3163,Z3163⟩⟩,⟨⟨Z647,Z4262,Z647,Z647⟩,⟨Z1508,Z5213,Z1508,Z1508⟩,⟨Z2311,Z6840,Z2311,Z2311⟩,⟨Z3392,(R (R Z7664 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4486,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5745,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7085,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,Z4542,Z1003,Z1003⟩,⟨(R (R Z1736 u33 33) u50 50),Z5986,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2776,Z7164,Z2776,Z2776⟩⟩,⟨⟨(R Z294 u66 66),Z3870,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1238 96),Z4751,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1971 u110 110),(R (R Z6401 u21 21) u85 85),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3032,(R (R Z7429 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z530,Z4126,Z530,Z530⟩,⟨Z1406,Z5067,Z1406,Z1406⟩,⟨Z2191,Z6738,Z2191,Z2191⟩,⟨(R Z3233 u55 55),Z7586,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z697 u10 10),Z4336,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1547 96),Z5269,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),Z6951,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3447,Z7713,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z158,Z3710,Z158,Z158⟩,⟨(R u116 Z1034 116),Z4598,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1787 u33 33),(R (R Z6054 u21 21) u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7323 u99 99),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨(R (R Z1306 u73 73) u121 121),Z4805,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨(R (R Z2025 u99 99) u111 111),(R (R Z6453 u21 21) u85 85),(R (R Z2025 u99 99) u111 111),(R (R Z2025 u99 99) u111 111)⟩,⟨(R u116 Z3092 116),Z7490,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4172,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5121,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2240 u99 99) u111 111),(R (R Z6794 u21 21) u85 85),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7613,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z748,Z4394,Z748,Z748⟩,⟨(R u32 Z1578 32),Z5422,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,(R Z7775 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3763,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1142 u85 85),Z4650,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6134 u99 99),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2878 116),Z7348,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z377,Z4028,Z377,Z377⟩,⟨(R u74 Z1347 74),Z4911,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2070 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3135,Z7512,Z3135,Z3135⟩⟩,⟨⟨Z616,Z4226,Z616,Z616⟩,⟨Z1478,Z5164,Z1478,Z1478⟩,⟨(R u112 Z2274 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3339,(R (R Z7647 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4446,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z5541,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R Z7008 u99 99),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3561⟩⟩,⟨⟨⟨Z264,Z3845,Z264,Z264⟩,⟨(R Z1195 u85 85),Z4698,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1934,Z6320,Z1934,Z1934⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7399 u21 21) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,⟨Z1385,Z4960,Z1385,Z1385⟩,⟨(R (R Z2135 u73 73) u121 121),Z6680,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3176,Z7551,Z3176,Z3176⟩⟩,⟨⟨Z654,Z4278,Z654,Z654⟩,⟨Z1515,Z5225,Z1515,Z1515⟩,⟨Z2315,(R Z6853 u99 99),Z2315,Z2315⟩,⟨Z3397,(R (R Z7670 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4496,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1652 96),Z5800,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2713 113),(R (R Z7108 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3677,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,Z4556,Z1018,Z1018⟩,⟨(R (R Z1761 u66 66) u114 114),Z6002,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R Z2783 u114 114),Z7296,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z299 u66 66),Z3874,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1245 96),Z4760,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z1976 u110 110),Z6412,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7435 u99 99),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z534 u9 9),Z4142,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1410,Z5071,Z1410,Z1410⟩,⟨Z2205,Z6765,Z2205,Z2205⟩,⟨(R u119 Z3248 119),Z7595,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u74 Z714 74),Z4348,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1557 96),Z5280,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),Z6957,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,Z7732,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z162,Z3718,Z162,Z162⟩,⟨Z1107,Z4610,Z1107,Z1107⟩,⟨(R Z1843 u52 52),Z6064,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2840,(R (R Z7332 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z346,Z3982,Z346,Z346⟩,⟨Z1314,Z4817,Z1314,Z1314⟩,⟨(R u48 Z2038 48),(R (R (R Z6459 u21 21) u85 85) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3101,Z7494,Z3101,Z3101⟩⟩,⟨⟨Z590,Z4190,Z590,Z590⟩,⟨(R u96 Z1445 96),Z5140,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),Z6798,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3319,Z7632,Z3319,Z3319⟩⟩,⟨⟨Z764,Z4404,Z764,Z764⟩,⟨(R u32 Z1582 32),Z5471,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2466 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,(R Z7795 u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1146 u85 85),Z4666,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1899,Z6162,Z1899,Z1899⟩,⟨Z2958,Z7354,Z2958,Z2958⟩⟩,⟨⟨Z382,Z4038,Z382,Z382⟩,⟨(R u74 Z1353 74),Z4916,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2076 112),Z6526,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3147,(R Z7531 u99 99),Z3147,Z3147⟩⟩,⟨⟨Z628,Z4234,Z628,Z628⟩,⟨(R Z1488 u21 21),Z5178,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2281 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3359,(R (R (R Z7652 u21 21) u85 85) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4462,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1636 32),Z5658,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z7029,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,Z3572⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3854,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u32 Z1209 32),Z4716,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1948,Z6332,Z1948,Z1948⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7411 u21 21) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4086,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1394,Z5028,Z1394,Z1394⟩,⟨(R Z2162 u10 10),Z6713,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3182,(R (R Z7568 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z664,Z4292,Z664,Z664⟩,⟨Z1519,Z5247,Z1519,Z1519⟩,⟨Z2340,(R (R Z6889 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3427,(R (R Z7680 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z941,Z4510,Z941,Z941⟩,⟨(R u96 Z1656 96),Z5816,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2734,(R (R Z7113 u21 21) u85 85),Z2734,Z2734⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3654,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z967,Z4522,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5951,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7128 u99 99),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z277,Z3862,Z277,Z277⟩,⟨(R u32 Z1218 32),Z4733,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1956,(R (R Z6354 u21 21) u85 85),Z1956,Z1956⟩,⟨(R u51 Z3008 51),Z7421,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4102,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1399,Z5058,Z1399,Z1399⟩,⟨(R u74 Z2171 74),Z6721,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3205 u110 110),(R (R Z7575 u21 21) u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z670 u73 73),Z4310,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1530 32),Z5261,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6930,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3436,Z7690,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3697,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1024 116),Z4570,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1772,Z6028,Z1772,Z1772⟩,⟨(R u119 Z2821 119),Z7312,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z320,Z3879,Z320,Z320⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4773,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1992,Z6422,Z1992,Z1992⟩,⟨(R Z3077 u52 52),Z7451,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z545,Z4154,Z545,Z545⟩,⟨(R u32 Z1418 32),Z5094,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2218,Z6772,Z2218,Z2218⟩,⟨Z3264,(R Z7603 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z737,Z4366,Z737,Z737⟩,⟨Z1570,Z5298,Z1570,Z1570⟩,⟨(R u48 Z2406 48),Z6963,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3464,Z7747,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z167,Z3735,Z167,Z167⟩,⟨Z1133,Z4626,Z1133,Z1133⟩,⟨Z1859,Z6094,Z1859,Z1859⟩,⟨(R Z2866 u52 52),(R (R Z7338 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z352 u67 67),Z4002,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1337,Z4868,Z1337,Z1337⟩,⟨(R u48 Z2048 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3121,(R (R (R Z7503 u21 21) u85 85) u99 99),Z3121,Z3121⟩⟩,⟨⟨Z599,Z4204,Z599,Z599⟩,⟨(R u96 Z1456 96),Z5146,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z6813,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3326,(R (R Z7638 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R Z774 u111 111),Z4430,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u96 Z1603 96),Z5486,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2483 112),(R Z6992 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3540,Z7817,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3827,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1180,Z4680,Z1180,Z1180⟩,⟨Z1923,Z6274,Z1923,Z1923⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7368 u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z391,Z4052,Z391,Z391⟩,⟨Z1371,Z4927,Z1371,Z1371⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6570 u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3156 u121 121),(R Z7538 u99 99),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4250,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1502,Z5197,Z1502,Z1502⟩,⟨Z2295,Z6837,Z2295,Z2295⟩,⟨Z3382,(R (R (R Z7659 u21 21) u85 85) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z895,Z4478,Z895,Z895⟩,⟨(R u96 Z1645 96),Z5738,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7065,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z988 u67 67) u115 115),Z4534,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1727,Z5978,Z1727,Z1727⟩,⟨Z2768,(R Z7142 u99 99),Z2768,Z2768⟩⟩,⟨⟨Z288,Z3866,Z288,Z288⟩,⟨(R u96 Z1232 96),Z4742,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,⟨Z3018,(R (R (R Z7425 u21 21) u85 85) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,⟨Z1403,Z5063,Z1403,Z1403⟩,⟨(R u74 Z2182 74),Z6734,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3210 u110 110),(R Z7579 u99 99),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z693 u10 10),Z4326,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1534 32),Z5265,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3443,(R Z7698 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3704,Z141,Z141⟩,⟨Z1029,Z4586,Z1029,Z1029⟩,⟨Z1783,Z6046,Z1783,Z1783⟩,⟨(R u119 Z2829 119),(R (R Z7320 u21 21) u85 85),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R Z326 u5 5),Z3883,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1301 u73 73),Z4779,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z2007,Z6448,Z2007,Z2007⟩,⟨(R u116 Z3086 116),(R Z7459 u99 99),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4166,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z5106,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2236 u99 99) u111 111),Z6778,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7609,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z742,Z4382,Z742,Z742⟩,⟨(R u32 Z1575 32),Z5306,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),(R (R Z6971 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3489,(R Z7769 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z187,Z3760,Z187,Z187⟩,⟨Z1139,Z4638,Z1139,Z1139⟩,⟨(R Z1866 u99 99),(R (R Z6121 u21 21) u85 85),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7343,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z372,Z4018,Z372,Z372⟩,⟨(R u74 Z1341 74),Z4904,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2064 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7509 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z606 74),Z4214,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1466,Z5158,Z1466,Z1466⟩,⟨Z2266,(R (R Z6819 u21 21) u85 85),Z2266,Z2266⟩,⟨Z3333,(R (R (R Z7643 u21 21) u85 85) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4438,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z5508,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2516 113),Z7000,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3557⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,⟨(R u119 Z1192 119),Z4692,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1930,(R (R Z6301 u21 21) u85 85),Z1930,Z1930⟩,⟨Z2985,Z7381,Z2985,Z2985⟩⟩,⟨⟨Z401,Z4062,Z401,Z401⟩,⟨Z1378,Z4934,Z1378,Z1378⟩,⟨(R Z2131 u73 73),Z6602,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3166,Z7544,Z3166,Z3166⟩⟩,⟨⟨Z648,Z4266,Z648,Z648⟩,⟨Z1511,Z5216,Z1511,Z1511⟩,⟨Z2312,Z6841,Z2312,Z2312⟩,⟨Z3393,(R (R Z7665 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4490,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5746,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7095 u21 21) u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u52 52),Z4546,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5990,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2780,Z7172,Z2780,Z2780⟩⟩,⟨⟨(R Z295 u66 66),Z3871,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1241 96),Z4754,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1972 u110 110),(R (R Z6402 u21 21) u85 85),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3035,(R (R Z7431 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,⟨Z1407,Z5068,Z1407,Z1407⟩,⟨Z2200,(R Z6739 u99 99),Z2200,Z2200⟩,⟨Z3234,(R Z7588 u99 99),Z3234,Z3234⟩⟩,⟨⟨(R u74 Z702 74),Z4338,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1548 96),Z5272,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z6952,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3451,Z7716,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z159,Z3713,Z159,Z159⟩,⟨(R u116 Z1035 116),Z4600,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1818,(R (R Z6056 u21 21) u85 85),Z1818,Z1818⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7325,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z335,Z3974,Z335,Z335⟩,⟨Z1307,Z4807,Z1307,Z1307⟩,⟨Z2030,(R (R Z6454 u21 21) u85 85),Z2030,Z2030⟩,⟨(R u116 Z3093 116),Z7491,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z565,Z4178,Z565,Z565⟩,⟨(R u32 Z1432 32),Z5127,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2241 u99 99) u111 111),Z6795,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7616,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z749,Z4398,Z749,Z749⟩,⟨(R u32 Z1579 32),Z5455,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,(R Z7780 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3764,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1143 u85 85),Z4652,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6142,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2879 116),Z7350,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z378,Z4030,Z378,Z378⟩,⟨(R u74 Z1349 74),Z4912,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2071 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3139,(R Z7522 u99 99),Z3139,Z3139⟩⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨Z1479,Z5166,Z1479,Z1479⟩,⟨(R u112 Z2275 112),(R (R Z6824 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3351,(R (R Z7649 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4450,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z5543,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7014,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3563⟩⟩,⟨⟨⟨Z266,Z3847,Z266,Z266⟩,⟨Z1201,Z4700,Z1201,Z1201⟩,⟨Z1942,Z6322,Z1942,Z1942⟩,⟨(R (R Z2994 u114 114) u121 121),Z7403,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4078,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1388,Z4996,Z1388,Z1388⟩,⟨Z2136,Z6686,Z2136,Z2136⟩,⟨Z3177,Z7560,Z3177,Z3177⟩⟩,⟨⟨Z658,Z4282,Z658,Z658⟩,⟨(R Z1516 u85 85),Z5230,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2319,(R Z6855 u99 99),Z2319,Z2319⟩,⟨Z3399,(R (R Z7671 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4498,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1653 96),Z5801,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R (R Z7109 u21 21) u85 85) u99 99),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1019 116),Z4558,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6012,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R Z2785 u114 114),Z7305,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R u96 Z1247 96),Z4762,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1977,(R Z6413 u99 99),Z1977,Z1977⟩,⟨(R (R Z3049 u115 115) u121 121),Z7441,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z535 u9 9),Z4146,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1411,Z5072,Z1411,Z1411⟩,⟨Z2209,Z6766,Z2209,Z2209⟩,⟨Z3250,(R Z7597 u99 99),Z3250,Z3250⟩⟩,⟨⟨(R Z721 u110 110),Z4350,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1558 96),Z5284,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),Z6958,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,(R Z7733 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z163,Z3719,Z163,Z163⟩,⟨Z1112,Z4614,Z1112,Z1112⟩,⟨(R Z1844 u52 52),(R Z6066 u99 99),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2861 u52 52) u55 55),(R (R Z7333 u21 21) u85 85),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R Z347 u67 67),Z3986,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1316,Z4834,Z1316,Z1316⟩,⟨(R u48 Z2039 48),(R (R (R Z6460 u21 21) u85 85) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3105,Z7496,Z3105,Z3105⟩⟩,⟨⟨(R Z591 u10 10),Z4194,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1446 96),Z5142,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3321,(R (R Z7633 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z767,Z4410,Z767,Z767⟩,⟨(R u96 Z1599 96),Z5473,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2469 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3512,(R Z7796 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3816,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1147,Z4670,Z1147,Z1147⟩,⟨Z1906,Z6166,Z1906,Z1906⟩,⟨Z2959,Z7355,Z2959,Z2959⟩⟩,⟨⟨Z383,Z4042,Z383,Z383⟩,⟨Z1355,Z4919,Z1355,Z1355⟩,⟨Z2079,(R Z6536 u99 99),Z2079,Z2079⟩,⟨Z3151,(R Z7532 u99 99),Z3151,Z3151⟩⟩,⟨⟨Z634,Z4236,Z634,Z634⟩,⟨Z1489,Z5183,Z1489,Z1489⟩,⟨(R u112 Z2285 112),Z6829,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3372,(R (R (R Z7653 u21 21) u85 85) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1639 32),Z5712,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u116 Z2671 116),Z7036,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3579⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3858,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1210 32),Z4718,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1950,Z6340,Z1950,Z1950⟩,⟨Z2999,Z7412,Z2999,Z2999⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4090,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1395,Z5030,Z1395,Z1395⟩,⟨Z2164,Z6717,Z2164,Z2164⟩,⟨Z3184,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3184,Z3184⟩⟩,⟨⟨(R Z665 u73 73),Z4294,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1520 32),Z5253,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2341,(R Z6892 u99 99),Z2341,Z2341⟩,⟨Z3430,(R (R Z7681 u21 21) u85 85),Z3430,Z3430⟩⟩,⟨⟨(R u51 Z945 51),Z4514,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1657 96),Z5871,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2748,(R (R Z7115 u21 21) u85 85),Z2748,Z2748⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z984 u115 115),Z4526,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨(R (R Z2756 u50 50) u53 53),Z7134,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z282,Z3863,Z282,Z282⟩,⟨(R u32 Z1219 32),Z4734,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1957,(R (R Z6356 u21 21) u85 85),Z1957,Z1957⟩,⟨Z3009,Z7422,Z3009,Z3009⟩⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,⟨Z1400,Z5059,Z1400,Z1400⟩,⟨(R u74 Z2172 74),(R Z6722 u99 99),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3206,(R (R Z7576 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R u32 Z1531 32),Z5262,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2346 u110 110),Z6932,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3437,Z7692,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3699,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u116 Z1025 116),Z4574,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u51 Z1773 51),Z6030,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u119 Z2822 119),Z7313,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z321 u5 5),Z3880,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4774,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2001 u55 55),Z6432,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z3078 u52 52),Z7452,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,⟨(R u32 Z1419 32),Z5101,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,Z6774,Z2219,Z2219⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7604 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z738,Z4370,Z738,Z738⟩,⟨Z1572,Z5303,Z1572,Z1572⟩,⟨(R u48 Z2407 48),Z6964,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,Z7752,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,⟨Z1134,Z4628,Z1134,Z1134⟩,⟨(R u116 Z1860 116),Z6100,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R Z7340 u21 21) u85 85),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,⟨Z1338,Z4870,Z1338,Z1338⟩,⟨(R u48 Z2050 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7504 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z600,Z4206,Z600,Z600⟩,⟨(R u96 Z1457 96),Z5147,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z6815,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3327,(R (R Z7640 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R Z775 u111 111),Z4432,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u96 Z1604 96),Z5497,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2484 112),Z6993,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3542,Z7832,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z247,Z3828,Z247,Z247⟩,⟨(R u119 Z1181 119),Z4682,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,⟨(R (R Z2970 u50 50) u57 57),Z7370,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z392,Z4054,Z392,Z392⟩,⟨Z1374,Z4930,Z1374,Z1374⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6574 u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3157 u121 121),Z7539,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4254,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1504,Z5203,Z1504,Z1504⟩,⟨Z2304,Z6838,Z2304,Z2304⟩,⟨Z3384,(R (R Z7660 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4482,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5743,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7070 u21 21) u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z4536,Z989,Z989⟩,⟨(R Z1734 u33 33),(R (R Z5981 u21 21) u85 85),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2774,(R Z7143 u99 99),Z2774,Z2774⟩⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,⟨(R u96 Z1235 96),Z4744,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1966,Z6384,Z1966,Z1966⟩,⟨(R u51 Z3019 51),(R (R Z7426 u21 21) u85 85),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,⟨Z1404,Z5064,Z1404,Z1404⟩,⟨(R Z2183 u110 110),Z6735,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3211,Z7580,Z3211,Z3211⟩⟩,⟨⟨(R Z694 u10 10),Z4330,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1535 32),Z5266,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z6949,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3445,(R Z7703 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z146,Z3706,Z146,Z146⟩,⟨(R u116 Z1030 116),Z4590,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u51 Z1784 51),Z6050,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u119 Z2833 119),Z7321,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z328,Z3884,Z328,Z328⟩,⟨(R (R Z1304 u73 73) u121 121),Z4799,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨(R u119 Z2013 119),(R (R Z6449 u21 21) u85 85),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u116 Z3087 116),(R Z7460 u99 99),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4168,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z5107,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2237 u99 99) u111 111),(R (R Z6781 u21 21) u85 85),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7610,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z745,Z4386,Z745,Z745⟩,⟨(R u32 Z1576 32),Z5368,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3491,(R Z7773 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3761,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1140,Z4642,Z1140,Z1140⟩,⟨Z1871,(R (R Z6122 u21 21) u85 85),Z1871,Z1871⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7344 u99 99),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z374,Z4022,Z374,Z374⟩,⟨Z1342,Z4906,Z1342,Z1342⟩,⟨(R u112 Z2065 112),(R (R Z6481 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3133,(R (R Z7510 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨(R u74 Z607 74),Z4218,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1472,Z5160,Z1472,Z1472⟩,⟨(R u112 Z2269 112),(R (R (R Z6820 u21 21) u85 85) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3335,(R (R Z7644 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4442,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z5537,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2517 113),(R Z7001 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3559⟩⟩,⟨⟨⟨Z262,Z3832,Z262,Z262⟩,⟨(R u119 Z1193 119),Z4694,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1931,(R (R Z6302 u21 21) u85 85),Z1931,Z1931⟩,⟨Z2988,Z7395,Z2988,Z2988⟩⟩,⟨⟨Z403,Z4066,Z403,Z403⟩,⟨Z1380,Z4935,Z1380,Z1380⟩,⟨(R (R Z2133 u73 73) u121 121),Z6622,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3167,Z7545,Z3167,Z3167⟩⟩,⟨⟨Z652,Z4270,Z652,Z652⟩,⟨(R Z1513 u85 85),Z5217,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2313,Z6846,Z2313,Z2313⟩,⟨Z3394,(R (R Z7666 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z920,Z4492,Z920,Z920⟩,⟨(R u96 Z1650 96),Z5757,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7102,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1015 u52 52),Z4550,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1749,(R Z5994 u99 99),Z1749,Z1749⟩,⟨(R Z2781 u114 114),Z7294,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z296 u66 66),Z3872,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1242 96),Z4757,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1974 u110 110),(R (R Z6403 u21 21) u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3044,(R (R Z7432 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,⟨Z1408,Z5069,Z1408,Z1408⟩,⟨Z2203,Z6745,Z2203,Z2203⟩,⟨(R Z3235 u55 55),Z7589,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u74 Z703 74),Z4342,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1549 96),Z5277,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),Z6954,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,Z7725,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3715,Z160,Z160⟩,⟨Z1036,Z4602,Z1036,Z1036⟩,⟨Z1819,Z6059,Z1819,Z1819⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7327,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z336,Z3976,Z336,Z336⟩,⟨Z1311,Z4812,Z1311,Z1311⟩,⟨(R u48 Z2032 48),(R (R (R Z6457 u21 21) u85 85) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3094,(R Z7492 u99 99),Z3094,Z3094⟩⟩,⟨⟨(R Z587 u10 10),Z4182,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1440 96),Z5132,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z6796,Z2242,Z2242⟩,⟨Z3317,Z7617,Z3317,Z3317⟩⟩,⟨⟨Z761,Z4400,Z761,Z761⟩,⟨(R u32 Z1580 32),Z5459,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2460 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3500,(R Z7781 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3787,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1144 u85 85),Z4658,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6150,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2885 116),Z7351,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z379,Z4032,Z379,Z379⟩,⟨(R u74 Z1350 74),Z4913,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2073 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3141,Z7523,Z3141,Z3141⟩⟩,⟨⟨Z621,Z4230,Z621,Z621⟩,⟨Z1482,Z5167,Z1482,Z1482⟩,⟨(R u112 Z2279 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3352,(R (R Z7650 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4454,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1630 32),Z5603,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7017,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3564⟩⟩,⟨⟨⟨Z267,Z3848,Z267,Z267⟩,⟨(R u32 Z1203 32),Z4710,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1943,Z6324,Z1943,Z1943⟩,⟨(R Z2995 u121 121),Z7404,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4080,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1389,Z5007,Z1389,Z1389⟩,⟨Z2144,Z6688,Z2144,Z2144⟩,⟨Z3180,Z7566,Z3180,Z3180⟩⟩,⟨⟨Z659,Z4286,Z659,Z659⟩,⟨(R Z1517 u85 85),Z5236,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2338,Z6876,Z2338,Z2338⟩,⟨Z3422,(R (R Z7672 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4502,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1654 96),Z5813,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7110 u21 21) u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3683,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1021,Z4562,Z1021,Z1021⟩,⟨(R (R Z1763 u66 66) u114 114),Z6018,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R Z2786 u114 114),(R (R Z7308 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z308,Z3876,Z308,Z308⟩,⟨Z1250,Z4763,Z1250,Z1250⟩,⟨Z1981,(R Z6414 u99 99),Z1981,Z1981⟩,⟨(R (R Z3051 u115 115) u121 121),Z7442,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z536 u9 9),Z4148,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1412,Z5077,Z1412,Z1412⟩,⟨Z2211,(R (R Z6767 u21 21) u85 85),Z2211,Z2211⟩,⟨(R u119 Z3252 119),(R Z7598 u99 99),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z724,Z4354,Z724,Z724⟩,⟨(R u96 Z1559 96),Z5286,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,(R Z7738 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z164,Z3721,Z164,Z164⟩,⟨Z1114,Z4618,Z1114,Z1114⟩,⟨(R u116 Z1856 116),Z6070,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R (R Z7334 u21 21) u85 85) u99 99),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R Z348 u67 67),Z3990,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1330 u10 10),Z4843,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2041 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3108,Z7499,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z593 74),Z4196,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1450 96),Z5143,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6807,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3323,(R (R (R Z7634 u21 21) u85 85) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z771,Z4418,Z771,Z771⟩,⟨(R u96 Z1600 96),Z5476,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),Z6982,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3514,Z7800,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3817,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1148,Z4674,Z1148,Z1148⟩,⟨Z1912,(R (R Z6245 u21 21) u85 85),Z1912,Z1912⟩,⟨Z2962,Z7360,Z2962,Z2962⟩⟩,⟨⟨Z385,Z4044,Z385,Z385⟩,⟨Z1360,Z4922,Z1360,Z1360⟩,⟨Z2083,Z6552,Z2083,Z2083⟩,⟨(R Z3152 u121 121),(R Z7534 u99 99),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4238,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1490 u21 21),Z5184,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2286 112),Z6832,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3375,(R (R (R Z7655 u21 21) u85 85) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4468,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1642 32),Z5720,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2672 116),Z7053,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3589⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3859,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1212 32),Z4722,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1951,Z6342,Z1951,Z1951⟩,⟨(R u51 Z3004 51),Z7413,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4094,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1396,Z5036,Z1396,Z1396⟩,⟨Z2165,Z6718,Z2165,Z2165⟩,⟨Z3189,(R (R Z7570 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R Z666 u73 73),Z4298,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1521 32),Z5258,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6894,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3432,(R (R Z7686 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u51 Z946 51),Z4516,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1658 96),Z5879,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2749,(R (R Z7116 u21 21) u85 85),Z2749,Z2749⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3660,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4528,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1723,Z5966,Z1723,Z1723⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7137 u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z283,Z3864,Z283,Z283⟩,⟨(R u32 Z1221 32),Z4736,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1960,Z6362,Z1960,Z1960⟩,⟨(R u51 Z3016 51),(R (R Z7423 u21 21) u85 85),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z517,Z4106,Z517,Z517⟩,⟨Z1401,Z5060,Z1401,Z1401⟩,⟨(R u74 Z2177 74),Z6726,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3207 u110 110),(R (R Z7577 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z679,Z4318,Z679,Z679⟩,⟨(R u32 Z1532 32),Z5263,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3439,Z7695,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1027,Z4578,Z1027,Z1027⟩,⟨(R u51 Z1775 51),Z6039,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u119 Z2823 119),Z7318,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z322 u5 5),Z3881,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4775,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2002 u55 55),Z6442,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u116 Z3080 116),(R Z7453 u99 99),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z557,Z4160,Z557,Z557⟩,⟨(R u32 Z1420 32),Z5103,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2225,Z6776,Z2225,Z2225⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7605,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z740,Z4374,Z740,Z740⟩,⟨(R u32 Z1573 32),Z5304,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),Z6966,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,Z7753,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3758,Z185,Z185⟩,⟨Z1137,Z4630,Z1137,Z1137⟩,⟨(R u116 Z1863 116),Z6110,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 Z2869 119),(R (R Z7341 u21 21) u85 85),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z354,Z4010,Z354,Z354⟩,⟨(R u74 Z1339 74),Z4875,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2058 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3128 u57 57),(R (R Z7505 u21 21) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z601,Z4210,Z601,Z601⟩,⟨(R u96 Z1458 96),Z5152,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),Z6816,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3328,(R (R Z7641 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z777,Z4434,Z777,Z777⟩,⟨(R u96 Z1605 96),Z5501,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2485 112),Z6996,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3553⟩⟩,⟨⟨⟨Z258,Z3829,Z258,Z258⟩,⟨(R u119 Z1184 119),Z4686,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1925,Z6282,Z1925,Z1925⟩,⟨(R (R Z2971 u50 50) u57 57),Z7374,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z395,Z4056,Z395,Z395⟩,⟨Z1375,Z4931,Z1375,Z1375⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6594 u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3158,Z7541,Z3158,Z3158⟩⟩,⟨⟨Z646,Z4258,Z646,Z646⟩,⟨Z1505,Z5211,Z1505,Z1505⟩,⟨Z2305,(R Z6839 u99 99),Z2305,Z2305⟩,⟨Z3385,(R (R Z7662 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4484,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5744,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7083 u21 21) u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z4538,Z992,Z992⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z5982 u21 21) u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2775,Z7156,Z2775,Z2775⟩⟩,⟨⟨Z293,Z3869,Z293,Z293⟩,⟨(R u96 Z1236 96),Z4745,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1969,Z6400,Z1969,Z1969⟩,⟨Z3031,(R (R Z7427 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,⟨Z1405,Z5065,Z1405,Z1405⟩,⟨Z2189,(R (R Z6736 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3223,Z7585,Z3223,Z3223⟩⟩,⟨⟨Z695,Z4334,Z695,Z695⟩,⟨(R u96 Z1546 96),Z5267,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),(R Z6950 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3446,Z7707,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z152,Z3708,Z152,Z152⟩,⟨(R u116 Z1031 116),Z4594,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u51 Z1785 51),(R (R Z6053 u21 21) u85 85),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7322,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z329,Z3885,Z329,Z329⟩,⟨(R (R Z1305 u73 73) u121 121),Z4803,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨(R u119 Z2019 119),(R (R Z6450 u21 21) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3088,(R (R Z7489 u21 21) u85 85),Z3088,Z3088⟩⟩,⟨⟨(R Z563 u67 67),Z4170,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1430 32),Z5110,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2238 u111 111),Z6793,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7611,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z747,Z4390,Z747,Z747⟩,⟨(R u32 Z1577 32),Z5389,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z6973 u21 21) u85 85) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3493,(R Z7774 u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3762,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1141,Z4646,Z1141,Z1141⟩,⟨Z1873,Z6126,Z1873,Z1873⟩,⟨(R u119 Z2876 119),Z7346,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z375,Z4026,Z375,Z375⟩,⟨(R u74 Z1343 74),Z4910,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2067 112),(R (R Z6485 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3134,(R (R Z7511 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z611,Z4222,Z611,Z611⟩,⟨Z1476,Z5163,Z1476,Z1476⟩,⟨(R u112 Z2273 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3337,(R (R Z7645 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4444,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1624,Z5540,Z1624,Z1624⟩,⟨(R u113 Z2520 113),(R Z7004 u99 99),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3560⟩⟩,⟨⟨⟨Z263,Z3842,Z263,Z263⟩,⟨(R u119 Z1194 119),Z4696,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1933,(R Z6314 u99 99),Z1933,Z1933⟩,⟨Z2991,Z7397,Z2991,Z2991⟩⟩,⟨⟨Z404,Z4070,Z404,Z404⟩,⟨Z1383,Z4957,Z1383,Z1383⟩,⟨(R (R Z2134 u73 73) u121 121),Z6646,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3175,Z7547,Z3175,Z3175⟩⟩,⟨⟨Z653,Z4274,Z653,Z653⟩,⟨(R Z1514 u85 85),Z5224,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2314,(R Z6851 u99 99),Z2314,Z2314⟩,⟨Z3395,(R (R Z7668 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R Z930 u66 66),Z4494,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u96 Z1651 96),Z5759,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2712 113),(R (R Z7107 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,Z4554,Z1016,Z1016⟩,⟨(R Z1760 u66 66),Z5998,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2782 u114 114),(R (R Z7295 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z298 u66 66),Z3873,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1244 96),Z4758,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z1975 u110 110),(R (R Z6404 u21 21) u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7433 u21 21) u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z533 u9 9),Z4138,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1409,Z5070,Z1409,Z1409⟩,⟨Z2204,Z6764,Z2204,Z2204⟩,⟨(R Z3236 u55 55),Z7590,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z705,Z4346,Z705,Z705⟩,⟨(R u96 Z1556 96),Z5279,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),Z6956,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,Z7730,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1095,Z4606,Z1095,Z1095⟩,⟨Z1822,Z6062,Z1822,Z1822⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7330,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z340,Z3978,Z340,Z340⟩,⟨Z1312,Z4816,Z1312,Z1312⟩,⟨(R u48 Z2035 48),(R (R (R Z6458 u21 21) u85 85) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u116 Z3098 116),Z7493,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z588 u10 10),Z4186,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1444 96),Z5133,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R Z6797 u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3318,Z7630,Z3318,Z3318⟩⟩,⟨⟨Z762,Z4402,Z762,Z762⟩,⟨(R u32 Z1581 32),Z5464,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2461 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3505,(R Z7790 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u85 85),Z4662,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6152,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2946,(R Z7353 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z380,Z4034,Z380,Z380⟩,⟨(R u74 Z1352 74),Z4915,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2074 112),(R Z6498 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3145,Z7529,Z3145,Z3145⟩⟩,⟨⟨Z622,Z4232,Z622,Z622⟩,⟨Z1485,Z5176,Z1485,Z1485⟩,⟨(R u112 Z2280 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3357,(R (R Z7651 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4458,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1633 32),Z5624,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7028,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3566⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3849,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1206 32),Z4714,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1946,Z6330,Z1946,Z1946⟩,⟨(R (R Z2996 u114 114) u121 121),Z7410,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4082,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1390,Z5023,Z1390,Z1390⟩,⟨(R Z2159 u10 10),Z6710,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3181,(R (R Z7567 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z660,Z4290,Z660,Z660⟩,⟨(R Z1518 u85 85),Z5242,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2339,Z6887,Z2339,Z2339⟩,⟨Z3424,(R (R Z7679 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨Z936,Z4506,Z936,Z936⟩,⟨(R u96 Z1655 96),Z5815,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2724 113),(R (R Z7111 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3684,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1022 116),Z4566,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1770,Z6022,Z1770,Z1770⟩,⟨(R u119 Z2815 119),Z7310,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z309,Z3877,Z309,Z309⟩,⟨Z1254,Z4767,Z1254,Z1254⟩,⟨Z1984,(R Z6415 u99 99),Z1984,Z1984⟩,⟨Z3052,Z7445,Z3052,Z3052⟩⟩,⟨⟨(R Z538 u9 9),Z4150,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1413,Z5083,Z1413,Z1413⟩,⟨Z2212,Z6768,Z2212,Z2212⟩,⟨(R u119 Z3255 119),(R Z7600 u99 99),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z735,Z4358,Z735,Z735⟩,⟨(R u96 Z1560 96),Z5287,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z6961,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,(R Z7739 u99 99),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z165,Z3724,Z165,Z165⟩,⟨(R Z1119 u21 21),Z4620,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1857,Z6074,Z1857,Z1857⟩,⟨(R Z2864 u55 55),(R (R Z7335 u21 21) u85 85),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z349 u67 67),Z3994,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1333 u10 10),Z4854,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2045 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3109,(R (R Z7501 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z594 74),Z4198,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1451 96),Z5144,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z6808,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3324,(R (R Z7635 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨(R Z772 u111 111),Z4422,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u96 Z1601 96),Z5480,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2481 112),Z6987,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,Z7801,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1173 u55 55),Z4676,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1920,(R (R Z6246 u21 21) u85 85),Z1920,Z1920⟩,⟨Z2965,(R Z7363 u99 99),Z2965,Z2965⟩⟩,⟨⟨Z386,Z4046,Z386,Z386⟩,⟨Z1362,Z4924,Z1362,Z1362⟩,⟨Z2084,Z6561,Z2084,Z2084⟩,⟨(R Z3153 u121 121),(R Z7536 u99 99),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4242,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1498,Z5185,Z1498,Z1498⟩,⟨(R u112 Z2287 112),Z6834,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3378,(R (R (R Z7657 u21 21) u85 85) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z883,Z4470,Z883,Z883⟩,⟨(R u96 Z1643 96),Z5727,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2673 116),(R (R Z7056 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3591⟩⟩,⟨⟨⟨Z275,Z3860,Z275,Z275⟩,⟨(R u32 Z1215 32),Z4726,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1953,Z6352,Z1953,Z1953⟩,⟨Z3005,Z7415,Z3005,Z3005⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4098,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1397,Z5055,Z1397,Z1397⟩,⟨(R u74 Z2166 74),(R (R Z6719 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3191,(R (R Z7571 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R Z667 u73 73),Z4302,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1522 32),Z5259,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6896,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3433,(R (R Z7687 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R u51 Z956 51),Z4518,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5883,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R (R Z7117 u21 21) u85 85),Z2750,Z2750⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38587 ok38587)
