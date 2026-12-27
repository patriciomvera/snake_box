import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27788 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 981880387217866798) (lf 1138823) (lf 1138823)) (node (lf 16174686353) (lf 7382269960) (lf 16174686353) (lf 16174686353)) (node (lf 8929206034056095482002) (lf 7382384660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3482023) (lf 945863679390810154) (lf 3482023) (lf 3482023))) (node (node (lf 7600842263877932630150) (lf 117658683899990) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924949019) (lf 882782497342128140) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368537) (lf 1044917583901769750) (lf 14564368537) (lf 14564368537)) (node (lf 3473729) (lf 8707773038774536716358) (lf 3473729) (lf 3473729))) (node (node (lf 120407060603027) (lf 9298077833243826683932) (lf 120407060603027) (lf 120407060603027)) (node (lf 1663171) (lf 7748308128972945932302) (lf 1663171) (lf 1663171)) (node (lf 132506789159081) (lf 1107970178647736346) (lf 132506789159081) (lf 132506789159081)) (lf 3252619)) (node (node (lf 89464347826477860678565896) (lf 76967156219912) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100344827939109294114897932) (lf 9002956941965119864846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867061) (lf 1062977062656868388) (lf 68727597867061) (lf 68727597867061)) (lf 819744752848519196))) (node (node (node (lf 565269) (lf 900819991971561526) (lf 565269) (lf 565269)) (node (lf 93091568025198314593222676) (lf 111055640805384) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134154915848402) (lf 693636808537489430) (lf 134154915848402) (lf 134154915848402)) (node (lf 3424537) (lf 1126015363751493674) (lf 3424537) (lf 3424537))) (node (node (lf 936845490254913676) (lf 6862900447727854010392) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8389107765) (lf 891789696731217932) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 7748542320551616135190) (lf 138003407790235) (lf 138003407790235)) (lf 3375437)) (node (node (lf 87971467575436) (lf 9298113875234985246772) (lf 87971467575436) (lf 87971467575436)) (node (lf 118211393167559) (lf 882783596853886990) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726091) (lf 108856349081636) (lf 15906726091) (lf 15906726091)) (lf 3416479)) (node (node (lf 24741897609229) (lf 78068681129992) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1098960780235292692) (lf 1695823) (lf 1695823)) (node (lf 205616661053494) (lf 115454224187430) (lf 205616661053494) (lf 205616661053494)) (lf 837759151492251678))) (node (node (node (lf 10403045515) (lf 1080966176089964602) (lf 10403045515) (lf 10403045515)) (node (lf 65425170161687) (lf 1062957271447273480) (lf 65425170161687) (lf 65425170161687)) (node (lf 103367511405016791359471638) (lf 1044917583901655062) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178789) (lf 909835981346619442) (lf 3178789) (lf 3178789))) (node (node (lf 47832447049751) (lf 7895963151853741735960) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 891789696731267084) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 909811792090529818) (lf 6376087639) (lf 6376087639)) (lf 3359067)) (node (node (lf 7010483411371519295630) (lf 2818842644) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912455614661) (lf 1125977980355788814) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135039063399415980) (lf 135247849406500) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 954852740864573456)) (node (node (lf 61026184060971) (lf 115454224007176) (lf 61026184060971) (lf 61026184060971)) (node (lf 113813011087502) (lf 127550328438804) (lf 113813011087502) (lf 113813011087502)) (node (lf 139105067032763) (lf 1044943972181000230) (lf 139105067032763) (lf 139105067032763)) (lf 819747502097350696))) (node (node (node (lf 918828891648401546) (lf 1080976071694614604) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639541) (lf 639588114242846732) (lf 8120639541) (lf 8120639541)) (node (lf 1108003719927611542) (lf 1107967979624382486) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195187) (lf 1126029657402867762) (lf 3195187) (lf 3195187))) (node (node (lf 84628054252200188107194376) (lf 7600878297068635340824) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516153) (lf 1062926485256241164) (lf 516153) (lf 516153)) (node (lf 1990891) (lf 882790193923702810) (lf 1990891) (lf 1990891)) (lf 3211625)) (node (node (lf 1315079681447624741) (lf 8657453092) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113813212455051) (lf 1098956382189010958) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057856721) (lf 1098986069003108388) (lf 132507057856721) (lf 132507057856721)) (lf 837759151089598488)) (node (node (lf 7583703087) (lf 84665750994952) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 3355787284) (lf 16174948557) (lf 16174948557)) (node (lf 139104597409980) (lf 134148204118054) (lf 139104597409980) (lf 139104597409980)) (lf 918828892922937388)))) (node (node (node (node (lf 1335435) (lf 819754099167117364) (lf 1335435) (lf 1335435)) (node (lf 168229171789875) (lf 3355754504) (lf 168229171789875) (lf 168229171789875)) (node (lf 46734814781461) (lf 891820483057057812) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 1107993268392067114) (lf 3244303) (lf 3244303))) (node (node (lf 44531361898505) (lf 1135026963804553306) (lf 44531361898505) (lf 44531361898505)) (node (lf 138001394393243) (lf 1098955282677137420) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398278219) (lf 1107967979624480790) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211591) (lf 1062958371093446726) (lf 3211591) (lf 3211591))) (node (node (lf 6862900449933387776138) (lf 7379481342685233922078) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5167980613) (lf 693632410490978318) (lf 5167980613) (lf 5167980613)) (node (lf 128108541313192) (lf 7453376403172240179226) (lf 128108541313192) (lf 128108541313192)) (lf 3424633)) (node (node (lf 15570763945) (lf 76969169485832) (lf 15570763945) (lf 15570763945)) (node (lf 130305886871749) (lf 9003056021156922195982) (lf 130305886871749) (lf 130305886871749)) (node (lf 1675407238955171892) (lf 1126027458379579428) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 927831143905607708))) (node (node (node (lf 13355901063) (lf 954863187500105782) (lf 13355901063) (lf 13355901063)) (node (lf 16376103093) (lf 137447141097480) (lf 16376103093) (lf 16376103093)) (node (lf 65426915254355) (lf 7305604289999667413014) (lf 65426915254355) (lf 65426915254355)) (node (lf 3326235) (lf 1126029657402867754) (lf 3326235) (lf 3326235))) (node (node (lf 29139004497941) (lf 7822131139562495524888) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 1062926485121433612) (lf 12685107381) (lf 12685107381)) (node (lf 137453651968154) (lf 9076743922658138800150) (lf 137453651968154) (lf 137453651968154)) (lf 3195219)) (node (node (lf 1302559) (lf 10804822024) (lf 1302559) (lf 1302559)) (node (lf 8486466157489772093634) (lf 1062927584633061390) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930605) (lf 129749620146212) (lf 68727060930605) (lf 68727060930605)) (lf 734170311808974864)) (node (node (lf 59926403915789) (lf 78072707661832) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271330891) (lf 84665750994964) (lf 61029271330891) (lf 61029271330891)) (node (lf 66528440295513) (lf 111055640870950) (lf 66528440295513) (lf 66528440295513)) (lf 918823944785068062))) (node (node (node (lf 1946296333) (lf 918844288233209928) (lf 1946296333) (lf 1946296333)) (node (lf 135802102669463) (lf 108859033698312) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 1107967979624366102) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309863) (lf 1098987168514752562) (lf 3309863) (lf 3309863))) (node (node (lf 100615985504407) (lf 6715398552731947221016) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243487) (lf 1062926485121482764) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 84669777608730) (lf 6376054815) (lf 6376054815)) (lf 3408225)) (node (node (lf 855771900802154638) (lf 107762944606228) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 128107668906183) (lf 909805195020812302) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856929839) (lf 111055640870948) (lf 62129856929839) (lf 62129856929839)) (lf 89619862323216)) (node (node (lf 61027123585067) (lf 135247849226248) (lf 61027123585067) (lf 61027123585067)) (node (lf 7583965263) (lf 135247849357332) (lf 7583965263) (lf 7583965263)) (node (lf 2072701) (lf 945866977925742630) (lf 2072701) (lf 2072701)) (lf 927833893154439208))) (node (node (node (lf 25840603766799) (lf 963883580894396494) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 639588115719241740) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 891795194289405974) (lf 8120901719) (lf 8120901719)) (node (lf 3326259) (lf 8560181070686570725444) (lf 3326259) (lf 3326259))) (node (node (lf 972878685320454294) (lf 819738703118647320) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564861) (lf 78068681179150) (lf 1564861) (lf 1564861)) (node (lf 16577798375) (lf 1044919782924959770) (lf 16577798375) (lf 16577798375)) (lf 3211631)) (node (node (lf 161631833489447) (lf 108856349065249) (lf 161631833489447) (lf 161631833489447)) (node (lf 8634004080183119200394) (lf 8707745986390446866446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506990739632) (lf 1062958370958917668) (lf 132506990739632) (lf 132506990739632)) (lf 927831143637172248)) (node (node (lf 3288670225) (lf 1044919782924828680) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 127550328487956) (lf 16174948497) (lf 16174948497)) (node (lf 2048190) (lf 1126034055449444390) (lf 2048190) (lf 2048190)) (lf 981879287706239020)))) (node (node (node (node (lf 106505) (lf 927840490224205876) (lf 106505) (lf 106505)) (node (lf 33538661834789) (lf 127550328455176) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632852) (lf 1098987168514752532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3440913) (lf 1126008766681628714) (lf 3440913) (lf 3440913))) (node (node (lf 97316511015053) (lf 6198817656675055681552) (lf 97316511015053) (lf 97316511015053)) (node (lf 137451571470490) (lf 693631311247785996) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072694859) (lf 8707745990788493377558) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375433) (lf 1126010965705211978) (lf 3375433) (lf 3375433))) (node (node (lf 8043618172539877081226) (lf 7896107275837910876200) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 116561655931074) (lf 7453178238191565750286) (lf 116561655931074) (lf 116561655931074)) (node (lf 7315742763) (lf 9224317877447106904090) (lf 7315742763) (lf 7315742763)) (lf 3539321)) (node (node (lf 1342104577880981547) (lf 1044912086343319560) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912724033677) (lf 82465788182548) (lf 114912724033677) (lf 114912724033677)) (node (lf 134706416484532) (lf 134148204118052) (lf 134706416484532) (lf 134706416484532)) (lf 1080953531236483100))) (node (node (node (lf 4899086345) (lf 100066497855542) (lf 4899086345) (lf 4899086345)) (node (lf 65424767508519) (lf 127550328553480) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 9076491721079005593622) (lf 65426781003847) (lf 65426781003847)) (node (lf 3473693) (lf 909834881834975282) (lf 3473693) (lf 3473693))) (node (node (lf 46732801155093) (lf 9297870665461944008728) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 1125976880844144652) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1125982378402889750) (lf 8389369947) (lf 8389369947)) (lf 3342675)) (node (node (lf 86441664234464075638292494) (lf 127550328414216) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8486466157489704943750) (lf 78068681326606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314407980) (lf 137447141064740) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 774708755769425936)) (node (node (lf 130304812884109) (lf 84664140333064) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 1125984577425457172) (lf 114912858300615) (lf 114912858300615)) (node (lf 113643749955258445145505848) (lf 134148203626534) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981874339568369694))) (node (node (node (lf 42334217805837) (lf 981894680869027912) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682399894) (lf 1044950569250865160) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804116164807) (lf 882787994900414486) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195179) (lf 1098989367538040882) (lf 3195179) (lf 3195179))) (node (node (lf 6715326495144419672198) (lf 7822203197156533583896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564859) (lf 1098955282677383180) (lf 1564859) (lf 1564859)) (node (lf 106390194915959185433296928) (lf 891797393312628762) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795)) (node (node (lf 270353) (lf 134148203487252) (lf 270353) (lf 270353)) (node (lf 1044953874296258756) (lf 78072707891214) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13503521126143666798638) (lf 7382384676) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 756694357796782104)) (node (node (lf 12752126127) (lf 82466727706632) (lf 12752126127) (lf 12752126127)) (node (lf 7583965257) (lf 107756703236116) (lf 7583965257) (lf 7583965257)) (node (lf 114852675792889672121417788) (lf 1098993765584617510) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1080956280485314600))) (node (node (node (lf 1216014783430656015) (lf 1135020366734786638) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622745) (lf 8707502790911056789516) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 82470754402326) (lf 5973385241) (lf 5973385241)) (node (lf 3424567) (lf 909834884250943556) (lf 3424567) (lf 3424567))) (node (node (lf 32437673631771) (lf 927825094175735832) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 5682272792713718054926) (lf 1548473) (lf 1548473)) (node (lf 66528037642313) (lf 1125984577425588250) (lf 66528037642313) (lf 66528037642313)) (lf 3441009)) (node (node (lf 22542605918217) (lf 127550328455201) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162635) (lf 8707754993589701623822) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577896691) (lf 945866977925742628) (lf 16577896691) (lf 16577896691)) (lf 1080953530968047640)) (node (node (lf 11879702697) (lf 2818867208) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 135247849406484) (lf 185823237144659) (lf 185823237144659)) (node (lf 1056881) (lf 115454224252970) (lf 1056881) (lf 1056881)) (lf 810743601377476654)))) (node (node (node (node (lf 172045) (lf 1080962877555081268) (lf 172045) (lf 172045)) (node (lf 64324987412501) (lf 137447141064712) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319301) (lf 1099008059235991572) (lf 134704470319301) (lf 134704470319301)) (node (lf 3211543) (lf 111058056986666) (lf 3211543) (lf 3211543))) (node (node (lf 792721505079378060) (lf 6346391613663047041048) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4094124077) (lf 76968364376076) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 7748524306153106620438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244363) (lf 1126034055449444462) (lf 3244363) (lf 3244363))) (node (node (lf 85837127663781805736280084) (lf 7822230229749414133804) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468220762757857351) (lf 9224065669270903930894) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255266891) (lf 9224480007033692536858) (lf 8255266891) (lf 8255266891)) (lf 3277179)) (node (node (lf 1417261) (lf 693632409685573640) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 882787994900283412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528440148023) (lf 1126035154961088548) (lf 66528440148023) (lf 66528440148023)) (lf 774708756708950046))) (node (node (node (lf 40134926082057) (lf 927843788759089210) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258023) (lf 137447141163016) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907479) (lf 82466727821334) (lf 65427317907479) (lf 65427317907479)) (node (lf 3440927) (lf 107759522054194) (lf 3440927) (lf 3440927))) (node (node (lf 1237015) (lf 7379454317788934766616) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 76973196230668) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 84665214205978) (lf 6241820701) (lf 6241820701)) (lf 3408215)) (node (node (lf 87421577519247) (lf 78073983025166) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259986953) (lf 945833992576614414) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091565) (lf 115454224187428) (lf 139104396091565) (lf 139104396091565)) (lf 837759150552727568)) (node (node (lf 129754989961356) (lf 3355607048) (lf 129754989961356) (lf 129754989961356)) (node (lf 114363102478534) (lf 107756703219732) (lf 114363102478534) (lf 114363102478534)) (node (lf 13946297033705294348346) (lf 1098986069003108390) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 774711505823563816))) (node (node (node (lf 112711552868493) (lf 927853684363739212) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 1108013059601661960) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068102) (lf 1044917583901671446) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326251) (lf 1126015363751493682) (lf 3326251) (lf 3326251))) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 8707773006888699510796) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1098962979258679322) (lf 1925351) (lf 1925351)) (lf 3228003)) (node (node (lf 1319057) (lf 2550431777) (lf 1319057) (lf 1319057)) (node (lf 1486246156383649867) (lf 909805195020877838) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129856946257) (lf 945863679390810148) (lf 62129856946257) (lf 62129856946257)) (lf 783715955561054232)) (node (node (lf 1450033) (lf 1107967979624251400) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 127550328455188) (lf 14027448521) (lf 14027448521)) (node (lf 139105067180221) (lf 1099005860212703270) (lf 139105067180221) (lf 139105067180221)) (lf 810742501865848876))) (node (node (node (lf 113811198713999) (lf 116559172272212) (lf 113811198713999) (lf 113811198713999)) (node (lf 33539064422427) (lf 76968230027276) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 882787994900512790) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 1098986069003452484) (lf 3350935) (lf 3350935))) (node (node (lf 1270064576834273307) (lf 6862963500321660567580) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1515681) (lf 675618012786769934) (lf 1515681) (lf 1515681)) (node (lf 1621361844068098120) (lf 945840589646479386) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539313)) (node (node (lf 57727112241161) (lf 107759522054177) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 8707773007988211138574) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 115456103563300) (lf 16577880275) (lf 16577880275)) (lf 756694358065217564)) (node (node (lf 11879686289) (lf 111055640756232) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056162730178) (lf 111055640870932) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3285391) (lf 134148203626538) (lf 3285391) (lf 3285391)) (lf 918829992434565166))))) (node (node (node (node (node (lf 1204359) (lf 1080959579020197934) (lf 1204359) (lf 1204359)) (node (lf 8855234388183685070992) (lf 134148203511816) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1744981) (lf 134148203626516) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 1062957271447273514) (lf 3514795) (lf 3514795))) (node (node (lf 7600842271574514024582) (lf 1135024764781297750) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 67623924883483) (lf 909804095509004300) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564270233) (lf 1062931982679687190) (lf 14564270233) (lf 14564270233)) (node (lf 3506497) (lf 8707809067571555745862) (lf 3506497) (lf 3506497))) (node (node (lf 120407060603019) (lf 9298113862040845713436) (lf 120407060603019) (lf 120407060603019)) (node (lf 1728707) (lf 675618016813301774) (lf 1728707) (lf 1728707)) (node (lf 131957033582792) (lf 7305793443383040573466) (lf 131957033582792) (lf 131957033582792)) (lf 3277175)) (node (node (lf 12349472937) (lf 76968229961736) (lf 12349472937) (lf 12349472937)) (node (lf 114912724082885) (lf 9224317870850037137422) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528305913909) (lf 127550731649060) (lf 66528305913909) (lf 66528305913909)) (lf 837759151358033948))) (node (node (node (lf 565285) (lf 918834390481076278) (lf 565285) (lf 565285)) (node (lf 12617973941) (lf 127550328487944) (lf 12617973941) (lf 12617973941)) (node (lf 134154714497220) (lf 693636808805924886) (lf 134154714497220) (lf 134154714497220)) (node (lf 3490073) (lf 127550731649066) (lf 3490073) (lf 3490073))) (node (node (lf 10403111059) (lf 7379409281792660979736) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 909804095509135372) (lf 4094009373) (lf 4094009373)) (node (lf 137453652033738) (lf 909809595483504662) (lf 137453652033738) (lf 137453652033738)) (lf 3391821)) (node (node (lf 103364831715482) (lf 9298113888429124780108) (lf 103364831715482) (lf 103364831715482)) (node (lf 127007486189767) (lf 891790796242845710) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 111055640772644) (lf 16846250187) (lf 16846250187)) (lf 3506557)) (node (node (lf 59926403964965) (lf 882783596853706760) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806795) (lf 1107967979624251412) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577650871) (lf 7382319142) (lf 16577650871) (lf 16577650871)) (lf 878304192522305566))) (node (node (node (lf 13624270987) (lf 102265521111098) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 107759522054152) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 1062931982679572502) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211559) (lf 945864778902454322) (lf 3211559) (lf 3211559))) (node (node (lf 1252030385236410391) (lf 8043537104443686584344) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341791) (lf 909804095509184524) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 945840589646364698) (lf 6376087631) (lf 6376087631)) (lf 3391835)) (node (node (lf 720663361889681550) (lf 10804871188) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 119310502125765) (lf 78068681359374) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080994218401956012) (lf 137447141097508) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 963859940119330832)) (node (node (lf 34637770743847) (lf 127550328307720) (lf 34637770743847) (lf 34637770743847)) (node (lf 1712209) (lf 129749620129812) (lf 1712209) (lf 1712209)) (node (lf 16846250203) (lf 108859033698342) (lf 16846250203) (lf 16846250203)) (lf 837761900606865448))) (node (node (node (lf 918828892453707914) (lf 112161125761100) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825541145) (lf 5682236762817187397644) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 1125982378402299926) (lf 1777753) (lf 1777753)) (node (lf 3227955) (lf 134148204118066) (lf 3227955) (lf 3227955))) (node (node (lf 119309428007063) (lf 7822239225953552613400) (lf 119309428007063) (lf 119309428007063)) (node (lf 499769) (lf 9003074034455920082956) (lf 499769) (lf 499769)) (node (lf 1925283) (lf 891797393312661530) (lf 1925283) (lf 1925283)) (lf 3342697)) (node (node (lf 30239724216359) (lf 107756703219745) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 7305793436785970806798) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057660081) (lf 1107993268392067108) (lf 132507057660081) (lf 132507057660081)) (lf 878304192119652376)) (node (node (lf 3288703017) (lf 882790193923571720) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 107756703268884) (lf 14027432081) (lf 14027432081)) (node (lf 16846348479) (lf 135247849963558) (lf 16846348479) (lf 16846348479)) (lf 927836092177694764)))) (node (node (node (node (lf 1335443) (lf 837768497676632116) (lf 1335443) (lf 1335443)) (node (lf 168229171806259) (lf 107756703236104) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158293) (lf 107759522054164) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293455) (lf 1126007667169984554) (lf 3293455) (lf 3293455))) (node (node (lf 82209907429036952849072140) (lf 131952335061104) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001528610971) (lf 1107962482066096140) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278171) (lf 7305793441184017317910) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227975) (lf 1044946171607187530) (lf 3227975) (lf 3227975))) (node (node (lf 8043492070650799079562) (lf 7379517376979811090472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 693632410759413774) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449976939) (lf 9224263834251578359834) (lf 7449976939) (lf 7449976939)) (lf 3449251)) (node (node (lf 127555698294953) (lf 882782497342062600) (lf 127555698294953) (lf 127555698294953)) (node (lf 112713566560397) (lf 1062927584767868942) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664330421) (lf 129749754937380) (lf 139104664330421) (lf 139104664330421)) (lf 954852741669879836))) (node (node (node (lf 108861718642823) (lf 963870386754863158) (lf 108861718642823) (lf 108861718642823)) (node (lf 1499191) (lf 107756703334408) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 7453178242589612261398) (lf 65426915254343) (lf 65426915254343)) (node (lf 3375389) (lf 137447141654570) (lf 3375389) (lf 3375389))) (node (node (lf 46731190542357) (lf 7895918115857467949080) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 76973196214284) (lf 12685107373) (lf 12685107373)) (node (lf 1126020317460381850) (lf 9224317875248083648534) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227987)) (node (node (lf 17044242358287) (lf 2550407176) (lf 17044242358287) (lf 17044242358287)) (node (lf 7896134315035445444742) (lf 78072707842062) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722466349) (lf 7382286372) (lf 62129722466349) (lf 62129722466349)) (lf 734172510832263184)) (node (node (lf 90673421238059478307651596) (lf 1098956382188716040) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197556239) (lf 909811792090447892) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528440295481) (lf 127550328553510) (lf 66528440295481) (lf 66528440295481)) (lf 927831144039825438))) (node (node (node (lf 24740957921293) (lf 927851485340483656) (lf 24740957921293) (lf 24740957921293)) (node (lf 104465954168982) (lf 1044946171204288520) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804250415303) (lf 1125982378402283542) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326247) (lf 1126008766681628722) (lf 3326247) (lf 3326247))) (node (node (lf 118208171548823) (lf 7379481339386699038744) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 76973196263436) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 1125984577425539098) (lf 6375989279) (lf 6375989279)) (lf 3440993)) (node (node (lf 270367) (lf 111061479538708) (lf 270367) (lf 270367)) (node (lf 128107132035269) (lf 945833992576647182) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856700463) (lf 115454224252964) (lf 62129856700463) (lf 62129856700463)) (lf 1134996725959720976)) (node (node (lf 61026049810447) (lf 137447140917256) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465169) (lf 137447141048340) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792889672658419804) (lf 111058056986662) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 954855490918711336))) (node (node (node (lf 43432789811215) (lf 981897979403911246) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 639588116256112652) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 909809593067323414) (lf 5973401625) (lf 5973401625)) (node (lf 3375413) (lf 8707755023276515573828) (lf 3375413) (lf 3375413))) (node (node (lf 972878685320454294) (lf 7600896311467144855576) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564857) (lf 945833992576466958) (lf 1564857) (lf 1564857)) (node (lf 15638257863) (lf 1062934181702877210) (lf 15638257863) (lf 15638257863)) (lf 3244399)) (node (node (lf 161631833538599) (lf 108860308766756) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634058123378647646346) (lf 882783599672721422) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506990543024) (lf 108859033698340) (lf 132506990543024) (lf 132506990543024)) (lf 954852741401444376)) (node (node (lf 7583703081) (lf 84669777526792) (lf 7583703081) (lf 7583703081)) (node (lf 8855378520966094717072) (lf 129749620178964) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2015422) (lf 107756703334442) (lf 2015422) (lf 2015422)) (lf 1080958479508570156)))) (node (node (node (node (lf 172041) (lf 954862087988478004) (lf 172041) (lf 172041)) (node (lf 33538661834773) (lf 7382286344) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400518164) (lf 111058056986644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3457297) (lf 945866977925742634) (lf 3457297) (lf 3457297))) (node (node (lf 114908697059469) (lf 5829873772398985314328) (lf 114908697059469) (lf 114908697059469)) (node (lf 137451705688218) (lf 693631311784656908) (lf 137451705688218) (lf 137451705688218)) (node (lf 50033349713947) (lf 9002893895968383074326) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457353) (lf 9003056058540317540434) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 900812292504485928) (lf 1286173) (lf 1286173)) (node (lf 116561924366530) (lf 7748326143371455447054) (lf 116561924366530) (lf 116561924366530)) (node (lf 8255299691) (lf 9224434971037418749978) (lf 8255299691) (lf 8255299691)) (lf 3187075)) (node (node (lf 1342130966160048171) (lf 1062926485121237000) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 130306155323533) (lf 82465922400276) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135041812513849524) (lf 135247849963556) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 89620667629596))) (node (node (node (lf 22541666230281) (lf 1135007172595253302) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424767508503) (lf 7382384648) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 9224065673668950442006) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490077) (lf 945863679390810162) (lf 3490077) (lf 3490077))) (node (node (lf 5704491029) (lf 6420223625954293252120) (lf 5704491029) (lf 5704491029)) (node (lf 12685058205) (lf 76969169698828) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 9076897045045469675542) (lf 6241869853) (lf 6241869853)) (lf 3391829)) (node (node (lf 86441664369572614550798358) (lf 88520081440780) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 882783596853903374) (lf 1646665) (lf 1646665)) (node (lf 13429734148749316948012) (lf 3355787300) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 783715955024183312)) (node (node (lf 103365905588364) (lf 2416082952) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300559) (lf 2550431764) (lf 114912858300559) (lf 114912858300559)) (node (lf 113643749955257345633878072) (lf 945863679390810150) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1080953531370700830))) (node (node (node (lf 112710479093899) (lf 1080973872671359048) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515577) (lf 1062977062656868360) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 891795194289373206) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244331) (lf 1107996566926999602) (lf 3244331) (lf 3244331))) (node (node (lf 7895918115861830975622) (lf 7895990173451506008088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292335) (lf 1125976880844259340) (lf 12819292335) (lf 12819292335)) (node (lf 1777873) (lf 909811792090546202) (lf 1777873) (lf 1777873)) (lf 3539297)) (node (node (lf 1319071) (lf 82472029437974) (lf 1319071) (lf 1319071)) (node (lf 1044953874766045380) (lf 1098956382188945422) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1648378493627121710) (lf 135247849472036) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 878294296514854936)) (node (node (lf 11812593806) (lf 891795194289242120) (lf 11812593806) (lf 11812593806)) (node (lf 5436416017) (lf 108856349081620) (lf 5436416017) (lf 5436416017)) (node (lf 114852675792886373586534460) (lf 1108000964973576230) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 92369916461096))) (node (node (node (lf 1216014783430770703) (lf 963886879429279828) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524441) (lf 639588120282644492) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 1098960780235456534) (lf 8120901705) (lf 8120901705)) (node (lf 3359035) (lf 9076743947946906239044) (lf 3359035) (lf 3359035))) (node (node (lf 50029859676187) (lf 7896161310237346398232) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 675618011847245838) (lf 1548465) (lf 1548465)) (node (lf 66528037642281) (lf 882790193923768346) (lf 66528037642281) (lf 66528037642281)) (lf 3457393)) (node (node (lf 57727112241189) (lf 127550328553505) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 891790798927478798) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 1062960569982205988) (lf 16846332147) (lf 16846332147)) (lf 89620399194136)) (node (node (lf 11879702673) (lf 3355738120) (lf 11879702673) (lf 11879702673)) (node (lf 185823505580115) (lf 137447141097492) (lf 185823505580115) (lf 185823505580115)) (node (lf 3187075) (lf 127550328553514) (lf 3187075) (lf 3187075)) (lf 819750800632234030)))) (node (node (node (node (lf 303117) (lf 98966986227764) (lf 303117) (lf 303117)) (node (lf 64324987297813) (lf 3355787272) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 134148204118036) (lf 134704738771141) (lf 134704738771141)) (node (lf 3277079) (lf 1126010965704917034) (lf 3277079) (lf 3277079))) (node (node (lf 936836693155233932) (lf 6420178589958019465240) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8389107771) (lf 76968632811532) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 8560181045397803286550) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260747) (lf 1126035154961088622) (lf 3260747) (lf 3260747))) (node (node (lf 85837127663781805736280076) (lf 9297969755648862617644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179225630408775) (lf 78067876003854) (lf 179225630408775) (lf 179225630408775)) (node (lf 8255266859) (lf 2818883620) (lf 8255266859) (lf 8255266859)) (lf 3342715)) (node (node (lf 26941055131685) (lf 78067741605896) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 891795194289242132) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 205616728432726) (lf 107756703268902) (lf 205616728432726) (lf 205616728432726)) (lf 783715955963707422))) (node (node (node (lf 9597722763) (lf 954865386523361338) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258007) (lf 891820483057057800) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 882787994900398102) (lf 65426780905495) (lf 65426780905495)) (node (lf 3473695) (lf 1098986069003108402) (lf 3473695) (lf 3473695))) (node (node (lf 30238650343447) (lf 7527028270378879615000) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 1107962482066243596) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 84665751076890) (lf 8389369933) (lf 8389369933)) (lf 3424599)) (node (node (lf 105014032031895) (lf 1098956383061966862) (lf 105014032031895) (lf 105014032031895)) (node (lf 57729259970569) (lf 1044913185855160334) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057627309) (lf 127550328487972) (lf 132507057627309) (lf 132507057627309)) (lf 900809545336029200)) (node (node (lf 1433647) (lf 107756703088648) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 108856349065236) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1702428286225432634) (lf 1107993268392067110) (lf 1702428286225432634) (lf 1702428286225432634)) (lf 783718705078321192))) (node (node (node (lf 112711552966797) (lf 954875282128011340) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639543) (lf 1126027458379579400) (lf 8120639543) (lf 8120639543)) (node (lf 972895731106496662) (lf 1062931982679588886) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3391789) (lf 127550731649074) (lf 3391789) (lf 3391789))) (node (node (lf 13745439023113) (lf 7600869289869380583448) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 8707809035685718540300) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 1107970178647638042) (lf 1990887) (lf 1990887)) (lf 3260771)) (node (node (lf 29140078370853) (lf 10804838436) (lf 29140078370853) (lf 29140078370853)) (node (lf 1486246157188956235) (lf 1044913185855258638) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 111225898279995991998988336) (lf 1044942872669356068) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 878297595049787416)) (node (node (lf 3288719405) (lf 84664811470856) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 7382286356) (lf 16174948559) (lf 16174948559)) (node (lf 139105000128748) (lf 1108013059601661990) (lf 139105000128748) (lf 139105000128748)) (lf 819749701120606252))) (node (node (node (lf 113811198828687) (lf 1135023665269669972) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624059232299) (lf 76968364245004) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384969) (lf 891795194289471510) (lf 14564384969) (lf 14564384969)) (node (lf 3375425) (lf 1107993268392411204) (lf 3375425) (lf 3375425))) (node (node (lf 1270064576834289691) (lf 9297933718055750565916) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 855787295642878112) (lf 7231799294908138962958) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1621361844068098088) (lf 1044919782925025306) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3178869)) (node (node (lf 57727112224777) (lf 1098986069003108385) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 909805197436993550) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 1098993765584617508) (lf 16846315731) (lf 16846315731)) (lf 774708756574732316)) (node (node (lf 16174686381) (lf 115454224138248) (lf 16174686381) (lf 16174686381)) (node (lf 8043744303020015894674) (lf 115454224252948) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3350935) (lf 135247849472042) (lf 3350935) (lf 3350935)) (lf 927837191689322542))))) (node (node (node (node (node (lf 1335431) (lf 95668451344430) (lf 1335431) (lf 1335431)) (node (lf 32439284441139) (lf 135247849357320) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369477) (lf 135247849472020) (lf 48933972369477) (lf 48933972369477)) (node (lf 3547567) (lf 107759522054186) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 1080983768276009050) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 1062926485121302540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 977398781112287384) (lf 82470754467862) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3522881) (lf 8707908146763358076998) (lf 3522881) (lf 3522881))) (node (node (lf 120409073885339) (lf 6862945487022662680606) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 9076473702282449567758) (lf 1613893) (lf 1613893)) (node (lf 131957033582760) (lf 9076680874462378754074) (lf 131957033582760) (lf 131957033582760)) (lf 3375481)) (node (node (lf 127555698294953) (lf 76968364179464) (lf 127555698294953) (lf 127555698294953)) (node (lf 130306155323595) (lf 8707908115977032499214) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727329169461) (lf 1099005860212703268) (lf 68727329169461) (lf 68727329169461)) (lf 900809546141335580))) (node (node (node (lf 10134610055) (lf 927841589735833654) (lf 10134610055) (lf 10134610055)) (node (lf 134153036562613) (lf 7382319112) (lf 134153036562613) (lf 134153036562613)) (node (lf 134154915848388) (lf 693636809342795798) (lf 134154915848388) (lf 134154915848388)) (node (lf 3522841) (lf 1126027458379579434) (lf 3522841) (lf 3522841))) (node (node (lf 14161207443) (lf 7526983234382605828120) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 945832893064970252) (lf 8389107757) (lf 8389107757)) (node (lf 120410617757850) (lf 9224281846451064619030) (lf 120410617757850) (lf 120410617757850)) (lf 3490125)) (node (node (lf 846764701413228684) (lf 76974471086088) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 113812943986823) (lf 909805195020763150) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941613) (lf 115454224154660) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 59927477723179) (lf 891790796242665480) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197556295) (lf 84664811470868) (lf 61028197556295) (lf 61028197556295)) (node (lf 1112522164304265398) (lf 107756703334438) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 900809546275553310))) (node (node (node (lf 13624369291) (lf 1135009371618508858) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 1044943972181000200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 82470754353174) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227943) (lf 1044943972181000242) (lf 3227943) (lf 3227943))) (node (node (lf 1252047979033067543) (lf 756688308335345688) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309039) (lf 945832893065019404) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 1044919782924910618) (lf 6376087583) (lf 6376087583)) (lf 3318163)) (node (node (lf 855771900802187414) (lf 8657453076) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 128106595147973) (lf 882783596853936142) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930401964) (lf 107756703334436) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 981874338628845584)) (node (node (lf 25841409253391) (lf 7382138888) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465229) (lf 7382269972) (lf 5436465229) (lf 5436465229)) (node (lf 16846119099) (lf 1107994367903711270) (lf 16846119099) (lf 16846119099)) (lf 900812295390167080))) (node (node (node (lf 918828892453732493) (lf 1135019267223158860) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639529) (lf 639588115316588556) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 82466727870486) (lf 5973401685) (lf 5973401685)) (node (lf 3277107) (lf 1108019656671526962) (lf 3277107) (lf 3277107))) (node (node (lf 101165808427158) (lf 7896026202248525037592) (lf 101165808427158) (lf 101165808427158)) (node (lf 499745) (lf 78067741655054) (lf 499745) (lf 499745)) (node (lf 1990819) (lf 909811792090578970) (lf 1990819) (lf 1990819)) (lf 3178861)) (node (node (lf 1324087980348211239) (lf 107762944606244) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410416439435) (lf 7453367389375915655182) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789224625) (lf 945864778902454308) (lf 132506789224625) (lf 132506789224625)) (lf 900809545872900120)) (node (node (lf 3288702993) (lf 891797393312530440) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 111055640805396) (lf 16174948553) (lf 16174948553)) (node (lf 2048246) (lf 137447141654566) (lf 2048246) (lf 2048246)) (lf 954857689941966892)))) (node (node (node (node (lf 1597587) (lf 900818892459933748) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 108856349081608) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1098986069003108372) (lf 64327135043605) (lf 64327135043605)) (node (lf 3375377) (lf 945864778902454314) (lf 3375377) (lf 3375377))) (node (node (lf 82209907429036952849072136) (lf 1135039058432458864) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 104466222637210) (lf 675616912335618060) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398212635) (lf 7748515298953851863062) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293511) (lf 1062960570116702282) (lf 3293511) (lf 3293511))) (node (node (lf 8043618172539944263818) (lf 7600959370658021179432) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 954875284611965122) (lf 693632411296284686) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8255283307) (lf 909811794506760218) (lf 8255283307) (lf 8255283307)) (lf 3473785)) (node (node (lf 32438747504683) (lf 909804095508938760) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871693) (lf 1098956382189502478) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554908754132) (lf 1099008059235991588) (lf 138554908754132) (lf 138554908754132)) (lf 963859940924637212))) (node (node (node (lf 1677860873) (lf 981884785264377910) (lf 1677860873) (lf 1677860873)) (node (lf 31339772796967) (lf 108856349179912) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 7748326147769501958166) (lf 65426915254295) (lf 65426915254295)) (node (lf 3391773) (lf 1126035154961088554) (lf 3391773) (lf 3391773))) (node (node (lf 3556974613) (lf 8043492068447412797464) (lf 3556974613) (lf 3556974613)) (node (lf 12685107357) (lf 1098955282677268492) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 1098960780236013590) (lf 6241869909) (lf 6241869909)) (lf 3277139)) (node (node (lf 52228882882575) (lf 2818842632) (lf 52228882882575) (lf 52228882882575)) (node (lf 8486430125394151096454) (lf 1098956382188896270) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792233005) (lf 134148203528228) (lf 68726792233005) (lf 68726792233005)) (lf 734173610343907344)) (node (node (lf 90673421238059478307602444) (lf 1107963581577674760) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197523471) (lf 1098962979258581012) (lf 61028197523471) (lf 61028197523471)) (node (lf 113643749955258445950943320) (lf 129749620244518) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 954852741804097566))) (node (node (node (lf 42333143965709) (lf 954873083104755784) (lf 42333143965709) (lf 42333143965709)) (node (lf 135252682408119) (lf 1062960569982205960) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441649815) (lf 82466190966806) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522857) (lf 945866977925742642) (lf 3522857) (lf 3522857))) (node (node (lf 118209782161559) (lf 7527055291976643887128) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325103) (lf 1125976880844193804) (lf 12819325103) (lf 12819325103)) (node (lf 778333) (lf 84665751093274) (lf 778333) (lf 778333)) (lf 3473761)) (node (node (lf 270365) (lf 115454224113684) (lf 270365) (lf 270365)) (node (lf 128107668906181) (lf 1044913185855193102) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076637231) (lf 127550328553508) (lf 61030076637231) (lf 61030076637231)) (lf 734172511369134104)) (node (node (lf 61026049777679) (lf 82465788182536) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 2818883604) (lf 5436448841) (lf 5436448841)) (node (lf 114852675792889672658419772) (lf 1126010965704917030) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 963862690173468712))) (node (node (node (lf 43433863553039) (lf 1080977171206242382) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 7305550241306580729868) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 945838390623158294) (lf 5973385289) (lf 5973385289)) (node (lf 3391797) (lf 891820485741428804) (lf 3391797) (lf 3391797))) (node (node (lf 118759605141657) (lf 7896044216647034552344) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564849) (lf 78072707710990) (lf 1564849) (lf 1564849)) (node (lf 16577781959) (lf 84669777657882) (lf 16577781959) (lf 16577781959)) (lf 3285391)) (node (node (lf 1384489) (lf 127550328438817) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 7748524301755060109326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506722107568) (lf 1098987168514752548) (lf 132506722107568) (lf 132506722107568)) (lf 963859940656201752)) (node (node (lf 7583703057) (lf 1125984577425457160) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 7382319124) (lf 1728595) (lf 1728595)) (node (lf 1056893) (lf 108856349179946) (lf 1056893) (lf 1056893)) (lf 94568939716652)))) (node (node (node (node (lf 303113) (lf 963869287243235380) (lf 303113) (lf 303113)) (node (lf 29140480991253) (lf 134148203528200) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 1098993765584617492) (lf 119311307530437) (lf 119311307530437)) (node (lf 3490065) (lf 1044946171204288554) (lf 3490065) (lf 3490065))) (node (node (lf 114910844559503) (lf 7600761203478323494936) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548349) (lf 8707556834106585333772) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 9076680872263355498518) (lf 67626072694811) (lf 67626072694811)) (node (lf 3539273) (lf 1099005860212752488) (lf 3539273) (lf 3539273))) (node (node (lf 15944730714125) (lf 7379481350381815316524) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 8559982882616152113166) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1107970178648227866) (lf 7449960523) (lf 7449960523)) (lf 3219847)) (node (node (lf 1342130966965354539) (lf 76973196017672) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 130305886822541) (lf 82466190835732) (lf 130305886822541) (lf 130305886822541)) (node (lf 138554908508340) (lf 137447141654564) (lf 138554908508340) (lf 138554908508340)) (lf 1134996726765027356))) (node (node (node (lf 40133852274697) (lf 900822190994817082) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307680295) (lf 134148203626504) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003799) (lf 82465922514966) (lf 65426781003799) (lf 65426781003799)) (node (lf 3359007) (lf 1044942872669356082) (lf 3359007) (lf 3359007))) (node (node (lf 46732801187861) (lf 6641584554839210524696) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 1044912086343532556) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 9224480004834669281302) (lf 6241820749) (lf 6241820749)) (lf 3424597)) (node (node (lf 86441664369572614550798350) (lf 693632416597884942) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259987013) (lf 891790796242862094) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788191944845393964) (lf 108856349114404) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 810737552788455440)) (node (node (lf 129754989985965) (lf 2550300680) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858267791) (lf 2818867220) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056315) (lf 1044942872669356070) (lf 2056315) (lf 2056315)) (lf 89620801847326))) (node (node (node (lf 95118293082253) (lf 109962102505544) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 127550731649032) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 909809593067290646) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260715) (lf 1126010965704917042) (lf 3260715) (lf 3260715))) (node (node (lf 7896026202252887867526) (lf 8043564126041450856472) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292319) (lf 8707745985290935238668) (lf 12819292319) (lf 12819292319)) (node (lf 14497218720) (lf 945840589646381082) (lf 14497218720) (lf 14497218720)) (lf 3162467)) (node (node (lf 1319069) (lf 882787998994300950) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 1125977980355821582) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 137447141163044) (lf 1974385) (lf 1974385)) (lf 774708756306296856)) (node (node (lf 104465417232526) (lf 1044917583901540360) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965201) (lf 111055640772628) (lf 7583965201) (lf 7583965201)) (node (lf 139105067245805) (lf 1126015363751493670) (lf 139105067245805) (lf 139105067245805)) (lf 1134999476013858856))) (node (node (node (lf 96217938927759) (lf 981901277938794580) (lf 96217938927759) (lf 96217938927759)) (node (lf 833265998702641304) (lf 9002650696090946486284) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973286937) (lf 1107967979624415254) (lf 5973286937) (lf 5973286937)) (node (lf 3391803) (lf 1044942873072304196) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 963853891194765336) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548449) (lf 675618011981463566) (lf 1548449) (lf 1548449)) (node (lf 62129453998121) (lf 891797393312727066) (lf 62129453998121) (lf 62129453998121)) (lf 3482023)) (node (node (lf 26940786663433) (lf 891820483057057825) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 7748542316153569624078) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 111058056986660) (lf 16443662547) (lf 16443662547)) (lf 1134996726496591896)) (node (node (lf 16174686383) (lf 107756703219720) (lf 16174686383) (lf 16174686383)) (node (lf 185823505596499) (lf 107756703334420) (lf 185823505596499) (lf 185823505596499)) (node (lf 3219847) (lf 129749620244522) (lf 3219847) (lf 3219847)) (lf 837765199141748782)))) (node (node (node (node (lf 565261) (lf 1135006073083625524) (lf 565261) (lf 565261)) (node (lf 93089501971846011145191444) (lf 107756703268872) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098997070630109380) (lf 1126034055449444372) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3375385) (lf 115456103563306) (lf 3375385) (lf 3375385))) (node (node (lf 7674638256168252850316) (lf 6641539518842936737816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074925) (lf 76969169682444) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 9002902903167637831702) (lf 120410684874907) (lf 120410684874907)) (lf 3293515)) (node (node (lf 85837127663781805736230924) (lf 9298113870836938735660) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167279687) (lf 78068144439310) (lf 179226167279687) (lf 179226167279687)) (node (lf 7181262891) (lf 3355754532) (lf 7181262891) (lf 7181262891)) (lf 3375485)) (node (node (lf 59926672416811) (lf 78067875823624) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062962225558880396) (lf 945838390622994452) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 205616728432694) (lf 108856349114406) (lf 205616728432694) (lf 205616728432694)) (lf 810737553727979550))) (node (node (node (lf 10403029131) (lf 963872585778118714) (lf 10403029131) (lf 10403029131)) (node (lf 34638307581975) (lf 909834881834975240) (lf 34638307581975) (lf 34638307581975)) (node (lf 103366625961301253300994070) (lf 891795194289356822) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3490079) (lf 1107993268392067122) (lf 3490079) (lf 3490079))) (node (node (lf 47830836387863) (lf 7600815246673852039192) (lf 47830836387863) (lf 47830836387863)) (node (lf 9298010295745849426076) (lf 76969169731596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241755165) (lf 882790193923653658) (lf 6241755165) (lf 6241755165)) (lf 3490135)) (node (node (lf 105014032031887) (lf 2416189460) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135164195684672269221896) (lf 78072707858446) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104127393965) (lf 7382319140) (lf 139104127393965) (lf 139104127393965)) (lf 918823943845543952)) (node (node (lf 26941189349415) (lf 108856348934152) (lf 26941189349415) (lf 26941189349415)) (node (lf 114363102478478) (lf 111055640756244) (lf 114363102478478) (lf 114363102478478)) (node (lf 16980599003) (lf 909835981346619430) (lf 16980599003) (lf 16980599003)) (lf 878297596123529256))) (node (node (node (lf 774704907479523466) (lf 963882481382768716) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825639465) (lf 134148204118024) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270019068054) (lf 82470754369558) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3506477) (lf 1099005860212703282) (lf 3506477) (lf 3506477))) (node (node (lf 84628054252200188107210772) (lf 7896017195049270280216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564831) (lf 8707908114877520871436) (lf 1564831) (lf 1564831)) (node (lf 1892547) (lf 1125984577425555482) (lf 1892547) (lf 1892547)) (lf 3309923)) (node (node (lf 3020234789) (lf 8657354788) (lf 3020234789) (lf 3020234789)) (node (lf 1486246157188972619) (lf 1062927584633176078) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 111225898279995991730552880) (lf 1062957271447273508) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 810737553325326360)) (node (node (lf 3288719401) (lf 84664945688584) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 134148203528212) (lf 14027448465) (lf 14027448465)) (node (lf 139105000128700) (lf 129749754937382) (lf 139105000128700) (lf 139105000128700)) (lf 837764099630121004))) (node (node (node (lf 6420178585566483398790) (lf 981902377450422358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 32439015923739) (lf 76968632680460) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 909809593067388950) (lf 14564384921) (lf 14564384921)) (node (lf 3408193) (lf 7748542346939895201862) (lf 3408193) (lf 3408193))) (node (node (lf 102815008792731) (lf 9297996768450533867548) (lf 102815008792731) (lf 102815008792731)) (node (lf 1614019) (lf 7305586271203111387150) (lf 1614019) (lf 1614019)) (node (lf 1621357445551554600) (lf 1062934181702942746) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3277173)) (node (node (lf 57728185999369) (lf 111058056986657) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 9224281842053018107918) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007157) (lf 1108000964973576228) (lf 2007157) (lf 2007157)) (lf 783715955829489692)) (node (node (lf 11879653521) (lf 127550328438792) (lf 11879653521) (lf 11879653521)) (node (lf 8929188018558074372242) (lf 127550328553492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3416479) (lf 891820483057057834) (lf 3416479) (lf 3416479)) (lf 954858789453594670))))) (node (node (node (node (node (lf 1204363) (lf 1135002774548742190) (lf 1204363) (lf 1204363)) (node (lf 168228903354419) (lf 137447141048328) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158341) (lf 137447141163028) (lf 64327135158341) (lf 64327135158341)) (node (lf 3211535) (lf 1098986069003108394) (lf 3211535) (lf 3211535))) (node (node (lf 26939175854089) (lf 119857707155546) (lf 26939175854089) (lf 26939175854089)) (node (lf 94905178124558541550600218) (lf 76973196083212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1098960780235522070) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 1044943972583931974) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 7379454321087469649950) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 693632410356760590) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110232232) (lf 9224254827052323602458) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408249)) (node (node (lf 15570698409) (lf 76968632614920) (lf 15570698409) (lf 15570698409)) (node (lf 114912724082829) (lf 1044913186258354190) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675405039931916340) (lf 1108013059601661988) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 918823944650850332))) (node (node (node (lf 13355835527) (lf 927848737836482614) (lf 13355835527) (lf 13355835527)) (node (lf 16376070325) (lf 135247849406472) (lf 16376070325) (lf 16376070325)) (node (lf 1761367) (lf 7231817313704694988822) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 129749754937386) (lf 3293467) (lf 3293467))) (node (node (lf 14161240211) (lf 7600770210677578252312) (lf 14161240211) (lf 14161240211)) (node (lf 8389107741) (lf 1044912086343516172) (lf 8389107741) (lf 8389107741)) (node (lf 137453652033690) (lf 9002956946363166375958) (lf 137453652033690) (lf 137453652033690)) (lf 3359055)) (node (node (lf 103364831715468) (lf 10804690952) (lf 103364831715468) (lf 103364831715468)) (node (lf 118210990497927) (lf 1044913185855143950) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930637) (lf 127550328455204) (lf 68727060930637) (lf 68727060930637)) (lf 3383707)) (node (node (lf 59926403964941) (lf 1044913185854963720) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 84664945688596) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 108856349179942) (lf 66528440393833) (lf 66528440393833)) (lf 900827138461597726))) (node (node (node (lf 1155085) (lf 918844286085726280) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 1062958370958917640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 1098960780235407382) (lf 135804250415315) (lf 135804250415315)) (node (lf 3260711) (lf 108859033698354) (lf 3260711) (lf 3260711))) (node (node (lf 1252047979033116695) (lf 6641611576436974796824) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309023) (lf 1044912086343565324) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 1062934181702828058) (lf 6376054863) (lf 6376054863)) (lf 3375457)) (node (node (lf 855771900802187406) (lf 107756703195156) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128107132035271) (lf 891790796242894862) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135039063399170220) (lf 108856349179940) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 1080953530431176720)) (node (node (lf 61026049810471) (lf 134148203380744) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465225) (lf 134148203511828) (lf 5436465225) (lf 5436465225)) (node (lf 9298289549712696230074) (lf 1126008766681628710) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 918826693899681832))) (node (node (node (lf 1171471) (lf 954876381639639118) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 639588115450806284) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 882787994900447254) (lf 5973401673) (lf 5973401673)) (node (lf 3309875) (lf 7748524331441874059332) (lf 3309875) (lf 3309875))) (node (node (lf 118757994471574) (lf 8043600154838469885976) (lf 118757994471574) (lf 118757994471574)) (node (lf 96718788214909369626001440) (lf 78068144308238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1089999768120737954) (lf 945840589646413850) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3244397)) (node (node (lf 161631296618535) (lf 107760797122596) (lf 161631296618535) (lf 161631296618535)) (node (lf 8043708269824413548682) (lf 8560172033800502018062) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506990739664) (lf 1044943972181000228) (lf 132506990739664) (lf 132506990739664)) (lf 918823944382414872)) (node (node (lf 7583703085) (lf 909811792090447880) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 115454224187412) (lf 14027399313) (lf 14027399313)) (node (lf 16779231422) (lf 1108019656671526950) (lf 16779231422) (lf 16779231422)) (lf 963864889196724268)))) (node (node (node (node (lf 873787397950750854) (lf 918833290969448500) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 31339638579221) (lf 111055640772616) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 1107993268392067092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3408145) (lf 1062958370958917674) (lf 3408145) (lf 3408145))) (node (node (lf 82209907429036952849055752) (lf 138549404860536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451705696443) (lf 693631310845132812) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909905995) (lf 8560172038198548529174) (lf 52232909905995) (lf 52232909905995)) (node (lf 3342663) (lf 1107996566927294538) (lf 3342663) (lf 3342663))) (node (node (lf 8043618171440365453450) (lf 7822320299542938452008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112163609419970) (lf 7305604285601620901902) (lf 112163609419970) (lf 112163609419970)) (node (lf 7315742795) (lf 9224281848650087874586) (lf 7315742795) (lf 7315742795)) (lf 3506553)) (node (node (lf 58827026571307) (lf 945832893064773640) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323589) (lf 1125977980356378638) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554908754100) (lf 1126029657402867748) (lf 138554908754100) (lf 138554908754100)) (lf 981874339434151964))) (node (node (node (lf 2751602697) (lf 1080963977066709046) (lf 2751602697) (lf 2751602697)) (node (lf 31339772698647) (lf 111055640870920) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907539) (lf 693636813369327638) (lf 65427317907539) (lf 65427317907539)) (node (lf 3440925) (lf 891820483057057842) (lf 3440925) (lf 3440925))) (node (node (lf 5704458261) (lf 711652312061558808) (lf 5704458261) (lf 5704458261)) (node (lf 16980091067) (lf 1107962482066227212) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 1107967979624972310) (lf 6241869901) (lf 6241869901)) (lf 3293523)) (node (node (lf 86440483642843358226989070) (lf 8657453064) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8486466154191170060422) (lf 1125977980355772430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408012) (lf 135247849373732) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 756694357259911184)) (node (node (lf 130304007577741) (lf 82464848642056) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929432590) (lf 1107970178647539732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 113643749955258445950812216) (lf 7382384678) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963859941058854942))) (node (node (node (lf 42334217707533) (lf 963880282359513160) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252279746710) (lf 1098989367538040840) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804250415255) (lf 82466727837718) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162411) (lf 111058056986674) (lf 3162411) (lf 3162411))) (node (node (lf 118209782210711) (lf 7600842268271616311320) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325087) (lf 1062926485121548300) (lf 12819325087) (lf 12819325087)) (node (lf 1056861) (lf 882790193923670042) (lf 1056861) (lf 1056861)) (lf 3490145)) (node (node (lf 270361) (lf 127550328414228) (lf 270361) (lf 270361)) (node (lf 1044949476249747652) (lf 1062927584633110542) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1648379043718709294) (lf 129749620244516) (lf 1648379043718709294) (lf 1648379043718709294)) (lf 734173610880778264)) (node (node (lf 104465417232526) (lf 82465922400264) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448785) (lf 3355754516) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792889672658288700) (lf 115456103563302) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981877088682983464))) (node (node (node (lf 43433863667727) (lf 113260637388878) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622761) (lf 7453124193896525578252) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 1044917583901704214) (lf 8120901717) (lf 8120901717)) (node (lf 3424565) (lf 9076689904751377694788) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 7896134288639582126104) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 1098956382188765198) (lf 1564833) (lf 1564833)) (node (lf 1908841) (lf 1107970178647670810) (lf 1908841) (lf 1908841)) (lf 3375473)) (node (node (lf 31338833174565) (lf 108860308766758) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 8560181040999756775438) (lf 1679437) (lf 1679437)) (node (lf 1085497268139327664) (lf 1107994367903711268) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 981874339165716504)) (node (node (lf 11879702701) (lf 2550431752) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 134148203560980) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056889) (lf 111055640870954) (lf 1056889) (lf 1056889)) (lf 1135001675037114412)))) (node (node (node (node (lf 565257) (lf 981883685752750132) (lf 565257) (lf 565257)) (node (lf 64324987412517) (lf 135247849373704) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 1099005860212703252) (lf 134704738771155) (lf 134704738771155)) (node (lf 3522833) (lf 1062960569982205994) (lf 3522833) (lf 3522833))) (node (node (lf 114910844559501) (lf 6198817661073102192664) (lf 114910844559501) (lf 114910844559501)) (node (lf 4094124085) (lf 9224065668171392303116) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 9224254824853300346902) (lf 67626072629275) (lf 67626072629275)) (node (lf 3195211) (lf 1126027458379628648) (lf 3195211) (lf 3195211))) (node (node (lf 85837127537679366701088780) (lf 6862999537914772619308) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834058006599) (lf 693632415322816526) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960491) (lf 1125984577426145306) (lf 7449960491) (lf 7449960491)) (lf 3244411)) (node (node (lf 1342130966965370923) (lf 78066667864072) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1062963875027697860) (lf 82466727706644) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023543) (lf 1126034055449444388) (lf 2023543) (lf 2023543)) (lf 756694358199435294))) (node (node (node (lf 40134926016521) (lf 918836589504331834) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239992635415) (lf 135247849472008) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907527) (lf 82466190950422) (lf 65427317907527) (lf 65427317907527)) (node (lf 3408159) (lf 1062957271447273522) (lf 3408159) (lf 3408159))) (node (node (lf 5704687637) (lf 6715371531134182948888) (lf 5704687637) (lf 5704687637)) (node (lf 12684992669) (lf 1062926485121449996) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 84664945770522) (lf 8389369941) (lf 8389369941)) (lf 3359063)) (node (node (lf 86441664369572614550765582) (lf 78073982910478) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 40136939708425) (lf 909805195020779534) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091597) (lf 111055640805412) (lf 139104396091597) (lf 139104396091597)) (lf 819744752043212816)) (node (node (lf 129754184654988) (lf 2818736136) (lf 129754184654988) (lf 129754184654988)) (node (lf 113813078204559) (lf 3355738132) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727731871803) (lf 107759522054182) (lf 68727731871803) (lf 68727731871803)) (lf 1134996726899245086))) (node (node (node (lf 112710479126669) (lf 1135017068199903304) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655849) (lf 1099005860212703240) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 945838390623125526) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309867) (lf 1098993765584617522) (lf 3309867) (lf 3309867))) (node (node (lf 7896026205551422750854) (lf 783709906099617816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564855) (lf 8707754992490189996044) (lf 1564855) (lf 1564855)) (node (lf 2900074) (lf 84669777625114) (lf 2900074) (lf 2900074)) (lf 3195235)) (node (node (lf 1319065) (lf 891797397272313882) (lf 1319065) (lf 1319065)) (node (lf 50033081294923) (lf 891790796242960398) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856946281) (lf 891820483057057828) (lf 62129856946281) (lf 62129856946281)) (lf 878296495538143256)) (node (node (lf 12752117902) (lf 82470754238472) (lf 12752117902) (lf 12752117902)) (node (lf 14027448525) (lf 115454224154644) (lf 14027448525) (lf 14027448525)) (node (lf 139105067245757) (lf 127550731649062) (lf 139105067245757) (lf 139105067245757)) (lf 783720904101576748))) (node (node (node (lf 113810124972175) (lf 1080980469741125716) (lf 113810124972175) (lf 113810124972175)) (node (lf 1531963) (lf 693631310173995020) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 1125982378402332694) (lf 8120901657) (lf 8120901657)) (node (lf 3506491) (lf 1062957271581818948) (lf 3506491) (lf 3506491))) (node (node (lf 50031738740763) (lf 7379454319987958022172) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 675618012249899022) (lf 1515697) (lf 1515697)) (node (lf 66527500509225) (lf 909811792090644506) (lf 66527500509225) (lf 66527500509225)) (lf 3506545)) (node (node (lf 31338833174537) (lf 945863679390810145) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625469003) (lf 8560199055398266290190) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846348531) (lf 1126010965704917028) (lf 16846348531) (lf 16846348531)) (lf 734173611149213724)) (node (node (lf 11879686313) (lf 108856349065224) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 108856349179924) (lf 120410953392339) (lf 120410953392339)) (node (lf 3252619) (lf 7382384682) (lf 3252619) (lf 3252619)) (lf 900815593925050414)))) (node (node (node (node (lf 303125) (lf 837769597188259894) (lf 303125) (lf 303125)) (node (lf 93091568025198314593337364) (lf 108856349114376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118761551708356) (lf 693636808403271702) (lf 118761551708356) (lf 118761551708356)) (node (lf 3408153) (lf 1098993765584617514) (lf 3408153) (lf 3408153))) (node (node (lf 936845490254913678) (lf 6715326495137909162008) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094074909) (lf 882782497342259212) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 9224263832052555104278) (lf 138003407855771) (lf 138003407855771)) (lf 3342667)) (node (node (lf 103914386186381) (lf 9297996781644673400884) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167328839) (lf 78068681310222) (lf 179226167328839) (lf 179226167328839)) (node (lf 16846266603) (lf 107756703236132) (lf 16846266603) (lf 16846266603)) (lf 3391869)) (node (node (lf 33538124898341) (lf 78068144259080) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963875027648652) (lf 82470754238484) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1684412239320891446) (lf 111055640805414) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 819744752982736926))) (node (node (node (lf 13624254603) (lf 981886984287633466) (lf 13624254603) (lf 13624254603)) (node (lf 65425170161703) (lf 1044942872669356040) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 945838390623109142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522847) (lf 1126007667169984562) (lf 3522847) (lf 3522847))) (node (node (lf 47832447000599) (lf 7822176175558769311768) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 882782497342308364) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 891797393312612378) (lf 8389369885) (lf 8389369885)) (lf 3539287)) (node (node (lf 105014031999119) (lf 10804822036) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527527676485877768) (lf 1098956382188912654) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1135039063399416012) (lf 134148203560996) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 927831143100301328)) (node (node (lf 26941189349391) (lf 111055640625160) (lf 26941189349391) (lf 26941189349391)) (node (lf 114363102445710) (lf 115454224138260) (lf 114363102445710) (lf 114363102445710)) (node (lf 16980598971) (lf 945864778902454310) (lf 16980598971) (lf 16980598971)) (lf 810740302842593320))) (node (node (node (lf 918820095555379338) (lf 981896879892283468) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825639449) (lf 137447141654536) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270018969750) (lf 1098960780235423766) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162419) (lf 1099008059235991602) (lf 3162419) (lf 3162419))) (node (node (lf 84628054252200188107210760) (lf 7527091320773662916632) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516157) (lf 1044912086746726412) (lf 516157) (lf 516157)) (node (lf 1892515) (lf 84665751126042) (lf 1892515) (lf 1892515)) (lf 3342691)) (node (node (lf 3557105701) (lf 3355738145) (lf 3557105701) (lf 3557105701)) (node (lf 120410416455883) (lf 78072707956750) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279994892218925104) (lf 107759522054180) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 819744752580083736)) (node (node (lf 3288719377) (lf 84665214124040) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 135247849373716) (lf 14027432137) (lf 14027432137)) (node (lf 139105000063164) (lf 1126029657402867750) (lf 139105000063164) (lf 139105000063164)) (lf 900814494413422636))) (node (node (node (lf 7600770206283894702214) (lf 1080981569252753494) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 67623924949035) (lf 76969169551372) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368585) (lf 945838390623223830) (lf 14564368585) (lf 14564368585)) (node (lf 3440961) (lf 8560199086184591867974) (lf 3440961) (lf 3440961))) (node (node (lf 120407194837147) (lf 7822338307344378200092) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630403) (lf 7453160223793056235534) (lf 1630403) (lf 1630403)) (node (lf 1621361843598065704) (lf 1098962979258777626) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3211639)) (node (node (lf 89464347826477860678582280) (lf 1098993765584617505) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344827939109294114947084) (lf 945833994456023054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727597867093) (lf 1126015363751493668) (lf 68727597867093) (lf 68727597867093)) (lf 810737553593761820)) (node (node (lf 16174686377) (lf 129749620129800) (lf 16174686377) (lf 16174686377)) (node (lf 8929206032956583854226) (lf 129749620244500) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3449251) (lf 909834881834975274) (lf 3449251) (lf 3449251)) (lf 963865988708352046))))))
set_option maxRecDepth 524288 in
private def p27788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ec46048a18cda07560f781d4801b3c7c018802d00ce3c6c006889f914601a4465866185b63cea006c00d0cc2224e17482228cdf11fc21045fd9212229a086c2fd07b23cbc26a835f08fe0c4a006cf391e363c7c016808702a202140338013002e004400a85fd000e0034499866105de0b34169810d112601ac33783d9112a017c54085ff062522561ec89488cc324cc00a8011002602142fe866100ce250a337c89511b623ac33788e09127224c44f88a10cde22724a1c1f703a924ce00a8011002e004c0428f1b1e7217f433080071e3e02e4018802d00ce242445383d912660bbc4a18a811e86252a4a1c0850bfa001c02f806701723c7c79c8f1b002a004400b80130cc200b40188909114e3c8c499c3d903ee004c00b801112862a0449982fb0556252e0868f2b1e5d250e1ec81f700be250c086894986be0ef24a1c36f0332004c00b82770556250c76782fb12920e2c4a5490980da01ac48445fd9e6217f27a1c2cb14fe232411b8a7a9e573cac2ffc47f09a917f679c8f1f0026004400a85ff010a04242fe82ab03ee24fc17d4f4187be0c94467c35f0775229e4538069119d19f633e82e69d5b135c75681929e7f155c2a84f3d8182238279dc1f103a93ce60618013002a2e92797c3d91e5e1352464c89f00d2232279bc3fb07fa15ec2544f3585fa0c42799c2f705d6073a798c2ed03053c7e16e8f1e9e5f0d0c1dd4f2b86020d7c02f831315010c9617f8325001d19be12a866e9e3f054c05c806702911c2615982228d9f08dc5ef466d807a0172330c0070bf9196e30286d28bff00f453c45fd80ba29e2207c6610c310be62ff8708822f045c120c4d10c5a1c8436441ad895a09020a0c7210cb5030e05c8031005a00bc03380ef0256030c0d682eb05e20be40a08f1f0246224a120c4c1081d087615f821c844317bc110866d0bfa19f438382e7048216ba359c15500b60492207c46507de134420786c90e421aca301c6030d9e13420d6c12b005a03bc0618f1b1e56224c0aa81ad0566048a015c325005506b600a8011002e004c0448087005a00c4077812b01863c6c79588a3112622743528295056e0aec44c88b1035a229479788a90b0a16545e34f2f86162ee2352c15502451976231847b08fe22ac45788a904c2160c25b8412835b12ec29681ad0702197436886a49e5b0d7c2524f2b81de02e4033814382a6050a6bbcd7f092635da10ec29704aa0814173821d0cda1c8433e44138bde104c35985fd0d921c1c26884390b5d3ca61408dea9e3f0be405c8f1e9e4f147c2a240e581720392792c1f7056206ca78dc0b91e3519be14f866e9e470bb41748f21836a0e545dc4f1f84e63c5a78ec2b1044919be10282bf0cde0872061c0c3002600545d94f1b82ae03920a0c15302813c6628f84e69e2f241c78ac48301cd2416482827311413c4e165828c92132424075889a8d531aa430c46558dda19524a1c94305f53b3e28e83591d9e065271bc511032903ae0ab848301d525160ab80ea8dcb0bf427346b78d321aaa304c0730c8a1c04304461b8e4e19ca1bec35706f917de30485f70c8a059a194c2ff0651133e390862c82cb0b9c37986f50d01030e0b2812b005a00bc2678237018517e62f685f10a61133e0098be08187030c30d85f90c8e05a213cc7010e2d064617e83450651059601781c5099e059413c81908c9f1c9c35b45f38e4e1a9a117c7130dc90596017802d025607140b282370026004453f864f01ea133c017802d025607140b2823d045e08dc04385f28ca3071432881928be7004c00881510be6047431685fd0cfa251417345f38226021400b8015097a12fc2f98e371a9214740c98ecf06b538de01f805f07160e3471b464f899e00bc0e281918ca206422f9c5110326193c2f986e50a69133e017802d025607140b2823d045e08dc04381510026004415184cf023a18b42fe867d05ce004c4a244cf825600b401781c502ca08bc11e82a3002a00440a88087099e0b9c33e85fd0cb606b42888f119dea059a787c6d709ad19be336866f0bfa17fc33e862f05ce133c08e416582ca030c786c6470dda186a346c6c50d1919660e281968bf717ec32c4f0b8a3a0d7476781969e1317ec3254f078c960c7c347c5fb0d1d181e38a86068beb17d40b54f05863e0fd4344c6890d531c5435446998e021a62781c30107160c4a780c2091de20fca77fc6c50d5d3bee77d84d69dfb135c1f98efb8db61ab637686ac9df30d142814ef784fa3b6277ac4d70c861c5436b4ef387ea082c778c6af0d8a199a777c1cd02d5198638a86609ddb05cc0b44eeb84723b6626b8ed9041517d632185f50cc2082a774cea50cc13b9e36d84d69dcb3b84771ced909ad3b8610b82089dbf3aac34c4edd84323b6e26b82091db31b6c76bc6ed0cc93b5601d80809da70dbc7654ec980763b22763cec706b93b4626b83a50dba3b341ae4ecf8cae3b36362869c9d973b1c1ad46518ca217d432181669d93009c0074ea9838e3aa47504e9d8a2e3a72763ceb10d313b1618f8ec39d6e1a5a760c27d04153afe012800e9d7b00ec0074ebb89ae0c7c75cc6d71d6f1c543444eb589ae3ab40cb4eb38e02194a758c5f71d5f1b6426b4e9d9d3a135c756c6531d571c0436c4ea982d63a9e3288ea58e2a190a751c3a5063d3a860e38e9f8a2e065a74ec1c7032d) (q (ReplayFast.packedGroup 6 0x169c2cd4691885e10c4214859909fe13ec1e8833d0d221c9c3538673075e0a14482c49306b923f6776816902e228c247dc333063523e633d82e691ef08e40af48f585ce1a1c34246658416065c32ac6550cc9186611c815f0c3235e2479c13900fd23c6013802a8c33135c36b87150c8608e47758619031a05aa30cceeb04fa09dc11c84d70db21c0432986dd0d8a1abc34e86d70e2a18640af8193037607145958cc911e2121c36d8c45086a03141f880af178923c61fa835d086a0e844678c4491df30f465f86db814604e4081415f89ae1b5c36d87150dda190c332816902be081a467c041119d1bae26b8eab0dd5075e0e681cb1b39074e0e982ed03ad154e289855291db10cc75d460b8d8a182a2cfc5a70b3d1c0e37687028e331bb438c48eb83460652474c5151da1239e2858ee691cb0c7c2a8868b11c71c0437548e18a261c5a46fc519092e0d7238bc5bb1d621c5a46ec5130e021bac2a948db883e163246cc0a31d7d235e77d83f491ab3bd40b448d389be003a468c2371db1233e012813901051ba638a86e8919b3c1c0b546df8dbe135a26ec4dd061d232e0e28eac919300d40f2804b112d157e2f881eb09ea157a1a8c3e90402027a1a7c34f09a60d42463c3d7119d23161ef84d48abb17c42ae48c382ae032c0a448c187ce027245ec58b0bb9049e0aa812691770a9c2e848b9819a09b407448b788f60f6426a48b582960f1403786f589a21bd409b48b388d602f406e48b1829a0a8c025811c85eb0bd417983e300ae02822e9c5ed096e16142e948af842e086c5fb461389a2184c06e48ad807e0d9a074c47d01d1039607281688d2b13ac77c418184ca060230bc6170d0e1a5201ec0a7007922ae37b86158da21852454c1ed07aa022a1bec4af06f9229e0a7826708ee03743a985b2914b12fc15385d3023218fe39186338da218ca302c6050c7d228e2798265114305942af489f850606522ffc46f029a099c05580e10bfe046244ec2a7097e173c0d685ae9137028c01ec03d001d188638586208cff19fc173402d805a0b9a44cc4e90a05225e0a780e1011e2256310870b0c210906120811a8ea71c3c311c6d10c451c7e06689448443160411046f58c6a1b1a309c6210e161b2a300c6010c251bce37786358e4e18d2349c7150dfd1a3e1408ed88cc30fc477882068c9b140c0c2464b9d72135a316c6d509ad189626b8edf06b117fe31687210c3d104e30086f286cb1bd434943318c0a1932190c045001d0bbe0f683d50abd088615085d2843b0a9c25f85b30ba606b6383812d8e421c7a091c6050c49045e13f8ef28207010408841019d661aaa075cef502d50396325868f0639030e11b85f48113114c0154087814e0104007405383ee060a018c03105360a6447d403191f20a9447e402f85ce16c4016c2f90cfd00ae17f8330801b00c4016802f010e02240a880670026005c00a80c31e3e00340aa802b04a60394075889711721d4403588bd025a0f642ff88bf1136118c23d88c1118a03040d688b7118609a445a8583082612d402988ba81d7019c799826b01ca019c07588c9114e040403480c111960c84469410181ca03ac453826b119209bc178825302a2228c44e88af0bde08744828101115211bc2c18221053a226444d847b115606b420988ad096a041447b410181d617fc45340e582aa02e4139826d0202039448580c1122211f4073410184e6055405c8f1681cb055408b402b801a3c7c018802d005e02240a8808500ce004c00b812301ca225c45c806900d622cc45e866105661d4c3a88155017204b42ff88bf113611ec46080c1035a22dc46182d302020bec0f782ef020600ac00742ef82aa0bbc092836506be01822ffc3d902aa17fa330c8b511720f640968661117e226c231847b118223140d682610b06230c20984b5129222ea330c8b908fe226c45c465d807a0182091c00d1e3e00c4016806701ca048c44f45fd85661a92091c00d0e1217f2080c2b302aa040409145fd802a005c0098089010e00b40188f1f001a0394061815100ce197403585fd1162118c23d847f114a231c33081f102aa225447288f511e609542f78583043a088447682951141225606088e911c617bc1308583035a104c47384b5112a237a463c8ef0cc23cf2458c8b1113607c40aa866111c20b6c47885ef043a23ac15682fa9163236c19088a591ba030446c866185a63cea2fec06902aa02e40a880670bfa1d6446383d91136118c23d847f11a6235c46885ef04c2160c0d6841311aa12d4466805386be3cbc1cc80531e82040465e432187b20c841df465d802e004c044802d00623c7c00680e500ce198444e874f02aa02e40a880670bfa226c231847b08fe197445588af115222c42f782610b0606b415d8413115a048c25a810102063d0445248f78d66229244dc3d90cdb055426a40e582aa0392177cf37094904b62f788c4822f02e478a400d801a030c0098017002200545d28a79010a00f4336805f05ee0bc479040eb80da01ac44d400d9e3e030c05c8031005a00bc04481510026004400680eb1172241c47b8945025a118c240890f122612e42f7811681d7003478f80c3017200b4017808500ce004c008801501d6225c034806b11660bbc53c48a1859a0bea177c015002602e40758897117a2e941ec88a105de0b4c45b80c109aa) (ReplayFast.packedGroup 6 0x75c6958eb1091e34843258ea2891f009c0148b1b186a27bc1d581cb1e1e181c006807083af068c2478f0f1d5e3adc759819303ae1b5c37341d7886210d46e181d718a6009459a448f804e1b4475780151d6626740e5819282fb1374695817d1a4210c41d28f0f09ae3adc766840f06310dc61eb815482fb137469585ab062a0c1426b817d1a4e13ac45d417d9a56135c766848f1dfe3abc3538eb31e1e1ba434e895d12b2155c27d861906e20cf40ce81a506b20d6c1d1848902f9123e24783a906b918662d484f908da0fc22d5c31512ba25641828427085210d42178c350a62349c78784d71d5e1a743748ecd1d661a9c19e83768a6313ac4b7433d8aae0dc427d819d034a0cf21bbc35906b60e841d5848709262c6c3768cb6867b0ddc19e44fb8392153a1b8c557032a064c29885330582070425d829b067b0dc40bec21f0d0e16ac1b284f909f605f419e44dd89ba3c3c75b86e70c321b5e75186d68c3310c436b44dd89ba1364762861886330e9418c44dd89ba186245dc345065a0e8445d461983463abc75981930d4e135c76686e70c321bf61ac854b0a65186626b8eff11b113760d182fd086210a421a842f1d9e136c26f84d71d5e189c7668eb30d4e064c30c84dd1b86314c0eb8b350db21bf46d344dd83463abc75981950d4e3c3c34e84dd0dcd18660d1861889bb13ac0d1842f085216d41b7837706e200542fc8a111256155c34184dd0a6204b4199829b0b9e169c27c4ecf88621b5c762c435084e068c01586e70742135c7578ecd1d660d740ca8193090e124c13b81cb1d8a3b3c36d8015139d3b3e00a89dc9d8b00544ce4ec3804e00a457945f3891217cc0b548a78052229a1d7c431085210d421783af004e00a457d4ebf838a3ae6121816a9d6310c421a8d21005230d2755c2390cc936764b3896311f1334626b8ecd06ba124c6684d038c7a0b9a668cf0f09ae181c7528ecd00e605ac1ae82c70472090c247828502662fde31e867692eb07140b5417786ee0dc42f9816b02d2070c0bb821e8be708fc118821e875f2d8c4ba8c8b0d0217cc1d7835d090e124c36d8d0297a700544d1496f868a0cba4b0c35707e9257e1b9862492973cd44a4c47909a9250e13b86da91773b3477f835906de22ec18649339222244e4f780171a3d2446011890f802a282a485c217040d242619984031e69241e0108ba48c331864243835a8c33065429a82770c3123f61b78403062523661b788bb0625161e2d385868dc31b8426b48c9874e3b141ac48c18d120fc245dc40307e10a2e144828a9173086410348b587c6027a145c28b05f522ce15d8126915b1c1c09685ce91532f140098a00914f273400b8c3a914b3514451c021176d2276203840b1771226e6b08409178d1c9e6ab802117751c8636a835d0e2b109c389c3a100551ade249832d065e0e84213835d0d6e1b52385c4930daa1adc32947018572178237fc40b0432198237eccd112de124c13e835b06ba03ec0cb83770df70b2445a46ed919e1b6c0dd8277032d1b9e3688d2a8dc33bfc1f846dd9d860d6236cc04111b1103e1ac8333016f0dbc0aa40af816e02bc103840f01891b4e17f86d28daf007c5e946d589260fd2369c02911351b4600f8bda8d9b07ac45146cb87a62322364c5ed113908762f6821c8bff12e42ff46c7829a2292362c5ef114d1b0e0a788b28d7b17b445d42218bde08822d9c5ef0b6516c62f785b08b5b17bc2d6411b829a046a08cc14d023104760a6811c8b5f17bc2d745cd8bda1732047c151011d022e0a8808a81c3053c07040dd829e037206fc14f01bd173e2f685ce8b9717b42e545d18bda17422adc5f10ab519e636886bc8c7b1b4431e46698cf219a2314c6790c51189e36286268d771c2c35d46b58e161ad2338c70b0ce11b0639086c28d471c8435146758e4219d2359c7270d811abe37686fc8d4f1c04373469d8e2a1b82348c7130df5135e36e84d689a31b4c26846878d9a1342342c6cb09a11a0e36484d08d031b1c26842e78d060b9a33dc68105cd19ce17e8ebc8263052c0984133829604ca09ac14b026904be0a5812e811b05440464137829604da2afc3d10abd055e0ac88c081d3055c074466b860222b22e9c2a10ba5196e0a888a885df17c4177408980520222187c26f00a502860ac80a08137056404d409982b2026204fc159013d055617e830e813b056404e412182aa0482092c15502490da618083688293054c0a4414582a60512189c2fd06250ff618183fc87f70c0c1fd43f986060fe2329c51d06b50c3617e830c865f0bfc197432b85fe0caa196c2ff06590ffe18183fe88030c0c200436d86020db2076c15701d9039e0ab80e686cf0c041b3436b86020daa0a3c153028d0d460ac83508c87055c45c4641856e1aca30cc5c90b8d087e17384d10cb61a120b0c161043e352400f8bf8843f23dc6ba41618c3205846a7801f17fd05860b08d4b003e2fea0b0c161043e068c756421f92be258426b86dd0db21b14380869d0d5e194c0c98197033a0694075823f04620b9c33d86850e4e1a1c33986d3050a124c1fa83f306b610bc21484b506e213420b0c1c3038a35440d184d70dae1b7436c86d50e2a1b1438087130c861b8437f869d0d5e194c320819511fa08c40b181610046007c00a8bfd052e1a441fa8493050a19cc393866b043e))) (q (q (ReplayFast.packedGroup 6 0x182e0a280828c0f15cc2c585c68be7282400b8da48b5308e4103455987c215ba2a7c40717b914d624089448a6307ec2b544fd8e06191a27ccccf00422e9a214cb6b00422bb21bbc43106390d761ed832c82c326a40098aec816f02dc00188a70852058475784d71e1e3acc34c88e30d1a3a941bb835d09fa064c1d483ab09f22c8c0128d211d7230f227cc4f91d723b0a27ec1c70396348427cc02716350dde69281c711750cf62f9869e816f0ddc2148eaf0d3202dc453833d06b20e94393433d88520ddc26b868d1d5e1a6405b88ef114e0dcc19e835d1aad0ea61ac852b0aa10dde2148ee71dae3c3c7528eaf11c61a6475980b711de229c29285970752064c0cb81a704ee13e41ac8653074a0eac2438b23154234841bb80a7014a1bb429a43778ce6138c1bb44f98a5615441d28d2102d608e46a343a98852135c3468eaf0d3202dc47788a7038e348427e835c867b029c05286d6816f23bc45384291d5e3c3c34c8ea50d2602dc19e8653090e0ea4489860b0466109c22985a1048608e461c43a9838e244a19ec0b708523c3c7528eaf11c63acc4778303114e0dcc68f89650a62071c0c9852b0aa20e841d483ab067a356c27586d51d7230ea19ec37312c6259c1bc8f0f0d3a0c5419e85a909f20ccc19684df0dcd02de2148f0f1d4a3abc34c88a7016e153c1ac860707421564693816b047235322a7c4291d5e3acc05b819311c614ac2a7460b814e029475c8534816f10a475786a70d3223bc2bd88a70376071c0e58b1b12b613f405b83590ca61bf41d08487034e0ffc54c84151daa024c26a40b792b60de454c86730c1602dc20a870a881f3abc26b8699081d23be45381611a4a229c0b08429038e3c3c75288ba91b313ac19648bb82d608e46a543778af60ffc2e3841906ee17821aec3a506ba121c11984271d45229e2148eaf03463acc0c981c7085d1c2e1a084d48ddf3abc34c83a509ae103e346840e8dab114c044832f07b21b52376ccbf1a8e08ec76046e7953e3af459046d7997a30ec27d8d448dab0cbc1a484d48da31b4400b801317711b464fa802113651a1e2bd83fd088a1352316c2d70bd518662cd8d588c1715ec00585f99e6a0c4c1fe825188f62312127c25105d6093a207c40f0635166e00b89fa8a63029c0528cbd187614c46a24535983e30e411c8ef68a63090c77b44fd814e029427e8cb68a5f08ec76c44fd986a347427dc23b1ded10a621488a889bb280c0098bc6891f27bc0098bb2891308e44e8442f802a007c4da4429802a007c4e24405803e2e7a1d7c01f132d0e8e1a2815486ef0ba42f5422f845e18b211fc419062508ce2bd84008463005c4cd41d7812201720e1cbbb002627da0d2c3db0ad506762ab84fc82fb008c00f8c0882ef182c32b41758476242a0b0c17502c205dc0be85b50386071c30381d70e163c3c75786e90d263acc0c98197033a06942a785f10b4208e411f8231050a186c6ce88f9004224f20ebc435084e071c26b8eaf0c323b3475988a706b60d640cb848709260e841d58277005613ac298417582ee05840be81c309f60dcc4b18967038e10a4217817513e9070e6af8021178905f60bb81610b6a068c78784d71d5e1a4c7668eb30d4e064c0ca85f9038e070c0de817d06b614d4249829b03ae168411c8231050a186c011897911f1075e0bb84d71d9a05f41ac8eaf0d4e068c29983c906b612241d08eb3032a09dc0c981c7038a17e40b083ed084e10c401183af1cda075c275802a82fb068c0bb8eaf1d66064c0e3801502c20dcc521417782c216d40bb8d2b12b2257468f837312be3c3c26b8eaf07520e8c3498ecd1dfe3acc353837706b630d4244843507e2101420386850c060be4391817d0aae16842cd82330b6505f6299852f034a173a0bbc161034605dc26b8eaf1d9a3acc35381930dfa0dcc4874177804636da0b0c17d09ba0584247817709f618660e38f0f09ae3a947668359074a3ae430c4177891e071c218843502ee186626b8eaf1d9a3acc1ac835b032e0eac243849304ee23bc59146078aae3c3c374854e82ef10c44b58969085e10a40e389f702eb3c3c7578f111d4a3acc0ba8193034a05da19ecf0f1d5e1a743748eb30d4e0cf22f9c5fb032516ae1a0832c891f123c0e38f0f09ae3abc37486931d9a3bfc75986d5032e09dc27d835906b60e841d584870a9e155c2d082431d8614c42acc4eb068a0cb2298ccc518821b6c59344fb838e3abc759819309ae3bfc78786e90a5625842a8448f8b6a10d421381c71e1e135c7578ea50dd23b347598193032e06740d2848f09d60d1429883291d860e84668448f885e10a42a785f10aae1564295896d0be60d6a0b0c4dd02c235ac21884d71dfe0fd42188f0f1d6e0c7c1d38b2b09ae3bfc36a8cc907423abc7598693090e1bb462282430b41058626e83ed1e1e3a940b0802700522cac75f8c4482c3135c766848f02c113761f685b503463c3c26b8eaf1d6e1a4c77f8eb30d4e064c0ca81c7038606f426e801509f6075c36a84ef14920c7418f8333078e02dc29985350aba0a6c377861b050a08e42d044fb8346005426e8eaf1d66064c0e38431149113760d18eaf1d66064c0e381c509ba009c00a89a889bb135c76683ed03ae123e2758345065a0e8405b835883af068c7578eb30326071c0b0c52506aa16d40b0417d82fa) (ReplayFast.packedGroup 6 0x6527e3cb9101462e920b4c23702d13f1619a89fc999331140518cc89f8735340bc8d1c8a1b143428585131b1d14366c5850d1b293f06140850d1dc91c6e334871a937f007c00a89be9f7f004c5c849c1803e27024fdc01313f53eee00a80231f753ef600a8fbb803e26ea5e9c015135d2c8616c81448dc3102c370431d88660c72118c23117a62c827dcc479083d3ede229832e9f6b00fc7d384d507620da27d9c1fb0402018245ac05d116a018a7d8c2b103693ebe23c84249f5b0aa41124fab8a2e1b7a7d4c2cb05f53e9e1c384d49f4b0ab43524fa384fa3b927cfcf9f16f6145c5a44fa184fa08227cfc5150a3a2d427cecf5b09a93e6e2698424961f2c4458b83a5161d2be657c8af704fa2bc27ccc42507f93e5e1d28b789f2b142c26b4b6183e6027a574cae915de08545b04f9385560192780c2db0bd106c60d881af05f52ba610b821b15d11aa6249827d1e01031635480c49f17071c5a54b8180520d24226832e8b3f05cc121816909fa167a575caeb1f162e02575c40715d53d4624d8f151ea20db2103c217040d3e4624885191df92bae2068aea8463008c1184f8b880e10245774971829e25c218cc51506311bae28586ea91430544450402f829e00ba0cec50b0339090625e82408d9b17bc3664f83857e3e0a667c14f199d1b7601f86dc86230bf41884ef7852e3bda78fc3411e3d0ea628783a88d9711d43654f7b87ae3e2a7bac1ed1ee915760f0855c9df7097c77d4ef3854a3bca363c5ed0d8d0df61e2837c9e9f11dc7bd4189897e3d3a0c3c18905ee061a7a2c4771e8933460528cd09de309b47784f158a463c5235ec4bf0d79054e02181529f1f0b742f34f8d85ba052227fc3e909fd3cde1688f3691830ddc21888c09f170f640aa4f89875a07344664f8785da0bdc1254f7587aa022c4558f749f0b11cc27885b09f070a5c12a867a8abb152c2ae4b7796de2e1c1d28b769f030bdc7bfc2f304453df61c1815507b20da27bdc2670b6122860f683d511413de601f836a8d47145c3514f778af211442004f7583da156a7b9c63f02353dc6290803f071a0daa315c6b30c553ab6756808e9edf12c42db84989d97124476546e388621b8a017c26708ee00ba7b6c8ad0b653dae34286bb087d333e2f7826708ee333c2d84f698c0219ea4b8c0bb04b2340c09b4727838e1c9a36ec38b12f20dac727810d02a90c661d28f3506260ccc1b786dd063122767a084d4837306e45c8489b913a226a1a9cf6106a524c624080ec925725c44988173125525c60b8817b12e13d9e0e585170aa13d96237857f0b5d3d8e0fc80a08837106c26a48eb8a2223aa7b0c32f07b200aa7afc2b104453d7615c81ef03653d6e1b583d706d93d6628f85730baa171a7abc3db0ad93d560db87e09ea7145c26b43119e6a0f7c1884f5187ae15ec119894907fd1b9627486e497ef0b0c1438bf7026923ee47d81548dff074403e422f8a1608ba0acc433046e1bfa0a9c15902a6009c1db807e9e9f0a9c2e74f3987ba3ce27a6c0410272028c093810883732b940958ba4836f06dc17981b89177145445d4f4b83da0f542ae4f4985b217aa44ac26708ee037c44a808c9e8f01a416481369e8b099c2d74f43892a0fca7a0c47f08f20cba79fc2d71e7b168c2f548bd856a22f2727c043076e0da2723c43307e10d4e1a9832e96af2d5c72383ab075a3902723ce4f074e391a79dc2dd028d2d662c08c8696af2d7c5ab83a516b13ce60f9807901393cde2e285e69e630b6c2f54f2b85ae179a188c4d508f611e418846298c521a7a722c3e50ad938d672283371c693c8e1eb83bc9e43126c1194f1f8686135278dc3db03ea15b278bc3e50acd258e28d89629e2b126c1b54f11856e1a92784c0a508aa15e41fe4efb815211ac06e4ef7857e095433e4ef3897e0144296811b0c7e1742778c0c912893bb613085810b5d3b8e16b85a30bcd3b7e15c853d0bbd13fe10080a086b305e427f835902d13b6e23d848301a93b461a685089d9f137c2824ec5872a0552761c06300be07e404f429398fe101c63c429184fe0a0c5d4422985220ba4149422784520bc41134ec184fe3b6a75fc3b706d93af63ea87d10a521ee234ec40b1df90676787869d033902de28780b69d630fdc2524eaf8236196c756c6010c613aae13384770b623a8e2ae8da588261c326cec17902cd081e11b820691e7010447946eb8dd63cfa690c27f1d69334622984008c2f185c19f4ccf85f21a12662cef51ddd05de022849d06d501ce0cb817700e5265e01f800e92f300fc1c5836892df00d444b4241829a0a8c028824092d704cc30284d08dc708e446646658a3a199219ec51d06790d6678486e2867b0cf41ac496991820c7a312c3750c49259e096868292cb0bbc455865a92c709fc76c4961838e05aa2cec59d0e063b9a4afcee3040d256e1af84a2927b0c1401186d08d47071c75643818d460e02489c521007e0e341b4470b8a2e1c2a299c3431e6908be2ab822f0a650ea61d581cb0751243e2bd849f014e0ffa485c3330a0d0ea67578eb30d32238c1d448ef83e6028245dc3a506b1229e0108b928e4f09f4755470b838e3c4237ec12d0cf90ea61d481928dcf1b9c71c46ed859e0a32373c02118011b5e600801314651b5624f80a704651a9e154828c8d2708ec105403d860600f2043c303010d)) (q (ReplayFast.packedGroup 6 0x1d643628804904f2094413800e9e0f0c441fe41679e0e059a424c8471092139a493c92720a53e764938f9c8bf3249c2fc4949924e2522661c92719852276493889ca00f249c8034653924e194a7dac9271f693d464938f509f4f249c7d341b1924e06c220dc92708351b7649386dc84a3249c1284311924e0c4278fc9271e3d252e493894a8d0f249c343428b924e0a2a462c927118922de49388b6821b249c0864f2f924e3cba26ac92709a90bee49382faa0ef0d041c18154a0eb07ec722507380b23d8a838c92709da107c2288f6109a941be069906d84da03b20c8c4eb03210c8e19181549fb7114436a4fd79fb63f5a835c3890a4214fa834c5210a89419e0e287d692eb15dc2d249058a2a241249fc5d50b1d24a64ba8658924f24fc493801f125124fe00a8013127d17de1c4815480e317dc0384ea7868a3cd24bacea712e90cf60e383a5067941960218082a0b711f424083fc9f5307f40504dd5966e2cf41d28b349ba30a0c6e6c27f197537260a382e90d4936e617588929aef0b5406a814292ff09c44a2497b82aa107a30bc473006e13dc30b808c86430c04190468386ae12bc34186c109310cfe18b833e8eb71d8c3abc7570eb6003a0bfc17f06630cc4388475b8eaa06343ac47578eae06343ad47638ec21d8c0074977856e06ca4b9c3e3073125b60fc81b28f4f1e943d3800e8f471e843d1800e92a3015c092494f92da253c10a8972835b06b42d9494d87d2416a4a3c94712ee2534206897e928f25444a3840b12f52546203840912a135c615981268e3f09b438f4cd5859204d2661c2691f51330666a8ccb198612446604cd59aee125c24a8d70913b22741df4cd399a6375466a84971b91334e6dc84950922334a6dccdcd19b936ce1af84a897af335c0958c5c8a6314ec298454f8a9e36cc6dc840b17a1153e6e8854f17ad374620684091ba11176230845d08f60cb2831c581043941861f4856ca0bf1664624505d85e61a9282dc201013917e62ba80030bf141662ba83fea0af03b4068505585721772829c4791f3941462948860a09f1424826c503209707fc0c14fd38b1e16941598fd2a0930aa4111504784d6060a822c4df04de1422821c80d10220c5c40a4d1b9a36007c5e65041856a089281fc1a90fbd402e1c581549b3738140e68d9a9b9f07140e58dcea007200c3eb8529100d3fb62038fec9bef07140e68df693db09fc4f64971858e25c237dc4cb0df522862f888a09faf400c8054d619fae35827a8c5231ea10c461888312913f146c44f50038a1e400a2aec3c90ab93f560228fd4997f011465f4b8189d62e02469c301004e010c46940eb838e145c075503d84e20892810c24f0fe53b2617f8ec892170aac14648d391a6242a332c27d0cc9242e1db8027204123c61db88f08aa315444854f278baa3c9a485ceb71d4a0c6c4858166a07709f474e5001838e2f127eac523200132fe2918fd48c37186c1434c3d997e028c61e503988f2169281bc50903fe15aa81ac021180d3aa60108be08e3300845f645b99dae1c641048ea90b711c862498e1a8d63175429f469f89261ac434f8720a06700845ca471b8e3616ea389c7130aa5242e0b6890aa0630b742f5501d8a2e40722a8c5550aa13fe613e8ff88e4f145c3934ff984723fe2805d00b1c2d377e6ef85131bb9386670d85131c3138a61408e28a05f072c0cb4ff5846e3fd2816c4ed1fe53fd613f8ff4a05709fc78550298c9e110a6e6c4931b99328e81485190a26328a814cca50a2a32c2813c5170a3a328a812c1f91f61336e11d8cda8cf319e4221502385021a4a810c32d02a600aa80fc58d056a088a80ecf0f1d4a071c75c501b84fe281a80ccf5307e9405e291836ca02b312c0518cca82a7054c1288e4e86b7125c1ad5013883e1642808c27f19b93fce7f985a4a01f0b442f54fb58a463ed266dcc31046e336a754c5c91d51403613e82811a853aa610685928d2309f411b8ea88cbf08646b645878cbe1a442c3500b8a2e3a32039c12b04fa072c28b8072a01308644af5007872613520c9c1a303253fb62068be69fb7143c7f641958a220652329c3b509a918a62508f7081f7194c31480fa84173f6c105500585da06d2801c5150a3a389a800c4a106d53d4e77f8f529fff12942e34ea184fa3a827f6c5111fd93ff616981ce9ff73bd4777c2371ddd3fe60e285f49fef0a047084ff5838e17d20cac1a303293fce16b85e89fe3008c7184fef803e2e6260fcfef014e029460f4fef9986028c61f4c3b9876028c65e4fa38a3a3e8a7f6c50b1c313fae2638f6a8d6b3d3c3a980de88231ad4208431d8d1a0c727f4c0231fc13f9e00e8a8e9cbf006c72f4fe5953e006c7f24e5f803e2a02723c21b1cbd1a2618e86891c8d3f9600c8bb89fc72b540108a8495372a6c00c8bb49fc300740108a78840f10241034fdf82461c927eec21515111be60bf83310df13ba610b821517dd081e2038bee82d3081c774816893c7278c65e4fdb81f6189c3334fa184323e827ecc0231a95030e0e280c29ac3303400f8d609faf008c0108bc69fab12841b64fd384d2088a7e8c0231f9f007c5fa4fcd8042356a705c41707f123961d688e49a0f382c683827d1c7d39de7e68e030a2e39da7e6c50b0a2238120b4c17302d1278e00a89e29f972ee400a89ba9f9314447d1419584fa) (ReplayFast.packedGroup 6 0x124428e827f07e61aac13c85ba9cb7058c3f84de1a1fa444439446cf84761b3a51bd117220127664ec81731d2a085c72d49d99bc2085c6d74489946e12244ec513983d6078c3f5513789c600241b6886b22162d5a3adc00b000a00243ad4a37a22e090c51b5135904a058c3fd50dfa1be1d7a899c29705422112379c6f3026d44c601c90fd0fee0fa42a58852a25f1da401c884aa25b2c6c7728b3ea257375c0bd8d2aa253282450a821713dd449e5008a33042e2972892c28d051e171407785b51c061f3a891cc7b086231fa647c3370672323a890c3dd07b2447e397911d806a1f1288dc7c70fa21cbc00484e300c21ee42a1804f0a56264a88cc21513f9445e11d8237142d445688a89d49b0f361c52c9115939a05cc4e74d879f86361c61a8c5982f631626c3c1711b0d444e42583e70e7d361e0bc82391b0d3f0e7e1817102f636aa888c0370ec9443e5d98179178144361b7800909c606640ad804f0a5a01842a28aa8a21720b440b8205107d44260b989f8a20f28ac19a8a2ca20b05cc50583351419440e0b989b49f8b27dc7e289f4a20343dc4f94a29850209f451450ff8f921f1418b87cca1fb00cc01c873aa1f343e471a90f6a1f711c423a884c9433346c13f8a189c6b38d419c833b1c5d43e64f98d470672353287bca0902e628c280dc9f1203627ca87ac0f1184943ce3dd815b0fad43c61f184d4a1df08dc11c8ba2a1db1f0401c8820a1d71f8c18b87e6817f02fc41580bb0f5d02fe05e80bf0f3d326e6458c9b0676274a4d7c171135d43a63c2878d062e1e22873c0b101521e2a604c93d181143961f384d4a1c70bac0e850e198a631842188c56a1bf1d440b18758a1bb1f5c02a877ca1b717c40f588f8a1b3160c13085aea1af354c00a8a36949f002c0048229059a293a86ac2370fe5434e2e88c48a193139400590c8a1a3001426f832f089a194a867cf811b720742866c26d05ae0932865c4790892243c0a24e0990560c5c4104a279c12005c51350c988fe11ec1fe50c7872a0c4a5f8cd41003e2fc207dc49304fa03ea2e8c023192914062808186879f0f3c25d808b0ba204b430750c5838a071c7ba50c3830e1efa860c0b501621d3285fc00909c60e1c1b483dd00bd429685287d8a17b223c43d85831039407e272822704e2407a85dc00b000a002441f80f30f4542e626f83df07c2140a85bc93d177141360c384df090609cc826505f8016001406a887910e61dac41480bf20bd42d61a790b1216a27d44fb8335216542d685881791a3e0cec859c85509e6214a858c7d10fa613c43e250af8ee61d943a884f713fa00dc39450ad89ca3ec40da82f10572060c3a588570b1e20743ea8037138d3636437831710a935de6bb81469a9f353c6c68219178542ae7c782dd08aa0512663ccc7151d42865e181a714f137466e890a09137226c6ac8d7b081a2efa850cd55201a332a5d8c009036e0aac850463f803e2ec208cc63f023142a616885e8a14f14940d483791ea9428e24b90a2a14b1f9405a877aa1470a0c41f50a180be07e40da4fed9bf2086c5f04e019fda38042058be29c0f01445644207840e381a5d6cbad042a33fa84fc6570c4e03e2571c0090626018c56a8ae3081a2a1210ec47104ce15fc10e509d83ee426e15581b29cbb14ec0db4e479c8e085410d8e5c9c8f305c10b8bfc983309cc0c1422188e606b2070c0b101c106b613082210b0206b229cc2b90a7207ec0da4bff97fe08547234bff97fe085c60c4c1d980e085c60e509983a21fc284bc1ef03a142567fe8800a127085c4054fab841219a47d550918faa14a43e84cc7808e331c84381a719711c863908e2099cf33942488ce695a718fc0c44abf95262b4c13e8a9695270a0c13f8a92953f2a7c0d18abf06e62b0a54fca9f06e62a8a567cacf04fa2b22847c1731ed9331e8438cc6a11b01a43be4d119a22339a845c845108615fc41d50898f160c1c3c35087a10e06a40d08ceaa10f2a540d18a90a10b216c0558766a107012c02687e0a04b138c81281b6882313041f7846508221a12812c53f03f606ca70bc0770779380e26183c5878a1a0a6b9c00900be40940314d5d9aba068470b83751c0535766ae83751ae541063ca852d0f0d1a9e16786a697bb2e845ee823718053d967b2847b21053d9626f80051e82139400587e7065e120c3f681870eaa1ee45e38f651db616943ed8599017e3dfe4ec801518913d9600284df065e120c3aa87ed04ce00ac7a087e508c6134c0058269210a02e406982d5049a165c7bf87310066037c311870f1eca3d143f7857d20813dfe03b8f7f013d421616b824a978f061c3dc87550fda1f9427287d90b22160c05889c7178e05ec60b508388fa113422587df0fda1d5412787db030e1ee427b803914b3284452c82391461420613284f30b6141b60f6808c8c1304ac3044371882a194c26a810d06e13ede06980d7090241b2786c0291f6d293e08582ad051d031e11b816b1e1a031a526c513198928d615d86a4938f271c4f98a03043226ca510c9e7149a28844fc8a4f1f9228ba4e3c9c7146a086c4dc49c7842e08544e34a5794ae27f410b8a30a0ff0f5c1a58154a0fb05541eb894aa0f712a4200507988323c1a181c3030af63c62829c39112953446688827f19f11d5e3ab87630d8a210a3abd0530eae063436287eca0a7)))) (q (q (ReplayFast.packedGroup 6 0x186c47c51af804632e2608c431086a31a232fc65f042a085c608465f8cbe2eea48ecc15123a085460a51ad871e05528d5cd33003e2f828d4cc39003e2e5a8d3cc7b0486369a8d2c4e50016001406984810906407c4398f35209a20542c891890f99468e5e480131409468600a801f1391467e1758222a33b0ecc0e9519b840e458c2a781c714b9466629e805b036d465e19783bea0531ebc3d587a50d03119c18b83c720521a026a7c52b0a5a22325ffcbff1a9d443688687f8a30f1f4442987eb230e2062886c7bb0fe21f5c399910d100d46565c58a7306f62daa8c9c3690949464625d84bd0f2942ee85d80f501e21ec2887c74709e21d22881c5f10bde222a83fc91520fe05ec0b88db4a0ff28fc83ad1051f8926be5c989af17213f7e0b1854b167922460a5815111213d3e165824c9cdf00e427a8e1e9af70b740414d4b932204544f44d1f9bc24452653c1050c81247e881891f221d324e3c890e90f0a1df43c4854b09ea3a1a623c069170d03060948427017e03043af4bd989a60e625cec1fb0ad92e6e21a8243105515ce2ea85730b19282e0118e6e8ea700e468f8a3f02e6282a38dcf4f08ee1d4c06e432989da114419446938e361a4a5ccca65034e2ca24bacaad0432085c53c48a787c214c20cec33303391386138853486cf229c62842d383e20b4c0e8417788ae13b44ba85e8808b1274022817706ce13841d883ff12921002590c34520fd248e2ea81551e4e41d429f492180fe2c84040491f82e205ec5ec491d9af608646a545d39736174c5d14917922e2e846498409194d245e48b8b9d081a323248dc17b1c8d24666238c3904322e4248bc40b080e2e6230ec64f0c39240e481891b0532247a481c2a505420a6c48b49019202247414e892092030a9415089188ba710c45ce40e181c23f7c2e946c78b0a02d436348ff920623fc25b84b9120123fe48188ff097e248a481c4b5097612f4481518f82f227c28c6c2150436321a8c5c01b14ed46268b189c6a30f056c48a5185849e440c88091150162445c40451839e6a00e48b1884c9e8f43f48814d67815202ac4094d5b8f323d1c39849159a3e3f1419d83371acd11c60f181dd1229038623880e09a3f27d46ad81791a3d440e4e191031365460617981269c3f24f451f48bf930626440b9898488db11b423a88be9bb305c40b98a22942b34b450a817b1bb138060e381cd15ed300e5fd912b14252fee0b8817314a924365ab8e351f86243252eca43138a103452e42079c02081c70f4bf597f6300c2038bf49fbb391c0bd89c6982b2efc60a821717f52b460ad89c7154e05e454c4aad955a3f745684ad995862a8e56c81a315452b4e56990eea0a709448294ecd89a6116a47dc3e109a922ee4db8019130e0e44355468d874a1a3476688bb06de23ea8bfc38309a945f6291897920163c0c1ec841a943f287c18289f11a36288c0c3834f02e645ee19a87c4a2f307343755059883241628bbd16b13e13ab60f28eaca2eb00fc180800f1e22138c1ee83689e23017c7888060a2e73e0466143fb921e0fec7ea517189b616428b7c34109a945b61ec83e700fd15c62b885a5089e13528b5c01f136d45a61d98368a0ff0cbc196907f12952d861f0894a9283120426a4673804a19ca496c92d00262502198c02909be0cbc7b08edb09a909861ee8b60830313dc239826106620602032c0650a8a197451a41d786a2027c1f18542807700ec0eb4fe98a3a3b624c5cfe9131626ec0088a8093170064009898a9c27125424b8e12a2cf0de4464516589a60eea325c02b0b56192a75fc0431d7d395e7b08f4109a938ee10a8e57081238ea77bc297040a3bdc33a8284a2c7153c0b8889aa2c317a42f583bf077a112c7da4cc38552330a753c3d709a916a61a284eb08a215e4197832900063a9c1b884008b0f08642c385a8a2bf0ba417981cea2bb15e41fe844709a90fee1c186aa8643044408582ad024d0c2e24e915d0642457c185832707f5457e1c186ab1e6945761c184e508023c7c4a54b6180f22d828adc913071a17dc7bd831322b311fc26a515784921692167c10b059e043a8aac2f305ee08928a9c0290659454649383fea29f3d8426a514d85ba0512361c6c30586132405e861d0c6a04ca8a5c0c9029145260ff826b05f53ab6458804b1d59184e0a784b90156184a8a3c58304c1451603b8f8c82ff13cc0bf90808df3157c01b84f50df11bce2ae806f05921bca877c4bf054e046a54bc03504b211d406f46cfa1de1b3c5c94a9385b6179a548ca9115262a5a8a1c53f1eba150a6e6cccb1b9a32e244bc3d308ea00d412f80a9112d22ae7a588ab15ad259e0a684bf12ce1af28a0c34d1e69098613085b2a27f0fdc4bd513d85e60ba42f485d90ad5421e29b856a998f421c66350d980d2077c046446f88de4362888c14b079601ac888513b87de13047b5511189961bd2836c12705e60282120c0f1099209022cac20d0806160c2ca8307016a3032167c2cf02913ea606481449f270f8c8394e0f855a3e4a56bc3d520d92b067d48ad71c1e06a45604fa99ad22a840d38d3495af068c0d08ad681c3097c0704ad587a6097c4b7454786de14b41838547061a2b52336c3d70cd9368659c8dcf1b413a560e681c716a91aae20a84d48c97252478143778c960dda2fcc4190bf116ee1ee8fa884f3) (q (ReplayFast.packedGroup 6 0xcea3c6c7ad017a1daa2e5c4e50b22245c409887910ee24642798e46805f172c601802f222a08460b88c58805f24ac881867b03ba1c9468d81c90f1a02f43da879d0f6613cc6d58211005d1e36881875d0ee61dc427990811b561c4410888f48e4b071c6ec467b8f3602f43ac45cb881a18dc05e87b50f36172c3d946378ee61dc43ac85cb89e634ec6c181c71a4d103688a8c3502f2310219dc7970ea21eec05e833b186e31140e38c3486771d443df87d309ca0cec858847f0b221f2c8c6858317410cee64082150e35078e16b84e50016001426f824b01a61354241905b09020cbc80f8f35209a164428480e50fa61efc3e587c5138e226c2c18e471c760cec60640e589ca164479a80e51136245442640e5923e13942c88f3501ca3f7440640e589ca164487c907f042a204c40d840d081213dc749402d89ca002c002802d01a6039426a905b234903960058005005a035c16b80d304da0934440859703c60394270871d0b96060a270cd1b030e1f346ec89f102f234ea072c7af05ae09342cb888103c61ffc16483c30bde052c002800901ca0bec0c182950f9a099431b867b11ea1804388871d0f1a21fc2708f850e4a45b4427478da0c239143a1884f006e436238ec4df0a120f9476740e58ffe03942e587cd0e3a1c942b28ece8e4b198c0e281cb2255198e331817902f62c6a38ec0050012025403e4667838a072c6eb4663964e05c459d45cb85e61ffc3d780050012138c8a481fd03ee061c43f874300fa1f9c85c806910ba150c030852b009e29c2072c2f30ffe137c0028f6104561ebc00485cb02da45240fe81870e8601f428180690666267407289a48b971ffc26f80051ec21ebc00487cd09c215942b18f1707b60f8442788690106055483a806f134d13863e6888109be21fc28284f314aa071c50841e3878608ac00280090376074c16981d103e607d4033916d00fe1f340ec874310fe213c1d082650c2e11cc01b88cd02fd03ce0f180f31661078e0e281cb1b5d06fe0df8d1a805b139426f81e3005a09162f1824b0b4906fe6fb8b4281e7071c5af402d9102093c41581e3005a20f43d7800b001209140df85bd10fa044407980f719b506fe127882b107a139444184e1102a163c1028581037d138644187af049e20ac05d876d107a1394005800909c21c24439858d02121e342bf80f119b633fa122c1e3005a20f43d7800b0012172c2de8663048a1c2408490f50f19091644184e5048a2052331c24f105620f43d7800b0012081440a870902121e3407882e28b97093c415883d0f5e002c004887d022203cc07b82e3984208e461841e38f5e00b441e82c30296139426f82eb05ee094c44081e30eda0b8c40a826904de20ac05f85a50f9a18dc2e5829905361f9c44185390a0a361a31bc1dd03a21ffa2e5c4770bde23d43888d8709de089c2be85b285c7078c3b688810bde0bdc17587af005a20f4161829705c6093c13585970f9a07443ff81dd005e13bc27984f710fe391442742e3841a078c3b68881005a20f427284df105602fc2d2820501e616f444182458b1e2d620f1c881005a20f427284df04da09c441585a5102a081407985bd1106163c2c08c87037f36c41218e6481e720f43d7800b001221f408880f71a0230941218ccc805b16fc4418245005a172c05f876d01e609c417140f3848a16fc441802d0b9602fc3b6857d1f5a20542c2853510e500b64408637048a1ebc16885c510fa03cc26285bf110612c42da802d105602fc163825b0eda078c0df82950542088c40a41bf8bda052c2e7871d0e4a18d447a813503b2019c0df8ee083c717b40a5827104e620543e682a10b9e1c74392863511ea04d40ee81e300ce1ffc0ea87e6805b16fc44185ed05a2052c1278f87049609ac2cb8cc303a2094c13687cd102a1ffc3b682a1059207740168f448c6f091416885c510fa16fc44184b109ca16d468d8663110218dc4158f87049609ac661825304da1f3440a858f0eda0a8469f8477211d18de68d84e509be08ac31b46639a3609142df888309ca137c2e5882b0c6f08dc12185a51bf5172e7c38cc305c722042c08814848b1ebc16885c510fa03cc2df8883001613942008277001209146368c65186e308c085866709ca137c63982e310563f4c12742e398ca346c27284df045608e42d28c74848b1ebc16885c510fa03cc2df888311d632b4415857d0cc60912079c0ef01e60a34156878c848b0b1c26284b10b6a04cc31b8639025a1b0433885cf0b96126417180b7048932b63d788eb1056198c6568227102932b661c8c57a31a2e5a475c5c510fa16fc44184b105a2052c27285b51f0e092c66181d104a6220440a858f0ffe160415082c9195a317a331c2c70456171443e85bf110612c400584e508020b440a585b511d6315c1168663044e20541508cad042e161461f8c451ea60fc2656c5ed0b9e32b439281c711ea1ffc0ec81d08cc7131444184b104ee15f48d9881505520a340778133041218dc331812d1d66173c2e582a51c6d46ce27291b29dc30bec8af87fe98af139426f85a518c123ae00584e50b8a10042df888304ee08e461a8c5711d6317c333cee10cce3bfc1f8857f110123ae00584e50b8a100462b8c350b7e09dc47591b3841a163a475c2090cce198c77f8eb307e223ac201857318b546c6352877e8c37) (ReplayFast.packedGroup 6 0x152c035911116fe3e7c25a8efc887300240028083080e1ea43d587b30e5a1e6c1ab854b00da2dea21bd10300120014041842b0016044421a843705ca101c3d487a50f561ecc3cd84af06ae152c4be8680880f052c203883910b203dc16184af12d5101e0a584070fea1fe407b8682886f00240028083110e1ed4402840710dd10b627180091eb60f0c1eb83df07c20f8c85c87af085a10d6234846710a910b68818009000a020c215800b022210d444387b5085a21ba21ac009000a020c215800b02220b9421a87a50f561ecc396879b09e20c5c0368b6e886b10b441c873f0ff621b442580f700d213c458a442d880e1fd439980f700d62c3a203c14b059201bc37a8b0f091a122c5ba42e58f6221ac428888505ca200216fcc930ef10a4e26983c309ca138c2e38889111e412426085ef08d2163c14983d707be0f843d7841e85271edc0a58865095e44ec210887a8227002c00280d705ae034c136824d017203e40f183c3005a002427185b50b7a17141498407085a10d416f8113021212941b4919d217e0f6c1ec83dd086206dc88184370f6e211443282410fdd10de08988ff086e13243d687a90f4a1cb43cc804d0a8d10de0a684d112ce18148018d5b0a5a414221ac42d09a60f0c46283d707c20f8c3d7842b2206107c21d814b087210d443c843710dd10ee3d6872d096e05448144435829610e421a8877086e21b221cc84d0fee212c39d84b70592444221ac14b09e210d43fe87fb086f12dc340443582960b2437988670e7e12dc03486f4883f1edc447885710e2223440382e589e21bca16fc42d0016001406b80d304da0f0c16f87b710f61e5444788650296132425a87090bde1a1440e82f908dd0b7e216800b000a035c069826d083e0b7c264842b0f6a1ddc3d483db07b21c243d987a50f3a149c27881ac85bf13942c6800b000a035c069826d01720f0c00484e305be03bc252836907b610c41728435001600148ba8120886b1e1c3bf87910a4e2ffa172c00b000a407c06942df89ca1634005800909c60b7c3848f1d021215140318cc70ef50b7e20f82df02960b943da87ad0f3a3bb42bf88ac885b11a423288788857132426387aa85bf17b420f84d10d0a180c30282f90e460b7c3da8eed0f390b7e09982df0586422c2e7441f896e12ec42d440789a61394005800909be101c25281091fa61082203c4d30012138c7be841e8527002c00280d705ae034c136824d1e1200140058fb681f3002c002859701f2035c86680d281f3165c26f800503c63d841e1802d09ca002c127829307da1b54790823307fa121c2de85c501f2030421d8439085a101c21591a719ea1e7c40f80f10f0110ae2da823b0f3e20cc40f85ed0f0203c44b38ce3016e3422203c6a505e214d207cc597078616d420384351a36314c62a8c2112a6313c21584370a3a02dc26b827d0c4e21144b380f8886b08e46328c3918fa02dc6418435071e008c63c443598ca138c2a281990d463212218c4e307ae0f6c29f4407849e0014004879f103e101c4128f3107ba1fcc39b807d00d22be2203c79f0586101c57c806f0f19101e3cf84c9000a0024033916d026e208431c8467062e1aec21e42938b2e093c26f800503c63d84016800909c610d4415879f0526101c2188c110ba62094434807f01060f8c1f4809322862b040db87da90d32bf40e2878d80d61fcc39b82db03e707cc0e745d3849e00140048f3107ba1fcc03e81c515f9101e21a824f000a00246368c99080e208418b88251e620f743f9807d038a2c02203c79f000a00248b683e707b2101c58042938f3e137c00281e31ec200b40048b9b087638346b280231cce0a4c0aa916d07ce0f645b684078e6e01ac412429387060e3c73e80b71d05078e01684e50016001426f81e301ae0a4c3c6832f09aa416c24085a51e6a10d42048407173610ec6b280231ccd101e272800b20b610d441584811e6a101c61f801f0ba5101e41484e508620fbc645882d080e16f42c68c9c8813137c27285a50016416c002832f09023cd44348c89189232a464a85d3203e102410a881290d3120479a8869141635ba434c4811e6a1394005905b086635f40118e72886b438421a8dc50866374a21ac435087636fa415c2390486448a3c6c2930677120c26a4293800a137c19d8293081b0cbc1a4914e8527078c149833b09be142428181ff0f1a17ac17581828527078c19d878d09de00b4060800b000a035c2da840d105616f42e284d508c611fc8a082930ebe20c44148833103e099c14d84b70ba315fc7b6429389ca1634870887d0ba221a414984070472325243ecc87047232ca415c02d03c6030419d878d0016001406b840d1055174643c905f0b321742415d0e11efe448c11c882b105921a6654823918fd20ae26a847f228220a41f78c3f004632323d7c005001207440e981f300fd1e3627284df0b490cee01681e30182002c00280d709ca137c2d2833b030e1f043e985991efd103686484d48677078c01680c10016001406b8211a22a084420640c1818202fc3a741e3805a002c00284df05ae078c17b825304d609a413680d3049e165c26a81d108c61e34864850906751e3627284df0f5e3b44284847f0b221e3448b88130f9624648c689ae8f1b19ec3c6889b0a9e081c0e38a5d02e21e5c05e87508f5f118c19dc56d005e))) (q (q (ReplayFast.packedGroup 6 0x20fc442852b159d1e365618abd158a124c88546818f1a012c340478d8e56013c3c34777a14206840d18a848e971cdc10287388e47054470144078e7e054420346fb878221b44178841103208145ab43939492291c2ab8a4480cb138c1c981b100c91bd619b81711b811bce04086c3a0ba0742232c4e509c603fc23246bb9d0a0cdc529468589be13942d284668d0318c439e443d9a9e10f2319cab7155205c44c94631a1060144398462789be00147b083c3036e14d421c814d096617b425f86270fce1f8c3ef84c70d01189e560804b0c4e2b62259c1b7096621c2313c04b21de18c431986010e46022c35e83a70a5221b2301c4e30a7e06dc301877b0f122b046a7804f0c4d180e271853f036e420c30187ef10e22b046a786268c07138c29f81b70c06019c0e98f3b01de3bcc3f1806d0fad19ee271853f0012017c0db873d10c2216443287871eaa14a48418ac10c4f2b641d28ae08063002402f81b70c0a19ec3bd80310f2a013c313467b836e420c30187ef108a353c5678cc68c0706dc8419191054e189c3f587dd0c06149c567462783ca353c1e74605836e1d1c399874b0e721cac398818d0a4e381a301c7eb0ef6420c75745d38e6200d43aa456589be00147b080950126060c0db84b48a8f023c0f681df100514d63bd90e9158112ce44187ef086e215a21dc467005a0b7426f80051ec200241ed83e903ea020479d86d51f1a10ec296800907d20f6c00282dd03ea02042598f3a8a5b139426f915689af139427184df0fbe21243c28ef310ad10ee00483e907b6001404083e107ca0554271836909be3d842728fb303f6158c0ff8565087212d419e87df1092212c21d87f6867b00dc83f8915220a22fc50f8c03148a294c5088a4b03520dec19e44d189ee245425bca530346288a25ac7cd0f721f2421b87c489670f9407783e102aa134c27284e305f6060c38e85690a4a17642a282b1056e163c20e80e50f961f543bc86c70f7d07d60fa81d0891b0b74002800905ee09240e8848b81023e32233d0310059119607e85c6887b1fac29387ee8877013c0368a9f14e110e63a187310e7e1cec21bc317158110b675185b2885711a427985b31b4a3d2a172c82310c220dc172880e82331e0408c8832883f207440787d91de61dfa203c82510da20e440882e58be208d615f8ef683c713dc6ed4133846a3da208cc189097e0462098c1f103a1044e57b8af5038e2c0a07cc1fd030500be017879b00da1cb2017c06f00d61cca016c11301f2137c00281e31ec200b4272813102660b942f185a503a6092c135825304d209b438e867b080e02f42358797005e0f6c1f483e50f56378439687a5062e01b44d244078e3a1d443b98469005e0f6c1f083e907ca1da40aa8de1215e1d9418b910514890b96098811303c600b412780c109a62514170c2eb0bd504ce089813303c504c608981e3026204ce12082db052504c60e98131022603e40f184d3005a0b8463a824f1912312420387f30fea1e6c40282c704b6081413e84c908d200543f881330c7225fc31080df0eb10b86098811303c600b427284df0bc61694125826b04a609a4136871d04221e5c3a887c30f7e1eec1708d1b1c0231c2170c0f304fa02b43614131822603e40f184e509be0b44170813105ca201420385a5049609ac38e82110fa5101e63a8c61038a2c12172c1d305c3078c168811304820a4e27284df0bd607447c385a484830014004807d07ba020a098c1d3005a11a409884c103c6138c00485c51eb6139416885bf022603e426f80051ec20f0c120829307ae0f7c1f090b9083e17ac25885a51f0e092c1358cc304a609b401787512162333a149c4690bde130443287a90ff212c40a582c907821bd40378858848300b423485ef0262078c27180090b8a3d6c27282d1022603e426f80051ec212bc7bf85a50782092c135871d04221e5c3e486fb0f7504c62e282d10b7e03e40f183c3005a002c00487b1110e22240a584c90bde11a4120885f09761344342860505f23bb440b82a9051a03bc085813302621c2416482c700ce09a479987f2848300b42e287b10992221c0f182d107ae0f7c1f087af05c9044e07c84df000a078c7b084d3078600b4272800b09c616d405c80d701a60b5c1368113080209042e38293209217b42c782e10f62221c40b814b099211a4776870f0c0612dc210887485c3134c1e184b105c210ac2348465080d10ae0a584b1098217b4342913b05f2101c77684211025101e210887885c31ed43ce846905423bb42c088ac8483138c0048f5b05ae0f0c005800509be16d42df8111085a101c1ed83d907ba0f048818503086a019c03e82d3212e0744030854305e61784092857d0482130421582e10f521e9439687990f2e013c01b88be885712cc257878685c3052c34286f505f20b8416185af108509063d8883f10be1fa4120878e880f10b4004800b0222138c7ad83c3000a1ebc041843707d20f9429c8061080e1ec443588510e8a217c3f4831700d6013c536440780120014041842b080e1ed43d487a50f561cb42f784af02a21a02203c435080e17bc4218d8d01ee255a21bc42b0012002c08884e31eb60f0c21b83e7087211a444387b5108620144378863111603dc1ab854b1a1910e68818009000a020c005811108721ec441f886b110a1d14400885f0586) (ReplayFast.packedGroup 6 0x1892149cc03216a360a098c2d9026105fe04a888b09ea215204ac4f309ee214a018c005005a002416e84670b2e10ec34280310526453479d8fa9017214b41ce817f07420254379442b84ce1c6a20ecde103d60e4c1d28a0d148a05cc4fb43939496442450741eb94022fec509409587423b3c26f80051ec20f0c272800909c60f9c1f18093012a01d40aa8369024a25dc15982bb0a86461c2c78565085607ac21b83a10726410c51083a5224d0e7626f82d3073a0f9c0fe864c873b001400484df01020f64131c503030d05fe0bf806709be00147b083c300123b3c20e86c30102098c3e9872f0fa244840f6889484c7019c26f80051ec20f0c004808107ae0f640aa90fd04c61d243a3873b221e07ac48a839d1d551076049809512ee02121cec06707860014004808107b243f4131873b0e66443c3928a1084c7098c0f4808d112a18444408621086a037a0bfc4df0eda1dcc3b8876908d20f641ee807b0a061ca43ac818703da1d448578de104ca300c392817e852700c42338685087600b416e84df000a3d8436a846505760e74033813904960a4c7c3826b04d209b476784b5083a14d43a887550c6e056c3ae441d84d63b3c1348465057603f407f84d312ee06d402380550a4a3d642468f7b083a0f64072872f0fa242c44b2453584d60aec0048085091a0f5c030812689a30f5c890911a810b3b3c271808507ce0f8c1ee911302aa150c43787c90fc600e426844b5874212340498126886f00e4898885509e63aaa215c76d0eca10dc3aa439d806200b423282bb09c6002407f8f5b01fa1b54077843b08ce1a142cb82dd09be00147b084d30786074c7c6914b078202e429682fb073a07e48cc81f707d63b3c1a7831308420c4c76784e30b6a15f44918607036e011c21587690e7e12d43e4442b9d9e440c259842b0e921cf43a187470e8a1cd43948477098e13cc4a78682885712d43b687730ee21d64132854b085512d613180330a8e184417c86211e8a037c235888089671f4c39787510f8e1f3c23b8722873b00c4016846505760b742338f8d0a5a0bec36a84d309ca0e7404b865d200e0e442f0822320250e76018802d031322cc232411580160014004875680631a14115843b09be00147b0802d0012138c2da87ad0fce00c485c871d0a0609ac16983d90696014c1b480810a863f5c79d80fb0cf60e7421e863104ee181455b8929159103ee005800910d100c63f387ad087600b416e800b000a0024271803101f6425c0db838f0a7e05542de85bf07b2043c0408f3a81f700c43f387ad0d0a08ac21d8467005a0b7426f80051ec20f0c272800909c616d4432836f07ae0f7c1c1838f091a3cd429a8439049603240c384b52272378488086271e76019c040808d0376074430782f3025a3c4c43e80fb0966171c0c484a50afa22ec3328a2081f74404016812909ca002c2de8401123e04544c3898f01f6263243eccc713ca43ac3ef46278d0a00b416e84670f5a123412580b90fce10ec2cb800b001216d4077862710d316f42df810e90cb0b741e1800b000a002427185b502aa150c1ec848d049621940e880811e760a2c08785bd0739219606480b9030e138c2a183130b6a0764179820303a6019c09c8f130c0616f42f0858b1086218c39e87c70ece00cc44a4843830e138c2a186310fd220cc48f8843108f1dec3ec80a90ea9210e271800906d2331c3c78ad90a560d5c43648338fa214ac3dc47e9952a18cc56787c28c07138c00483690a8619ec21e86310c0618cc397403189be00147b0834f006118c634086310ef518165bc8b6906ea29c21cec4e300120da433d86030c0900c63f387ad08ce10ec2cb802d09ca002c27185b50fd21b547908233229a3cec2de85c50a5a019c0c388330afa163c7af90cf0a820e7401888630f8e1e1c423886504ca11cc364483389a613940058f988fd31eb4342802d09be00147b084d30fd210741138ef1030e0394415c72f0f8a1efc3a88035138d1fa626984e520261a142698269044613942eb88da8fcf1eb42338685087600b416e84df000a3d8426980090b6a017402f9007212e0f5c1ef90b907223b542468f3b0daa061c16f87e71ebe139480947e7830e03bc0238f1d0e02107407287d30faa1efc2c08ad28f5b119c342843b0b2e00b416e84df000a3d8426984e500120f9c1f183dd02aa140c3f385bd0fd2163c3d680630126425c79d818705be1b5420e80e50fa61f143df87cb0b2a1f1a3d6c4e508ce1a143f385bd005a165c21d87e90b1e0f8c271853f09be0f9c281815507ba134c00581b71f321eb23f4c4e300120f8c1ee83690a7e3f5c26f80051ec20f9c0aa8503220608ac16e83c3041a09a46b9824b096606dc05c8535029a12fc0c384b50fd212941f6882b109e215442584691fd520ae4af90f88fd304e47c080988fcf10ec34284df07ce140c1f1815507ba1394005800909c610043f3853f0b8e2ec403191730f5b137c0028f6109a613942c7841d030e1eb23f3c00b09ca100421d846709be0f9c28183e302aa0f7401682dd000a3d8426980090b7e043c8a68f3b0a5a024c04a82fb030a175c2ec82b9056a10743d6c0e509691e463f587db0ef61f7439887d90fd217c40f682bf029a03d477b478d89c6150c004805d0016043c66386810f1a2a8c3c7849315b6068c552478f90be)) (q (ReplayFast.packedGroup 6 0x61c36a803109aa12142118155005632fc21a81d30b2e03bc231809f013607e402b8047072a03ec16f859904ca02542d885d10e0e1c3489784cf082643bc446855d100d16663df8ebd17fd1026071904b0062137c284856706a2183c415433f85c2359c3ae417b82aa108a05ac4df000a00ac272800b01aa3b6c2408f35209a407c284859101ca1f343df87c50f921de43e58317016a197c5fa40e3806205ec19d833f0daa05ec01880e304e6137c2848005065e09c426a848101c9038e0bd803109aa09cc3e6826d0f821f4c2cc80e3081118b620886259bc21cbc88e87508a5b00e448a891b0eb9104626f8509138e206c3df880d1016440427b8a2304fa27a21e2ce351f861f121acc6830d6200cc4e3417b82f60cfe316802c843b346c2a7883b0fca06343fe41cf90361d7440e8813043a1dfa0bdc17b006214b40e791590ae5073e113852d0c4a1b54077817b05ee0bac018802d09aa11fc0e7871b067e1f644098723040e03f4405818d21310cfe0bd87250c5200c4312852d005a09d426a81cf0e3611fc231822b0daa03bc00485b50e8603fc232833f00c2385c1ac876b10f2216c4338875029e06021acc463128e46243e987cd0f9e1f1c1e287c8867f11fc19980570a6e440c767833f138e00cc4a3889b0a9e462472383590ea21f3c39787d10b0602c425683d5082100ce3b587cb00661d023a1c725006205ec312852d005a13540e7871b08fe118c36a80050012137c2da805d0e8601dc03a802b069e03ec35884ef120212fa3a1c2f709c6075a392c03102f6189429684d5039e1c6c23f86d501de0bc427181270e460fbc1cc80fb0a890fbe36a847f05c2305425087250f9a1f2c1f787ce8e4b11fc17091890fca056c85b472390361d743df87d910261dfc8b182a30bfd1c6e23f82f105ee137c7688313178e0e5405081270b961d74379c7bf0efe359c48f45cb85c2247c3e987cb0e5e1de42c1804b1511073e296803109aa11fc0bd82f105ee06cc86382f70a5a00c4016862504ea135423f84630daa094c17585b5039e093c2cb81d10d061ac43b587cb10f2172c232887b0f16160436445cb8a723b3c31885ca8d8f306c73186c3842a3642358c2070a9e46243a887d30f7602c42c181c718351a0e23f87bf0fe2466c40941cf8a5a00c4016862509aa11fc36a82f705d604e40e786831d9e1a1440d87bf10321fc440984f3040e153c0e28aeb16cd1a1676786850f9621e43fe887709e6391c6938d3b038a2c9a342c89b040e153c7238ae902e607143dd433f9d9e22043e6876d10e6205419f85830162305a341c02d02720bc417b81b3006205ec00485390a76119476146818eba1dac3a686c70ee9183e2348de10ba2271c40d84f710190f1626385ef0789174600284df065e291452b90428a5b189426f85090daa05ec17b803109aa121430782690ada11a429685d101f5199626f85090ea21efc3e290b10e5e00d452b45d188463b14459452d88d20bc417b84e30a8214fc0d98395084511a6272893e82f70bdc018856b02f50d96418882d104617bc7018824830317bc701417b82f60bc401681810bc2119435241818302139413785910062137c26a847f04c5060617584e509be06041348626867f2204279887e83033b3c2be82f105ee06d427285910a5a1994216817f2272094c2e88469030216cc43f885310da1dc43868039078e0d9419f446988d211cc42745d189be0014015888110aa1dcc6c68039148906062e8884b10221f8c897815b0301174612985b30e1a104c1b282f705d60f242ae81d10fee1ffc3ac8039067d10b612987510f921ee43e987d121620f240f384770ba210b2332c03122b1174617b82eb0a9607443dd452d89ca1644767817b05e20bdc0da8031005a001426f84d50836118c7a0847f024e1a0402391870a5a1d443dc87bf21621f1439781e7006a2b547e28215146114b67678de11c3e3b3c85a9105216505ee0bd860f04d2189417b8031005a16d429681a509aa199423f82f10bc2118c17b81b504a61a0c3ec881b0efe1efc40e881310320a8c27985d08d073b3c17885e105ee06d45ff8ebd05c2247a294c7710eaa14a43ba466585e2178426a846305ee06d426f85090ade199434082491bc2271a340c077013d199612987d30f7e1de43ea90b11d7a418a296c02d0c1e09a417584e50b1e03ec296465d90661f1a296c1450a5a17aa0bdc02d02f618b6307914d0a5a18b231bc81b0efe207448188130ba312e42e844bf84a61e2c43d8879097e16047b642e1a182439c3b54249801201743ec877f0f7e206440e8735009614a4319417b8c1e09a431282f105ee06d4175803109ca16d426a846305c2092407d81d10ad6163c881817b0c6e20543ec88110efe206440e84c7079214a44b346379d9e2ffc48c8ebd0c6e18c64e380db123d05ee76784e50b1e193472389c70c6205ec3dc464d90221fc43df88190a96300a318cbff02b64242313c5a50bd51896135860f89be13942d282e08c0f300c0f58d2b02f2360a2b2c2e92009151e5558acb03462b8229ac6810c621f82268c77714f912d627186b087270f642718543001201840c3848d1bc20e4c4fe8991214e294a246c3dd09a21d4221dc86f09e621b221bc07b03a510d6440886f1036363432f8b56873b3a2c7118e751d0e2e1c56f851d074e) (ReplayFast.packedGroup 6 0x48e3b9820d00ce139423f876b0b2211bc2c1870d0d8e180409182d30a021d643b8854b0ed201dc394865b008e014c090824482471dcc23f876b0b060834272859109be1d448c48ed1138e285448d81791b0900ce071803109aa025414380b9005a40c42cb8f3b05ba137c27285a51f52048c126820d0b22002427189c704be0b8405886a5024228d4156803300ae171c03b919284bf097c23180dd0c461c3c17a846f0b621f2c277891e85eb0834272859109be21e43e991891da2247a126c25f08c6060c0c3805305e607f427786a505c20374215861f099e05ee43c87930e921fb425c88b082470b7426f84e509aa40c42d28fa91e7602e4231847f0246053626f8183030e07fc28141238b2e139426f8509024621543e2814d123e378405487850d4a28d417a8fd302f5048e10684e5024600e448f89c7029a02a42c78a350f25048e3e987cd029a00d439780770f920c5c26384430d7e193c09187051df63bb43bc8a350fa9053612f89c701be15f4311870f1e89050601682dd012a137c27280e30062135414390310b4a3ea42cb80b908c60504126847f029a206c3ae880d04ce0d3406f86230e1e16c427784f721850d3601c80350f7e03e439a414d8062135423f802d05ba025426f84e50b6a038c14390310b4a3ea42cb80b908c63d7c1119173044e3e04867829505660ad42be841b030614242099103029a0d3442a87d31cde222a1a6c14f1e8a099c383870f0e2204b431180df069a3af4801803908e220d416088f4869b173442b888d1cde1f520a6c7730eb21d943a687510ee21d84294814d07a20b04366424d88ce204a0a0c02d05ba025426f84e501c60a1c81885a51f52165c05c840308ce206c3ae8141030e13bc21581831ace0bcc8d8414181c600b401884d5012a40c423382dd09be13942d28fa90eba12142c887bf02823b4476781f50d05050604a84e509c60d3c48f83131ace1dfc3528121146a0ab41c58ffe81ab061c1138f35138e0f1432f80d5109a14b43e540d59136458c72383390f8902d66a980231c79025601682dd028200b406a8465016a46647ea809500620ef206ac6030062135406a847f09ca038c05a8f5f0b22025436a83bf077a0d241a18fd5030e14c41a640d5805a001426f832f07de0354126813d0bd50fbe04a8031005a04e41df40b5805a0a1c09c8031012a0efc0168287027202d404a86d501de00c426a80e309ca001426f832f1e822e041a18483030e119c2c8872307de0ef2233c4e5044e088c2eb858c850f035423342858f021f6c41088290e6e0f4c05584b9006a3ab2126c0950062002c00483bb09420b3a122c74d0eaa012c39440d581c6139426f8244816b025401884d501c600b4272800509be119416f82dd01aa120c2408223065e16442f080b502720eec314812681ab00b416e80e305be0bec0ec80fd01fe025436a80ef00621354231800b000a16d42e8847f0c063e342ae80b901aa0c545c083431eca09340c38597086e0ef41aa860f0c2612b414c818d05820a1414384e1110e19dc2608678895b20f441d84ad107d0a1614c82c10509184e3ff88010ffa12b626084ad0886126436086b8850b099c2f7814f03b2118c173867d11ea188c33a871101ba0a142d7857d04323e04341460f8ee61d643b087510eb617bc160829904ca24b430d4603805a0b740a0c0e3028116b60a885ac8ba300b416e80e3012a00c426a800509be0cbc2ae81390496121416e84e509be40e42f545ad829e1ca22aec031077d10d62b9822685bf0aec23241ab800a00240fc81ef010102560718095005a04f40a0c4df09ca04e405ac24b0c4d025626f800500561b54077803109aa038c01684e50b6a0b747c68095090612040648f35209a407c05a85090b2203f423280e505761f043e987bf0f961f0c17d85ef128e076411a4095805a3e3416e8cbf01de00c426a846301c6002c00285b501aa09342cb81d3012a0b7c113857d082613bc7c0822322e63d7c2b58295227a0acc29285731e4e106c5ec8047084616b4383812d028217343f78807108a076c0c681aa8847223c5698792882700c47c0856c86b307340e58d1a85bf0254113800b000a00b47c680d501c6025465f84df005600c427285b505be163407d82bb04450b7e26a800909be11fc2c5841b0a061c247c091731ebe061404f88b50732180a04ac0e3005a0b740028f8d03a602e465f84df005600c426a84e5001202542be859108d2106c2c785d708fe0e5c07d88b305f63ecc281818705be0d6420982150c99104e0c38b57121a43dc3e44359830e42d47e642df89be140c0c3891f0ea21f4c85886c4812b038c01682dd001600147c680d5049a074c2cb80b9197e137c01586d501de00c426a8463012a11fc16f83590812219c3fe887716ae152c363821704322f12204c1d3081221bc3b487fb0b0602c43638bef03962bba204cb57123a197c1e486c70816085c5e243c9875a0e945748b2486b3440c40a881b0eba204c408881904ce053c26383c90c261dfc07f8817095a44ea1a6c47f03a61a1434142df8a0211fc0e9835105be0d341ac42df8a020d3c7228f1706260bcc0fd8525072a14dc0938bc70d02172c3794095800a32fc26f802b086a1024281818705be19946f080950ba10b7e0058005005a3e3406a80e305ba093426f84090a06))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4099814d030e07fc178826f09de06cc119817710aa1d9441087850e76203402580a905ea0bbc53d4177819e041c2da80ef018e04a4099814d04de061c27781ff05e206cc11982450ee61d243c981771036079444b4245819e041c2da80ef018e04a4099814d04a609bc0c384ef03fe0bc40d9823305ca0b8418282450eba03ec12685810ee90c1601a872b0e6a02a417a82ef1a3629ec0d08bb285eb29fc5db81a117c10bbe11b823908550b963af87370f02202405486ca85c30b8412f84730bde16b412487290e9a0f4c04742e19a3627bc0d0898484bf27cc50d81a11311092611b82390d6908ce3ed87ed0fbe211c3ec87550ba626cc4da89b9042e08dc36241338b5a1f4c3e087c50ea21cbc3bc85ef04ce00d41e9808f0f7208cc0db408f85460794025808f130a04cc4c442338a4a14e429d87d50f8e12ec15386bd009a3dca094c0c7020e139427184df02da378428488bf025205dc27b87850e76013402588491cba1f7a0bbc7490f26013402588631cba1fb20b7c83109ee2082094c10709be05b42848de1117e031c2aa80cf144627f40d081290e6e1e043ed804d1cba208a094c10709be05b42848de11446284488080cf005a109c52c823702c6347c16e81eb02ee04e428b8a4511ca269a063c107019e00b4094842709be140c0f08525046637840bf9101117e284451189fd02de068412f82490abe031c37887730ebe0be411c8f848493284406788210fbe058c12487f6818f11d42af80c70dee1cdc311823701bd097e50880cf105e1fac0b1880304930b7484b40c788ea157c37b86150c462b5c06f81c5018d08ce26f8503030e1f043e287510e5e42c43e8803505de284451886f7046e188c54b41e189be140c0c381b703c21f143a887b90e5e42c43bc8035009626420f0c1b709be140c6f09139220222fc122817f1422288c52981a70fda1f7c3f587db07a208e475581a70d4506be26f8503030e00b4271853f096a150c2ec81b322aa199448f82d302462522083c02d00160024271847b09aa0f941ef81e105c2092408781070b7e14fa083c107049204e409d80ef046600b406582e1035e138c00488b708f613541ef836909ca16d40db853501f617ac2c7841f08aa115c204897508422d5c433424985c207840d7802d08f613541f28233020e032c2718009116e0f7c1b480cf09ca00142da82490dda171c79d80811eba1e443c684552061092623d84d507be0f9445b84e5000a002427182e905e60bc40a380810306450c38e81b70a6a097c42382e5055e163c1248ad10b310b9666381b70a6a210c3c7878701ea20da170c1af0313062409041e1835e08cc01681070196138c23d84d507be0f9427285bd0a7e163c0f080ff024107860db84e3001222dc1b4853503c20c4c16984d115062a0454283730fc107861fb866e835f0024016847b09aa0f7c03082f5035e0f94271853f0a4a017c15b80470466041c06583c3116e033c00285b505ba16fc2de82fb04ea07840a381310101078616e80cb0b5a138c004836901de04e40ea85eb08ae44dc37d81e105ca101c1ab82e083c307840f6873285c30b9420384af09860b841bf42f5801200b423d84d507be018402f82b7008e08cc08380cb0b5a0f9445b80cf09ca16d42b281b503b206ac0a380ef01fe03f423285eb05ca101c380845508ae404c89b830509860d5c257837d05c3126435986a085b306dc5398acb0a8e419c55c4233846600b400488b7000a0b64867808085b336e40a34233820e04ec077802d0196138c00488b708f613541ef836907ca0f0c27285b5044e3e042be84b51f6201846b8853501f61634211824d0bd6099c23b859708aa115c2d78fb90cf61c1c182843d23220e02083c23305e60bdc111810685a70b8419f877e84bf247c26887b8820f00b423d84d500120f7c11988b705da05240d58061000a0204098814505ee0bcc083812704bd0a1e0278a9f0c65097e016847b128a135438e800907be018407788b709ca002c00284df021e127c766845d068241c48098bc70b961c8a083c02d08f608cc17b8945116e0bb40a48009000a020409884d50e3a0f9488183df035601842718543028a03bc27285b5020e03f412f8535123e211c2df858f15a2092212fc4b30f9109363ba8ad30e9908ce01688b7000a0024245814185b20742067c02d019e168c12741239f3646b42f040e3800a137c1da832c8067137c28484e508f2112c22385910063039406a87be805b00c426a846301c600b4272800b000a137c2da8287017240c42cb803307da3c8411983fd20b6432420b84151e82089c2de83b90b8a0254091888110363634096c65f02823922091c2270246220c40a883d1dda0a6c2c08707025a17342e7852509760e5c42e412384ce089c091824d101a0d3482180df0c3a1102126c58110ae21c418b865f028322bc6a341239e8a1c14383864f025a110421f9043099a131c89985cf10e10256113876d0ee61d743b287750ed2160418b865f1c9100ce26f84e5005a038c01884d5050e40c40028141065e025400584831aee0d240c3802b086e0cc41a18f410b2e119c2c886830066048a0a0c02d05ba025426f84e501c600c426a90310b4a3ea479d8597028200cc3b98123090a1d940a685090ea2247c27b820d1f86085410c891508363612106d1192201) (q (ReplayFast.packedGroup 6 0x4cc048847d08f60b7486584d31296118c06785b500aa023c169818905f606d413a8525030e13bc0e79031089e4534077811982320a8414f8794823312fc44d854f17ea245c10b823702310626016812308fa11e4024808f09c6002403b847b09a641cc1b482dd2196139400284df05e20aac0a685c70066129409c845c8267048c26980491ec600b4091847909ca08342c682dd219611ec269894b08fa012403b800909c60934113818905a60af4099825f0b8a0db44b985450eee3d543ef87e50fda1dec2ca87d8849b00b4091847909ca08342c682dd219611ec269894b08fa118c06785b5049a023c09982850eaa1f6c3f787e50fda1dec3ec82590b02153c11c86c8850b00b4091847908f6134c4a582dd21961394106858d08fa0934047813305a6097c02484e30eee13fc2a0425f976a081c7748812849b1194092413389ca163404782d30265092615c896c848b1d7c0a78364841b00b409182dd031203ec8a681eb889e17aa099c2f517ea1f92094cbc500362a1a091c04909aa0f9c1f1809302aa262a083c75b1a35038e0c3815509ca404c4bd803080a30fa41f184e30a860f9c26f8503030e05540718107021e1de43e380510f71043e26f850302fe1aec83f410787ce0fa426f8503030e0f8c2948ebd087a400c042803903d6152c43040e389be140c0c380a90a523af401c88be8153137c28181870c6642c456e40658016002417d828b05be043a024c02d0092032c016847d01cd0126024806501520acc35282270b161192054c06500920acc8cf81071e6a019409881870c4a00b400484e30152135409180e301fa0f841ed812906d2107442540e389aa038c8188457029104a626a8107000a061c31280cf0012138c26f83e107b60da41969075142210740fa913482473cd426a8129030e033c002800909c6137c3e287cb08da048c1f083db06d21f1c19687c9060e28f451d83a5148504a60c3800509be440451887c521620d7488340a9820e3cd40328131030e189405481291456008c4f9413189be41148274129809201941598107019e04a41114123830e1d443e087d32162099c0914129830e118c26982f704a615bc07e87510f821f4c85881238492284207ec91f02fe008451f40a9886a01960248107019e00b427280a9057604a416e80fd031216442f0862900ca048c26a406589be0194099826304e9048e81882dd000a134c019844f089604c40a483b91da903f602480a90576041c016894901fa048a099c5630ac2091417d40fd805a00242718049025203fc49380a912920b7407e82bb020e033c2ea8133024d06ae26f850307d6061c246817f072504ce07782bb000a16b400484df0b6a06ac03083e107ae42e4881832d030e09d417d81d9080e107409941ab8b5a137c29c81b503de440c28181d903ee04cc6f0891f02fe08345088e5b101104ce3e087bf046a1f0a094c049146a02a6024810709ca1194054858f08ca00b423c8121084a414c0aa40a989ca164c3528fa505e60bc40c1862c8093041c06784e50012137c024805f00ba02a409481ab0b2604cc0fd853b036a156417880530a1104ce1698132835700b4272847909aa0e442c78f9a825302a4004804900ba017c0238107019e00b429c82b90a7a15940da81d903ee04a44a483d7035603ec0a3412989be141c169891f0ea21f043e887c50e5e11b412c83d112dd02a6004804900ba017c08380a90b9214f47c090ac815300b40478479200e3e047d8408f89ca16341134049811e089c054808f0d4e041c09480490332033c00484e309be05dc126858b03c2142479a8f810ab215bc29a83db09a21fa41b48a9f210a1e1a126c02d009206640bb80a9011e1a9c08380cf09ca002427185c703c216344a48eb102f70f6c1f08368811f012408380cf011e05ec16981330ae613443bb8beb03522ed2099c4df0a0604cc122c18704e905ee0478107019e00b423c84d502f610940aa838f03c105ee04780490332041c067817703c1023e0548107005a0014004808f08f213541ed83e112f6453479d84551e920202047c4e50b220b740548145017201240cc808f019e041c14282d309be05ec0b685091e8d05ee169825921f6037430f84cf033205ec17a8f35048a061c27782ef1766008c5e8424589be14242e587be8267137c0a68509018f247c33240498152041c01684df009206dc063813305da07dc0fd8145028e141c0d590d1046611e4865857301ca1992119c4d507ae06ba0ffc9b1137226dc48f827d0f85012605481070fbe1cc43bd85d303fe04a43dc87df09be012428487ed09ee352a0ffc77b108e0126024898082ef00b427185d50ae63c9c2a0847911f504ce04780a9020e06dc06381b321360bc40c184690822378488f408f8152041c2d680cf0b6a1d7c3b287290e9a023c3aa81b70a4a031c3ae8255053e04cc0d9909b05e217643b081830eea0afc3a885ed0d7a07a437e413383b207dc0f781fb0ea2437c37c8770818f0ac47c081b2811f1d9439483d30e9a16b402580c702521d446f08257011d04a61378f810305031e394874d009607940cc876507a616b43ae80c71bc21d44094818305d60bc40a386ed0ee6019c3b085ef011618047c1412985e607c4376875b0ec2081455e408f924a023a063c25f130608544c040a981de041c06785b5018e) (ReplayFast.packedGroup 6 0x22c1508f68835f13942c781af103a206c29384f3170906be0eb84f30e9206bc44741d796b62c9c10b8b8880eb1fc440188070e6606bc3fc402f89ca163c0178075019e0d6445b87f11006201c3fc88050fee05fc25d8527044101d67678051116e01d20d9c7970e5e1eec3ea87c70fa21efc03481af8542149c1e740c789c6401c29f4085810a3e4c0638085036e14f40c48031005a1394002800909c606bc1eb813906be171c16885eb212e01f40b840c7836e021429e84e509c6427479280c70b8d06be0048031000a01fc0e98085036e062429d818083130944016418182a201420b8c3d7077e059622584d482a30014767800900fa033c07d87bb0fa2152c3e4413992960e62063c02d036e0214063897705da17ac2d18031000a0adc4b6800903de01f432080ef03ee076429d85b5194e12841288f2300a20014767800900fa137c19684070df600bc2a581338f7603ee0bf8064818f031c07d8085036e14f426a83850266426c17b80ec826700c401684e50016002427185c70212129407680e705d611542f540fb818e02140db88c50a763e4c23480e989be140c0c386650c4a05fc45f801b13f9031e0db80850a7600b426f84d308f211f423d85730a060b4c7b18187018d02160db80850a7207ec812909b12ee0ba417882b1212e13fc27184e50b8e00c40168005001201f40748369086213541df844b0bd503a601880090016042401684a51d6217ac223845509aa03a41f2856105a6053431281fe81ab00bc3d5873f00d21fea042c1b709c614fc15c8249005a021426a847d08f6049c0d74085836e12d4271853f057206cc8aa81f703b20bb4018800522860024124807d0a4a0f0c26980851216049406a80fb022a04cc09c872d0e661d1c39a814b05860d642f88164827300c40178525005a054409c82c300d21df43f888030ff60a7c12e88b7114213d43fb4139806200b42da87b30f3a1eac2f888b7046608d438f879e826704e40a881330f661e6c3ce85f106b20b040b2c25d052e05942ad41398e5a03c4395413381e2423208ac7a10e7201a43fa40fb836e138c29f82b9024a0bb4485824901c603ec5328b1f163a09f43c18739009a20da07dd15503ee03ec38e866281f726844cf89ab04fa424a071cb09133205c458340d58f2e1cbc3dd87c70fa21efc3e1877900d20a5c07884bd009a3aba067c02f06b21fea04bcb8d16f62d447d18b2a810b06dc27180490a7d01d6408843b13b2360a032c663134d014626f850700a205fc6018d8280a3137c2838005001201f43cb872f0f7642c462340498062002c00485bf0b7a0442018c4e3009200c4042894d01360f8c02881b7049214fa028c075009200140168031010a026c1f184df07ce0cb426980650b6a3cec077849f01fe116c065813b03e603ec0284085806201940248009010a13541f1809700c603fc6e4409780623cec024805500ca16f4016808500ea137c002804909aa0f9c1968065093e116c06583e907c6138c29f8d730a06038a042c0311f1a045401640758062012401683dd09aa01d40a1844d077d01d6024803107ba019425083bc80cb00c4024802d09ca002c00484df00ea03bc03283dd116e13544a5847908fa0ffc04d8085059e113404f83511d863e4c0fe8f810a06164406a8722810b00b4024803100ca0f7404d84d509c6015c8a28f79089a4592032c07501de00c4024802d09ca002c002800909c6137c2da806508ca171c16782dd019607cc04284d507ce0f8c1f4832d0a7e2ec4031805180a2135a042c03100ea019416e802d0016002423281eb059d0196271800906da01d4024802d01f601941f1805709aa25244b9847b1e690196018804906a201d407d82df00623e34024802d2062113c26a83e702aa049c01682dd009200c40f984df09c63e34818844f09aa0f9c281845700ea03ec16f88c30b7e033c04b805500ca075c0c385e1020e15f4042842d01fa44c414941238a3a232203acf3b006301240168123026600c403a805701f6453408ac44f206101d601680cf009201dc03a8123026611f423d80310b7e16f416e90cb09be001419684d3129611e423184e5001216d408a85030a1204c429c814d0b22018c178821d0d4a03bc09c8245031206043b5875b040d0606272859109c600241b6814f041a060442d420d922e2fd406d80b1146628bc51683a5102106064338875030221e20c4c237122e204c102883a822b012403b84e3001200c42de836d0b7e00b4091847d08f6134c4a5847908c616d40c381150fa61f143e487510f961f0c3e387cf0bde053c18383571c0638c413e8dfe822b00b4091847d08f604cc0c380cf009201dc03a8091006216fc2de82dd2196137c002832d09a6252c23c80e5123e089c15a8f59036a35cc2b781070d4a04e410880db01f9041e86f8106806300b4091847909ca163423e847b05ba432c024807709be00141968227022a05342848030822b00b4091847909ca1634113818908fa11ec16e90cb09a6252c231804900ea033c2da82f104a609d40c384ef041a02e409c86a5051a0b4c31b9133097e226c1038bf5042e0452106c02d024611ec26f847d026611e4272858d044e033c13a81870a0613bc024809105ba432c269894b08c616d48a680ef08ca0b4c2b581190a4a073a0c4c02d024611e4272858d0092))) (q (q (ReplayFast.packedGroup 6 0xb9c68d863d046e04da0d8c54b0fe606b610282270fe1055e42087f50a9620e20a8c02f09c62c5c5a88b2b171a09f47e482171716202c2a085d90449025e26f802d008e00c406a811d005e140c0c384df0a06019407e80970247089c07c4097812e02661ac86671c45025e3fa90f3040a3532023c00900620014041802f09c6137c02380970132048c2a182d10b7e0a3417982f105520ab4031815102ae140c0c580fd031203e41ac900321e636020c4c1d7018e1fc20a8c00900c6001404180d50a6a29ac53a8a6514d229c47e48a628247002400280831f4a018c4a680d50a6a29ac53a8a6514d2298c7d18a6e8133011c04b800900620014041802d0132135423c847b1e6a0e5c29284df000a00b423d832d08f23cd423e802f09c60b4480785bf051a111c2a082f305520ab42b682d309de30240e783c90812219a04cc3e307be0f84168828d2172054417982f10315025e00484e3012d011e00484e3008e025e2e2836c808f02641b784df000a06241968277001200c4041802d084e002c02a809701aa0f8c09184d5027211e423e8057011e011a091c009000a020c26f832d00aa025c06a8123055e178414682eb05da3eb407c81ad1d8a0272091cd3d1ad6048c6ba41ad842e008c73c40f98fe22044037879c812f025c58b4099800a00240188083005e138c04c80f90bc2150c7d28063129a06b207cc00900620014041818909c60da426f832d01320a34175802f0a8a3e940aa800909be018c16c853501f2253428380fd07390266017800909c60bcc15782ad0a8a018c16c80990a690626017803103660bcc1568189036106ce0168031005e0a34176847b0d4a23140d8404781a20b4c02341b180120014041806302ae06b606a853514e5011e6008bdb17da2e7c0618aec805f00b40178047023b11ec8724085847208ec62e40658f3e209403787f280b31b3c6028bfd176e2e5c2cf8bce80ab2d5c07987fa808f011c16d9096808f0214017805902aa07e4018800509be011c1a8809f00ca06bc28383dd065a01543fb88030f76245427a907f0dea387a02ac3590c0e014e3e4806f0f2d011e042802f00aa01640fc8047006200b426f85b50482135423c847d0362014c284811d123e0b4c04782271ae614e425a411d82aa1de43e587510f8a1f1c05583070365014e23e847908c605540c38053061e06bc27782d30a7215ac47f8525039e06cc08e8855035a215a0d9c1b317a1047647f9089053e047425f862f060e0be48a388628367302c0e38be2836301640aa819921ba1fe43fb87fd0eb20c1c0558fca80cb01640aa805503f2001426f8351013e0f7485f832d085205fc3fb87fb1baa06bc3dd850700ca05e483a41af89be098a0bfc4df000a0cb40c2805f01c20cdc5998161838e2d12070cb35038e2d1a02fc8530a96212a017c085006200b4272800b000a002426f802f09a611e423e847b129603840dd807d02fe1424281813103ee014c453856b0b220bc4135805f0d4a0344314890f077a0354089816101e606140d781c7046e081c41441af802e2cca0c2c99f038e26720bfc005001206ec03e8187173a014407e8359018d0386016802f08f611f4269894b08f2137c0bf81f7030e014c187850305d614e42b581f5100e149439987f70ffa1d643f8803501c105fe26f85090c4a387c26f850901c607bc2b680fd82fe42c2071c7f7100a13dc3dd4075963a071c58d402f805a00bc29c807509be038c45b850281f72d4c0e38b3e81e703cc0df40e380ea00bc29c84df0a060024271802d005e16f47ce84d50b7e00c4002807f03a6035403a82b90a72021402380fb05d63cf407140fb80a63b3a071c347066613bc17b81b50e3a149418786fb12ca03f203ac187005e14e4042802d00ea038c17585650baa3c740c288b71d8a0b6c002860702fe00c4004807d01f6387c2df82d706b204547e187f3040a1fc20c2c031019d038e03a802f0a7200c484b80e3019d03f639a91130e962d5a071c031000a002403e802d116e135430383d701c6198c1ac8733006e1fda071c15501f901d601782b90a720214023872f01c607bc03a81b481c71f441ea81ed00621e5c3dd80690116183431a85bf0b7a1f0c3e784c501ee3352063cb3b170e071c5a64075805e14e43e8872f00621e5c0428047005a00140048525018e1eec0e9806700fe01d44b240c78fa21cbc03489651eea152c3e48075916e42c2017c085008e00c400280090b6a135401783e11f660f6c1f2805f00fe0adc0da85250ac2074c03a82eb030e033c44887d50f8e1f4c3e287c9018e17b42399124819f0024002807f03a6181c067866300ca266c0b9899c818f1e5c39787bb0faa1f1c3e181df00d20a6c1e74075805e021400484d507c2017c15b8031000a0f6c03f8fb3036a074c2b0852507ca137c1968047005a139427185b503621c240c282d10bc6171c22c849f00ea1e5c39787bb0faa1f1c3df81df00d20a841e740758012001403f81d30c0e033c33180e3134226b44cf8727133900be26a80850062001400480c70aca00bc0c483d700fe07541eb90b9030e0602017c085018e13541e18047006200b400485b500be0adc0da81d905ee07dc0f7870903660014004807d09ca3b3c2c7802f00ea07ac0d78863101e13cc0eb41eba2061ecc4458747103222340a582c904ca) (ReplayFast.packedGroup 6 0x1423e80d100a9014645b84df00a214247ab4051916e138c26f85430a0e046407e83dd0a6a01445538ac7156a02a4090c1a30d45046626a80a108fa078207dc059007600b402388b7005e00c4002800909be16ec0c3853500fa03ec60c818304de140c1ed84d5077e0ef444e844b1faa0b4c545812914f629f453f872714ed03ee023802d116e0bdc0a64059807600b402388b70062001400480590b76061c07c807d029a00b445b84df05e204942818fd507b60ef207cc1f121c6060a074cd3d038a34aa04bc1a90342389a02ec79900d21cc202cc02d008e017401d88b7005e00c4002800909c6137c2849181012e01f402c82b3057644342a281a501fa01441ac818880b300ec0168047116e00bc01881251faa016204bc2db03a1022e26a844b077101761ee906c80b3137c28480050012138c03e83bd07b606ac2a180fd00a203e42f0818906b2443201dc02d008e22dc018800b00120f5c4a5803b00b204841cc835f0641016601d8005001600c4016804707ae135423e80d108f222dc26f805700b2119c0a686250a1200cc4e3879d10121efc3ae80bb1b0d0166018800500120bac17b86ff00b100ee002800b006200b402383d709aa11f4068847908c622dc4a5802f001216d411382d300aa01740778109121e042c2e0835f077a04e41cb803b0a4a0a2c0c384ef0232073a02ec02d008e22dc1eb84d5000a002c018847d01a2015402e83d7005a22dc4a5839906be089c26a847d09ca138c2dd814d01d20bac17b82f1210e0a342e3405d805a0f5c26a8479116e00bc272800b0012138c26f805d03fa053417582f1051a061c281856b210e0e342e383b90d0e3cb202cc02d02e217aa02ac47908fa089c169842709be1424019891f0f8201645ee40478062011c025c2db0f5d011e0178031000a0024041804701de025c02a80fb0fae1e6c3fd87f30e66052c16384cb0796079409a863b0c6a1804045804b0efa048c07c87f1053a095447c893b1272085c49b41238fe61e6c005800501a21d640b180bb03422bda07dc097008e32fc018802f0b6a03ec13b8009000a020c0d8807481f70024002808300ea04dc07d80f301de002c084815102460acc112826f01f2041c0688113031e08dc05d8d1b031a1e62091c80b10221e7409187d881f30acc81e4055812e011c65f80ef001200c40028083005e00b400584df0b6a03e40888487023a0cb402a81ad02c201d20d6c7f3035a1fd20b0c4df000a04741968f9f02a205846ea8ec7166d058608e800b000a08dc08980d108fa13541f181550046056e0b08b6a82a31e7c3ed8825103e048e2658299031a2fda07cc009006200140418047197e025c077800b04ee0a2407c825302a2048c81e80d102c6056c0d8c0fb031f0024002808301e63e7c772415b801200c40028083001603440b1802f0fae1e6c3fd87f302b620143ac84cb0bde02ec4b8819f15ed058e58d8b1f00ea4354579415184ee002401880050106011c65f80971f3e054458e80751d69054607c8097001200c40028083005e04dc3eb879b0ff61fcc0ad880521e60a7426585ef04e625c43ac413781e6085c07d4123806200bc3f888110f3a20243ec881b02960b1c26581db0bde335431a88f9054a16fc40e40f9812e011c077800900620014041802f1f5a0a2c0fe820101f2048c07d8075042e206440888091fbe1efa03ac075165503ee07d8b8c82471f5c3cd87fb0fe61fc43dd880302960b1c2658255053a436c31a813481f32c7c07990f30fe1025e0238cbf001200c40028083005a137c06a809702ae015204bc03100ca025c1028122812f00c403280d500120014041802f012e1e6c3fd87f5058e056c0a8813704a609547d680f882b700bc3eb81e706a2200a0a8c7d7053a048a09bc0310f36132c0a5802d0b7e171408e8807100220143fb85ed09620f1c239821e812f00c403280d5008e32fc017802d000a137c1ac82c5012e04dc3d5879903b605443cb81631b960e9c6e18157823a0cb20a8c02f00621e6406a81fd0516094c139826f0f6a1d3c07c85ef029e11dc14e867f05f2403c2df85971dda1eda09bc3590062019406a8009000a020c01784df00de1f8c1a8813702a2027c0c383e70a05054626f87c90a0a058c21d8dd6826f0d6406a81fd22aa1f2407c816302b634aa04bc1370f41011e0048031000a020c04b804706a2035209bc06f1071011e04b8047001200c40028083005e00b400584df026e2c7c0798b0d16861f5c3cd87f501ee068c0d0880116ba29ac48980551d62129419683e50d0d04de023800900620014041802f02ae04dc0a887d70f361fec3f984cb040a1fc40c78b0b01e217f43be418f858e052c14c827d16122c1c49a8135045a066c681415182a209f40e38b0882a32c7400f8ae6826f1fd441c854d225a071c5a98ee51639025e023800900620014041802f012e06c40a8813702af2c5c5a88b2b171a09f410b82090fba1fd476b818f1dcd04de0ab81370fc61fec412818d040a346c408816304de1f220d8c00900620014041802f09c62c7c5af80f3161a2d0c0ab87d70f3603dc0d1880116ba16f42a04151808e025c0048031000a020c017815102ae04dc3f187fb0f5620940c6820516162044078822505661e2209bd10303621ecc44587eb105e200c0a584cb058e096c14c81db031a)) (q (ReplayFast.packedGroup 6 0x252c02987df01221d52029c1dd005a012c23d80fd09be142401d802f02ee134c4a58097021e41fc48a80530346287a04bc02d0096440c018847d015200ec27284790b1a11ec231857d0f4a21543b282c904ce16cc38885bf11ea0a6441a4053a0fe1bd448a404f84fa427c0cb404b807600bc018802d084e001400484e309be03ec04b804f0096014c1b48f2709aa0fa41f28061065a05540918ac1023204746ae8ad90c660e9c3e4411d90b21ea4035873c82332b04271800906d204740d481a7023234da091c7990fc601ac398411d89c600241b48ac1153e2b641d3885880a723ec025c04b009f025c033805301f600ec017800909aa05dc1ee83db07ae01840e987bb0fae1fe440187330a56013c31941198a1e459a04bc05301f600ec017802d012e22dc26a817709be0f6c283811903a604ca08cc3d702aa137c1ed850707ba002403083b30ca604643dc87df067a1cc208cc4df0a0e00240308ac1023a04643e887c50e5e1f1c88d8339009e259208cc1550c66357408c411d82aa137c283800900c2197408c82870a561d1a08cc15509ca138c26f8849067a1cf204bc1190097014c07d803b005e00c401680050012137c26a817700960f7c1f1850700fe033c0e987ba8097001400480970096020a04bc4e300120da400284df03a61f5c3fd87f9100614ac09285ab065a047404b411980a603ec01d802f0062001400484e309aa05dc1f483e507c201fc0aa836903a6025a080cb990342068c5384097801201843dd87d70ff20a1c399405380a6135202ec2230b21014e00480310376001402e808300a601d407d803b005e137c0bb809707c20f7c1f18507065a033c3dc87c90fa204e4091854b1f4e29ca04bc00909c60da404b806107ce0fa40aa817f0851025e03a81bb026e00540c2405d80a606ec07d8031005a137c45b84d504820f6c28380fd018d014e02981c501d20d6401d802f006213540bb8ddd03461e6402e806f07ba1f8a029c0e906b2019c0dd80fb007600bc018800909aa05dc02983dd07ae018402e809705b1014e68d80e906b206ec26f80d500a60f9c1f481730a0e388a07dc119037600ec0178031005a109c005800909c613540bb824101e603ec09a8f511f3a121c250814b00ea04042a4815111ae2d2a0a8c1c720322ce2080cb8b16a22dfc0808b168297002c0048f5101e606ec01d802d084e0d64074814b0036008c16c917d1c09052e0e28dcf19ae3774080c3f502020652074c35901d104d6018811903761354120803b005e05dc0168009026a22dc1ee83d700c205540a5805d06b2151c04b8d8b034e34f20a5c1bb00ea04dc02a81390fc218141bc837b16c904e60d081a9169d04d607d8031023206ec26a8241007600bc0bb802d001204d4199811d07be03540308075026e01542a587e32226013c42c413797162dec85382d8826b03ec0c3855509be140a094c337066a22aa07dc031023206ec26a8241007600bc0bb802d000a002426f8129026a04dc28083db07d2055419680d500c201d407d87e10fc618148ca8dd500aa071c8538b4881f7048c42c80fb0e7d04de0dd824100121ecc3f58861026e22dc1ee815500c203ec3a34137800a137c436806f00ea048c1968347030d04d60dd8241000a137c79183e107be0f8c43687eb065a03540918074825300ec017817709aa0464018802d0016001400484df1ea204d41f08ea7025104d60dd82410012138c1b488b707ba0f6c0aa80610f661fac3a3886100d2013c02a9194823300ec017802d0016002427180f902323d4426a8177026a05ec401413589aa00243eb81350ff622dc75383dd02aa1fe439980610a56013c7f141358aaa1354002800909c6137c1d0836902530f7c19684591132061a08cc02f01f21f5c01d8031000a137c26a8177048204641f383e307d20f743fc88030ff60cb42958125824a04a474483ab1d0104a61d683a71d1904960918b28823309043eb800509be046479183df0ff60354196812316562c941d28b228247048c5a381a316e1048e09181a316a20e945a441239f2e2e2a08cc7330fae002403087f901f605541a5818681f7013c54f8fe28153052c0a7874e80a3014485e857f1035022e2df87c280c7084451b80bb1f861dcc3b2823b046e078a028c585217901261ee83d707b606aa01dc02d1e7e00ea023c2190d8500ee0178009008e00ec028806100c60f7402483bd1faa00b435282e922c101260168047005e002401d805100c20f7426a847d00c622dc02482e905e20acc0a680330bd50126024808a812324f43a9408b808e00bc004803b00a2018401683dd00c61a947ea808b0bd50166002800b01a21e7440488130eba02ec48b404980a200b402388b7005e002401d806107ba135423e809104c20014005803101a211e403184e309be0bac112814d0d4a00cc284828b121e3d5c0838543009216641089183230a18c440940518b6a00b401780470076016402881d300ce3ce429a88b702aa138c11380a91f5e0b4c23e84d501f60f6c8ce88130a862b8c4078a9f214903ee4ba8aad04362a72054c2270a6a055453e8a7f15122a1c53c8a810a2e25d477387d90e6a20343bf880f0d5e0a8c0d1819b060e0f3c2c4405586b2299c0e38a6880a3016401d802d008e22dc017803101f6014402a84d507ba0f6c10140558016) (ReplayFast.packedGroup 6 0x42ac83287fd050609ec58680d507c6026c02b81db100a1df42ff8758852300b425383f71b663c0445b87f90ffa0c1c3fb404b853600b4253817b09ca002c00484e307fa012c1b48291054b0f648ac429180960a9c0c78155004607c2025c02d000a137c14d84a7001613941fe8e5704660a9c0bd835f00960a440fb8fa705460a1c09981b7035243aa148c02d000a137c00584e507fa395c1198417044e0a4482142a3805a07dc7d38287026606dc81f41a1805a06840d181331ee20a1a14dc29b053f00b427284df1fe6179214dc17b0012138c7ad802d053e0a6c150c1650bc90a7e271800902f60db445b8f5b1296109c10d83a1031e00b4114829f19be146c75d429f853e20fc1418f051be10a7e24a8fd91c650a6e0bd821b031e00b41148cf50466390c24a883e84371394005800909c64544200417b831e00b4114821b02f60a7414d829f19ea428c6f6429f801600b4149cf770bc905ee10d802d02f612a4151421b843600b4272800b053641ec45b84a905260ffc23c84d507ae05547f8821b09ca002c016829b20f622dc25483ff08f213541eb81550526109c1d0818f063e1a2c34c88df004633ca14dc18f02f60a8410d83a105363b1a0bdc02d095608a467b829f02f620fa151c02d045213940058da91c820a7c6688f7718fa093c7298243103d086e14e821b00460a4a14fc18f19ee0a0c6f7429b8a3614646f7428d831e37cc1418cfa8437086c0c7802d045233cc71882a31bd5086e016821b1a9212a414d421b854a00b410d84ab002a0a4a10dc18f005a13940058f070832089c14e829308020a3410d829f102e20442db8357103a203c2ed838f12910a7601684a885230a9c0c78fed05060a7414842a7805a374469942a5831e00b411489e1143628bc151c4a921450a86248849719f1086e146818f005a08a410d8df921462eb214fc18f005a08a441f880b092e0a7610d8cfe8537063c0168229001633dc6f78283107e05ec82c8bf9044e394410d880a8533089c016822904660a5e096880a8527063c0168229197634cc8518d48851b063c01682291752428c5f0418f805a063c6aa428b89ca002c002905b08920a266bb80d2850f0a1c1448e2919d50a2613f827d1a250a1e6fa8e61050633f2142cbe7003e34e213ac5530e2a1682133c02908a645bc195426587ca17da12fc52120d641542a1425d87661352129c253039a072c6cf4253966e071c5a4424d84a6093212dc5f70ad109666d081cd1f1509561f4808084a710541a1830c849b41dc26a4249a0de035a122c4db22e209142c64025804a23ca119c2331bda3fdc6714233849208cc1418e4a849333d413f8d0a848b0ad42ef423589da046e2bc8ff281eb0a9c25880f51ede18ac08d4233850209f470841d7888a45fc0eb834102a9075e22284d4837f06fc0eb422d868e13520abc043004e055c490422587220552110c1a30ca108361a08f3482a7148c83b802700863afc1db8e4f02a612844bc820d014104de2758345026d028649080a111de0bb4305421f805a13ac181421d808645a210bcee31f1e0342106c029076e0e0c195844d09a9080e20c8572840313ac20641ff9f7a27d20fdc019003600444d941f7870a13520f9cd0703e307c4141827f19e507c67948ce083df09fc06141eb848607ac75c41ed939200545e441eb89fa16820f3cbaf0042341209cca1b134207145044101820229a409c8b1c83cb23148a941e3892e1c5a0f0c5111e1d05de0e6817683bf032c0a241db88fa13520ecc7bd0f76003a0ebc301132d07561d581cb1e1507462d3859c839f3e3c2518110837f000c1c58f03201606fc33583231e8245ba0dfc0030dba13641b1864a8367004c4c1419b83362eea0d8cf0322b2402a0d6cbb30357006454c41a7802627ca0d2c343088a0cba0cfc01313f1066e00c8aa0832f004c50341958026276a0c9c01f1371063e00f8c068313007c5ea417b82f6396424b8e4c82f7124c24a8e5482ef182477741639d4219547d041618a3a227c2fd869e82b708dc0754151803e303a0a5c01f17c504de81b8502826b04d40ad8b32826b366c0e281cb1b6d04ce55f8a91157a0a0456641259ef616aa024c3d9009102e605c82e2814f13a42b84045814e0112091c40b0b0d047628c8eca82330f4c30b40b98172336a028c40300a1043e288819281f7029c185409785aa452a045c517205d012e23f88c48077028c0694031800600be2758b20805b1394016803b009611e42c890cf00761394016804b08f216342eb8591005e05dc23d847d00621f5c11187f70eb209bc82287bb01c600e407d403180761394016804b08f216342eb8591006209bc111405384b2099c4184031806200b4025847d015211ec231803b0afa00bc26f850900a6112c2268f65049e076c045910301fa025c3cb87d30ea21f0416482670b6602ec3888c6f1882067c47a4097807600bc025817701f6076c016847b08fa00c40318039012d03ee25b89fc80c7093c3a780630ebd024603187a48117012c016802f08f6137c28484e5007611e42c8817709a63e042b74053805a012c23d84df0a1200c423e80a90076139423c858d005e05dc23184d30afa159c88180fd00a61e5c3dc87d30ea20b240ed82670b661c4447a82990115014e02584d3005a11ec26f8509007600bc0bb856708fa)))) (q (q (q (ReplayFast.packedGroup 6 0xb411484e50016416c26a83d907ae055406984870952467402a87f5009a01b40748b1c80db085403688e117d90156025802d01ee4032026c065233a0f5c1ee802d04521ce441b880b0fea17f43c190bf009a015456540f7805a06e2069c06509ca002c82d84d507ae00b4114800909c63d6c1ff80d32176062c09980f7117a17f41388f5f08621e0c3bd9041050d03de405879d01ee205a0c5c04b005a08a48068d431a6e125c41f4133809600b4114821500da0a0441f849717c901b60168bf280cb04cc036804b005a01940c5827d0502386c0f88b5483170194099806d03162c2c67281f1875601aa0dcc02303e5062e0dc806c80cb00b409984a900da21ac03281b904dd0196016813309520194435806d0096139400583ff0802062c6788b1919ba07140e987fa831700b40058005001216dc4388ee3117a209c102881080cb21ac099806d00ca012c13e80f704de034c3d5413380da0194025802d0012138c1b4836d03160a341c38385036e04cc14387e303524034663418f85222d520c5c4e300120db4032828d09c600241b4806d005a001426f838707c20e141ef832d0466074c0c581b700da1f5c03583ad0201062e0db806d00d60eb42a581010fd501b6032802d04520024271883903160da41b681d30fea07c41468387070a01b40c7428d805a139400584a720b61352036c199000a137c015800909c60da41c383e3070a0f7c036843883e3076c23e81f7070e0f8c0db87390fba01b6036810083170a740058009005a08a40028f3b0f4620e4032883f03e211f426a81d30fea01bc2f482eb05da094c1ab883721720f841f183df03160602129c25316f507c60e9802d0452002c2728401107e09bc07980c38fea071c06140d389ca002c0a180cb0801019605c8064818700b411481c5162e2dec8518b8e817300b400580051e76034c04ecee301a101ae025802d051a09f413f8d1680cb027401682290016001400480c300ca1d8c03584a9107d01ae0058009005a08a40a180050f4620e403587f500de02e45aa8b0b092e2d2205cc02d045220e40058009028600143d1806b0fea01bc24381f10536207c05d80b921462bfa14dc02d00161394771840083e320e43fa806f005a2d040e38b8e80d7121c0058009005a08a40a180050f46457c145881f017601ac05cc04b001630ac05c8af1074e3ddc614406ba1761a943c140658186050c04e804b005a002c0f8848705320194145806b1a3608dc412879f01ee339458583a704663ddc549406b80161394243840107fe11e4025802d04fa09fc6878b1919ba08dc412879f06ae01ac41190f10e6d019614c84870286012c016800b054609f413f8d0f1632337411b81c500ca1fec14d824e85470a6400584e5090e10040a1804b005a346c11b82a305022c2c771806485470a640258d1b046e121c0a1802d0016386c5aa8cf100ca03dc12787ab05373ddc1d382328533012c016829904fa0a0463b4299809600b4611827f186507c60a1809d03e22be414e886b0f62074c037880083e3027401684a903e10a461408b0a851b012c0168ced050238aa145cf871ff907c60618143005a139400584010ede1ec405d8ee31059030e04e814301e600b4255804b0452002c002800903e220fc3d1826f01860a2c24b8495194207bc5ba428b8516124c5c1812b19550a2e5be812b1949030e0168229095620fc13780f300960a2c61980c316310a2e1458b1303de30b2145c4911856030c588426f805a09446738cf084a3384c016872083e300b4255804b037207c41408e1b1c4231dc5aa849302561ec20f8c1b901e600b4255804b1a2233c46118ce51616124411b886b0f6220b40378f87212906e6025802d04fa09fc31f8dd081e700b4255804b0452334c68d883f04fa404204ec02d0012138c1b684a709c600241b4809d22fe3e9c4c540ab923e270c4de917b1375027627180090516050c86484d306d200b427280ab082e16442c68f81056a177c11189130a6e09bc799809d030102ae26f800521920cb4016828b015608cc269804b044e03cc821820502f63e1c16b824b04d6027c31289c682f7382441240f3844e138c004836d0516050c01683f7088e03cc16986a5028b0ba42f340f3849e089c016804b0d9e1e7c40481b9183a258c77440ab89be0014864832d09c600241b6804b005a08a400588350ec620e405582270532202c18b883d07ee111c41d824f01621b3c40f40ab89a6012c016822909ca002c20b915d1076093c2c6881f146a1b3c055878280970a7c02581bb053605ec01680050012129c1fb81f106be03cc041808107c643c40ed8449028a0ba4175895104460942079c0f3009509461698be1179e071c60041f182f60a6c01684a707ee002c02581f122ba179210ec4df0a06061c07e8625146107c6271821d01e5063e0db87dc809700b4114804b01e33c043fa409b89be03e4284404b854e0a6c0bd818f005a139400580050012138c26f84a700960fdc78381f105220da4128832d0466026c549915d088e0a8c85c83350519026e004817b09c60a6c025818f09ca00b4253800b07ee3c1c0f8829106d242ac00290650f360aa466f8b4301e203543be83e300ae026a154c18f09ca0a6c01684a70016012c1fb8f0703e2137c0028291001205ec271836904a20cb411987f7066e) (ReplayFast.packedGroup 6 0x2864504407d8fee002c002800909be076428480e30072284203dc0e90596092a025c4270742012c0b3816d119a01e43fb84df01ea1d6403d80770f3602ec284821080f700e423a814f04ae019c024802d000a002403e8733027a0f4c0f4808d0c22185431080df046e08f451c8a1b125e0b9c14a827b051e1fd203cc02d1e01012e025809b00f603dc00584e311a601e407a8a0d01f2189207bc4871a360e8401684a301a6369c6e3902b1b79034e222865280f701ec024800b01a6040a04dc04b005a1fdc04d87f301ea1d6407b83b5054103de6298a0d017600d43cd80770e6503d6016847d01e72514078c2eb0bd103a601682eb05e20a3a069c02d00f6293a025c04b005a3c0485487f4817b0bc4125404b8096026e0168ee2809709dc025802d013611f426a83db07ae055405e8f010fe502f606c823709be251405e850304e60f1204dc2770096026c26a83db07ae0f740aa80d3017a06bc31240d389be1fcc410875f0e6e03e401a87c10a0e41d4522409b84ee012c06c847901a61fcc410875f00f2026c39b8f1b030e00d407e8a4481a7034c03c80770eb202ec3cd40d9805a31ec634827f193d034e27280bd0c4a061c098809b0fe2164409640bd945a08dc4e9404b809200b400584e311a6194c1da844502ca128c23e824f020601ec03b87f70eb21fcc39980350911012605e80150092012c01680c3a01a373205ec049009600b451489ed13bd023e15a808e8173001400483db04a9012601680490bc902a60168005001217a47808d7a80db120480f406585aa17a2024c02d00920192034c02d00cb139426f8ff2809b3fcc1274049805a08a4078802d1dc606ec024802d045201343b0847d00ca0b740ef406584821352026c02d0092002c00280d9009a034409f85e8809b00b4114881f00160014004804d017645343d140559b76008c697404d8096013468d8c5d1f5630d4025821517250136025802d009a071c63b8c370a263b94639806500aa008c6334065805a31dc611822918da1254253883e80ab13940059078809b10146224049805a08a400580050012013405c814300d21d8c3d18049103e02ec0e987f502260d640548bd6809301a4016822901720a2c3fa824f00ca015445b883500920024271817106d6055441b84a707ee04d4035c307107501a602a84270172012403283a1009600b414c806b04fa01a40368237119a08cc1d8816503a64082035c0b905320154213804900ca012c0168d1b046e02f40e9806b039a3e243f98233049e0ec40b240bd809600b40c740a9838a31c202ac0b900920134032804b005a08a4272800b000a00246bb80a900aa0fb410d83fd090e36cc1528155017a1d8c41e87a3106e025c41a846b09920f340698309192e309c6288afb12aa146c0e2804f1ff2030a069c0b90612319a061c4bd1ed502f602480650016139402a83fd054a00b410d8db302aa00140268d77001207cc06180bd0f520c243d340bd805a0194024821b1b6605540f980b90532013405e876706121d92061c00b00920194272805507fa0a94016821b1b6605540f9885d0612213a034c04b005a09f403440978016001400480970ec5015603280c3009201541df40c187a213c475540bf817e03043b640c3805a139481685e48173013405c404983a6012204bc83d017a1e8a024c065077a019414e802d00160f04149804880d3025c03640498092013403283dd07b20a74025802d0452030c1378069107e1dbc4288745006a28a2061c0f3009201941ec83d702aa0f6c1ee829d005a08a4069818b0185034e14e804b005a08a413e8841107e03dc41b4049800a013403283dd07b20f6c14e802d09ca137c0a1814705d60bb41e0818319a2141c312804901fa06645258a5114b6288c0b089e8809b3cec026806501a6074c0748cb901ea0f641eb81550046338207ac00909c60a347ce848109063cd48d78ce081d3034c0268065009600b4272800b022a04cc03680970f3603d482d821b09aa36cc1ec81550ff203a43fb40f5805a37441aa800909c60154146836b034220043eb84c51dbe1904403877d003603d2099c02d04521fd40e2835919ad0456026804b005a08a458c8b0904fe06e43fa40d3809a00b411481d302661fd408a80d3161206e60e38b1681a7074c01682290266034c0324115805a08a4032813303a6013458580d3822a0f74069413380ca013401680d307b20f5c0aa81f3235e019401680d307b20f5c0aa813303e5062e016815503e604cc034c29d161609bc3d8880100d21d12099c0231ba1025e13f81c5163101b6025802d2022346a026c02d04520134025827d00da019414e883f01a60f741ed884107b20f5c0aa8837012e03de39c802d03a61fd408a813504a60dd41b98497218a2d0204bc06500da002c0a1809701960cc41e0406d9e76012c026827d005a08a403284e5001601b482d84d507b2086c6d98155233a1fd409a83dd022a008c03a406d80ca001426f805509aa11f42419196809b0194026806d053a0944069802d045220fc1ec83d710a2055442f80e9861207ca069c00509be13541dd847d09060cba036c04d009600b402a806d09aa12042418f3503e6005c514406d809a01541468d1b005a08a441f81d30fea01b424a8e951c5501b612c8e1c80ab00b400484e3094e3d6a026c0650096)) (q (ReplayFast.packedGroup 6 0x2cf40b9804c80a70cd427a804b00de1eca028c1d309be141c0028033065a1fec40187f70f7613d401acb77006a3a2c1d38e86806b0eb41d58e7e804b00d401c84d300660124016800b0012138c029802507c20da402884550946015a028c02d0bc9009601a80390092002c0048059004a0e0c1c880510641009601281d3006a00cc01c805907c6035426984df03ca0f7c024800b0012016c08880511f4e07dc0db81010fae1f7c39887eb02fe012c094813480b700b48544059806a00e426980330092002c00484e306d2015c028c053005a128c22a85e4804b00d401c80330092233c01287af00a2024c1748f4c80a700d401c84d300160014124404b81c22dca01ac4df0196032427285a5006900e601c894100720cec02c800b09ca0ff4019800509be00ac01c804b09aa01b482685090b1a014a02cc1db0071015e08880e901d901460288033059a05043d7405381ca014a028c02d00ed01360198b2b00ea2c9459183a50ff500e6016803900ca00e4025802d09ca137c02682270b1a135481c8f8e809b012c272858f0072137c26a80350b4a40e402883111ac100e6024802d0016002401c810b02220ab4168828e8073012c01c894909ca1634188822700a2358201cc049000a00ec01c80630092002c00480668073012c01c8049000a00ec01984df005600b4272800b0012013403d824f1f0e04247e9811f05ae456404a82fb04d614240298211123e025c06d801f2035014e1138033000a137c01587bf21fe04b2026c04909be139400580090b4a014c26f84e50b4a02fc02580390092001401d8033005600b4082811f22b217a417582230b1e013406c8296809b00cc0bd90431232315c8c686ce80730124002803b09ca002c26f858d07fa01a401c80bf0b4a01840248105044e00cc016800b000a002427181cf15260da4781808300ae016406a8ae9123100e6272858d044e002c1fe8033009200b4002800909c601ec7c38109023e0b5c25182fb06d23c0c02d805700fe3ccc06a8039009a2ba459640698092001401d800b0012018c033c07b0212049c16b80bc80c700b427284df0b4a01840a2812680c3137c27285a50092002c00480539e6e0422025c053009501760118d9280a7135416e802d05d217742ef80330092002c0048053082e017448984a305a2044202ec2dd00920ba40058009024e0b440844053805a0ba42ee82eb09ca0172028c051009a204a01cc81310161fc43ec818d040d00ce01c8033005a002c002805308fa113c10b4053806600b4005800500d23cac7c780d6807300cc024802d007204ec2f4403980a600cc024802d09ca002c002800900c60bdc17880e90212044426a866d07b60f7401c806b04da09c406b8127227e164403085dd086206d2031c05300660124005800900c6042426a866d07b60f7403380ed00d7001407e84df0a060554005804900120444243802d0076034410e8625084e08ac52d8a23147e045c13f8a51106a20dc1fb806a80cf014c0a6406380a600cc005800500c613541ed83d707ba019c82b407785da0bcc147406789be140c01680cd05960a3c0c382ad0556383c07e86250a6a2642031c033005a1394005800509be018c06b405387b2014c26a40639fe63d3a029c033009222dc0028483007604ec025404d80a242f42c08878806700b427284df006622dc0268033116e00b427284df00a500ce019829e80a716942f2403989be019a01ac02d1f1d00ce024802d09ca002c00484e309be00cc01a807709aa11f423c850900c6098404f835105da0bcc0fc8f871f0203f40a4828f020e164403e81110bba02ac029853f00721662031c033006a01dc26a847d09be142483e8625011a3c6c03e80e322ee018c0e2899b0046268a03ec02d134e284403e8a30811b189426f8509005a087407e89a7142201f652d8a2303de275203bc03507ba41f426980e70c4a24f40ff403589be00d426a806787b6098a01ac0350299014e463844512b500d604d84d30066112c1df4033806a3e1c8238035049e190c02984d5006609a4449824a80a7137c28483db07ba03f4312805280c724444f74053805a28445188a5b144627547fa8a54806b03d4029859700fa00d40dd802d09be0534284806300ce03f45088a3114b6288c4ea81bd21be08dc7fa8821106203044174067805a02e42b682ed0bd1018e26f807d029a142407a8053006a06ec83e862501560f7403b816500c600e43e287970176323c64d40398072084405d87a480c7137c28487650ee6437c3a884f71b6a0cdc6e0405380fa00d403384df01be1354231847d08f20534284808f01e2023405582c500a6018c3a84053829a02ac26f8509009203bc02980910f961e5c05d812f0c72188406e80b120921efa048c039012102ae876875e811b137c284802d011a1f040b7910114b6258c511408f80fa037c26a814d08fa00d4033907d00ee18940478315011a1f040ee80aa811b12240468a088157208441887c102321cda047c4df029a142423c847d00921394005846107fe03fc05582d3011e088a078c0df0092002c08180f101a612741dc40f1805a002c271846111a6128a06fc4d3076a117a04dc2eb005a179a046c489222e273a03ec2eb009700b42f44035805a01e43fb804b01ea1d6403e80f1005a060c17682f303fa0a3c39987f5006a) (ReplayFast.packedGroup 6 0x44024891f033a2f0a016c025005a1b4203dc3ab22f100b6009808f00f60094016849300ae028c01289f11402056c4e6402d805a027a03dc02500bf27ec5df405b804a026403d805b17763f1c02f8bc480b7009404c808f00f6016c49e80d31aae017c6af405b80b630f403f8cc880b7124c016809d0152016c1d286970d363adc356831b12120fca054c4ef0192362c0418d91008e102c3548d3c813f004c27780b1140227fc28a80830d3a280a04ec4ef033635ac6b4851501061a746b6407b813224f40478025013a2eec5dc8bc5086601ea04ec237004a02742198d6b004a03ac69a409d815e19841f880ad018902660478025177e35940108d590132307c6bc868d0cae3a841424099804a2efc0108d591aca023c11b8d790d1a19240b581c7050902560d38bb6811f00945db8025034d023600f8bd28107147c0414087846e057a03ec041001d00960128015003e01f44e2400f85fe009c007407789d601da03ec0950e1501de1a286b680d700540c9405f892623a202dc3a5120901462bd802908a60ff41448fb7015224c201dc4eb0076105477c84d507c20e8a01fcbed00670eac0bb402d8a1e01da012c01522d500761d681cd00b500462bb84ed00a1002e00880b9013e148c24d802d1ef1001e2bd849b0a46001c78a836d00160fe445b8f3480230074012803f09a6027c008803303623562019c011013e166a012c011013e007429180870c310076008809f017d00460128011003a3f54016c38b0da10096008801d1faa0e2c65f83a10c520c04012802d00ce008c73b88ed1fdd00b67ea838b0c52008c0a58015134600b45204025802200747ea838b0c5232fc1808025076e019c49e8e6d1cd638bc645850b046e3c3c75289611bf90096008801d1faa0e2c31480250066008c09a8e771f9e3c3c36f8ea50bf605ac11b808e8067004400e80251faa0e2c3148023168a37ac0638e771de90096008801d1faa0e2c31480250046019404640259faa0e2c0be8b811f69007600880c10a460074012809d197900960608907003b0044291809d0182017a008c30100fa007401980cf004a32fc1d08067015601ac0088019139a10cc11b9001119901ae5558099151900ce00e807d0182148c06680cf0066299454781c5197e3f541d08389153a2aa43718aaf0aee01ac55386eb155500ce019801d1faa32fc1eb8315077d00ce03e80c10065033e03e8a9a803b01f406a801d0122066a00ec0d500fa033c65f83b7154200746ab40d580fa03340128cbf1faa0e841eb838903f629945508aab155245e409b8aa6804b01f40608024819b01f406640d3927a30ea067c0c100fa3f9c65e4099838e08dc21988cc80fb030404c807d1faa0e2400d8015130e264c0908994818f319c7778e048183027c36880c10a460272060c0c7013e030413e80ce81a3310c3488d8a819f3a7406440cd9fc23f92065c7271891031e04f85230196031c04e8d448197027c05540c983f62aaa063c09f1145030604f8a9a817f07ec55240bd82f21c2a05dca6500322b9205cc09f016307ec0d98a78815707ec54e403f807e148c12e8fa706d102a61758146811f32440478afa813f024c2918fbb013b25e47bd81b08137006c00f8a608133008c72f4097875a45e2005c3830712126c04b80070015025e4a48f20812b05743514093802a007c00d898081230edc01381531e3e0caa047c1c5021d02366fe8b631cd239ac0b98511044100b60d1802c810f0e2c4bc8f79021a0552004c4db093600242228e0a81070e54491408183e63baa03fc3a50a2a103a03ec01f231501ee1d2896908060c6203bc0771df901e60098ba680ef100c769831280eb11440d2914e805f009c0174005800a19ca037c005037d01b60028ec880d70014372403d800a00f2034c005010d019e00286d880cb00143694063800a0c92007c005001d018600284e680bf008c4f1405b8dd2154202bc05700a5016608e88fd1f21015e00a801f1361014e0ca8ba4807708343434039807200ea028c00505fa3c62026c8dd0c8900de0138037065d012e18e8f94809313b4001832f024a252a01dc5f9047e0694753802a8073111420c820d09a900de069832c806b279c0098baa806700645d2402d8a22232a012cba500322a3a005c39f07361054004c5231f39001601c804b007600e401980050012138c26f818700160f941f483e1065a05541b480250ff61ccc3dd87f7010200dc83a8034804b00e41f480330092001400481d303ea04f403f400b830e00ec016800b000a00240128f0103b100960268033019e01e40128033000a0024245404d830e00ec01c80330012138c1f383e306d202a4028403b806602a401d8039009700b42f482eb05da060c38e403b837600e4019803b00960f9c02680d5002a01d2026c0251f19012e0dd803b009a061c012803909a600cc02583e30c4a251417581490301012e019803b009a061c012800909c60da40aa8f8d009501360c380250072134c01683e507d203cc312403b827200ec012802d1352284c5128a5f03de275a01dc3590309009601685e905ba0094024802d0016001404e803a8097137c283803300a204d4025886d10961f2427a8099018d012e02884df0a0e0014019832d006a01343e28797066a01bc025404d83a6137c0028033065a014c3d2805f00de))) (q (q (ReplayFast.packedGroup 6 0x9c00184eb000e008401b90351c7e38e40e38eb903d6191421388e30e25008601880cc800f000c0048007004231d465781c70046022c65a40238062434a010c0070012000c00080270042008c034803700ba00ca011c02100620004013803300d200c40494021806e289a003c001004e01a401c80090006008401a8037007e008c00380c31dd500fe0038080806b00e40048003004200c402180350e4e00fa021c21f004a015c05b80d08073000c0548037800213ac01b4009800600242f24037868a00da010c001004e02bc1db822d11b1002601889328007000c36b80030012145c04381c7004232047878ea51b3a2742010c0030012021c80e90d6801346ac001c001004e01a40018009004200e401280451b26010c0128d751b22016c6c1403997da004c5124021801200840128038808b1064015403980ae1a44065402b9e6a14cc8b740218006010c00480210056011401c8050808b011461140438002009c02183b720ee01bc0504039805600e470a8e2519d20a040474039805608e429788d502e6030a010c009000600940108d410002024411c803918d631cc28a80548073009400080911a6e145401c4021800202441018fd717e200940108be90026288a010c239231e2352004c001004e01a400180091bc6368c66b808504fa02ac00080911fd2372a004c003004230846268c6104fa145c0358c5f0aea10640048c5500c6318c24b85b9047e1a6c1b7809c80d709f47728c3480c7080c05b8c5a8043346c035851709f601e44ee4003800646a400186e700c60084001901d0169018e0018ea91bd500862f980038002009c001802118e231746578069047230bc4b1827d19623bac0319026804300040138069004101568048b948043000c0108c3118c240ec63a402186ce08e407580b880070004013805500d2000c0108d151bc609f411b8ed912c6147474d80631d1d008604d8003010a02644b180211d323a5c0b48d948043018c010405b8a3a016a04cc09900c602ae4b18de4813700040138069006600240018085013200860128d5f002e00844f5827d1dd61474609409999ae372c13e8fe880c7000402183b70936405a02ac001004e02a4034805480bb1a447fa8d188013002402e405580c60154049c69103cd018e80e851709f613e2004c4d90002009c02183b706d2002449083e309aa105c05089130489017600083b702ae23c2028ccef1c5a08dc34740078a3a001a022c02b18d6319463b828103c500e611d86df12be19a47748bb5117234fa015c515000d006e000806d1315001e0288e190a2e3a42000c089000e0004126838b0135001e044801b00720004126802b000e002c1c583890a1a01146248d931ff6354a022c00b008a30e4625805d18890116005850d0486331406440018002012401cc0250037006c0448039049a0e2c0d6403980360004691401b811200e4022824d0716006c003c1d7049a0e2c00382348037006c55d40458002062201cc089012601140eb824d06de0e2c1c48007005602ac04c803900c502ae00d8ab880c7018c76b80ab1b562acc6d681a9045d02ae0558c631842316c7e08c5e80c7239c6ef8ee6805709340eb9077014a00ac26d86ab07f900ae01480a500563c341b08062807300e420c82448157165c0ba80ab19b1001e0038f20812700044df408b8a363482039c2830115017611c8a4c80a3146c70c404d846e293201fc93d1ce100ce02e8e7a80071c64702400185fe01342bd803309da00044c58075000601842e18f76800301340198fdb08a215ec04480750002000c1fe841509aa0d041c8832907ba3c42019c033003f007c4dc8015176d007e00f81a6806701340288033007e007c00989cc807f2f4c5c84033806600f604980b08067013404480bb007a015c01f803303d900f648786d5007a105426a8327044900fe05d8057007e00ce00f8013140200cc4f7403f80e63fe401f407397b62f341d58072809b02b402640a9927a02a2056c4ed08a2046a044cfbb0da101360268355015a08c402680a508a60d54044804d1316019402b8933019a02fc0548ff9018d02a60548a1c817f008c00b8a051ff227c2026c04d017702ec1d7899a817700540098ae48137026c05d40b9a066319a043ca0900262f3a035ca1700262f7a026c04d235201ac043808d9f7e2732043c3551946007c47b8ba280d7023461a404d818a021c0358d511aaa354c1d581cd009a3ae2035c06b010f021c05c80bf1ff6365205fc23703de02fc00989f0817f29345e24087817e021a062c0c51a3a031403540cd9fa22292062c48f1266031400a801f1395031600f801b002a26048d085190476031402b803d0bf244a44af40c582560a0406240c782a2358a062c4970415030613f8e9c815b029422980898112136c20080ad1e0d02fe28e85150a3238aa05cc5150a323652044c0891e5e3c3204cc0990d2a06441ed8136815f111410040ad86e21054133405188a6029436a80508157379c8118de88153004c5f1407589da01d201dc38904bd00c6018803a8147391412d409f871241a204ec51906b5011607d8044813313ac77c834516c20e8a047c4970d25016e11c81d0805b0094005802d1aea34dc05e89f88093067c5de402d811e009402d893d005a2ee45e2851500922f2411c84ef123e2352024cbc509de) (ReplayFast.packedGroup 5 0x6601e801900d9003e04480410042002400d89ef005e27f4016800e80370084004802f00fa0066009848f005a2f02004c0050012000600081c28013007c004801b00ae3304015900d0092005e00e80068013017c01580210036008c0298009000a004c5da801700520062004c9f1136600244cd402b811200840018023004200ac02c80488057009c002801880131254289807303960022010c0050385006e002801b003e022401181c30006001c13c8403005500760ea80ba80370014024801b003e02ec011803d091e070c032804d0119006e1808067003e008c247808d00323fd40138d348033022401e806f038500564f7899b13f227fc03d89fc8013195c0278eff01663d0a002c08911520014004807f1a6d002600a8008802f2e443488bb2802b145c3774009809200160038017001234ac6a8800b002a002c6ca827f1dce1b7c46886ad0bf6311432c8b2b178a0064555838b1e06001411f840319923d0c6bc40098012006c5d9915b0355006e0048bb30012347400b8007003634c48be81aa8037145c13f89631dce3b5c1048213041e145c36f85fb1a5225744ac8e9f0392070433f867100322a641c5900b047e0ccc69283770096091a004c0090016008a004c007002e002400f827f038e00f41c5900b1e0608fc199834b0806008400d85f50456029a004c007001600746c4800b0011007604a80c1000d005e00380171a5600c46a84017891e001c00b801f003a456c01e401d8016145c26e80c11796363c0b1821903c2257c00c823704722ac462590151b320014274801d165d005e04a8007002e34ac018cbc5008e002c00a8ec11b29005e00b915b035a002c01d826501462e7417985dd013d005e0188517012a00cc5d98d251a5a34a46938edd03c21b8434e855704ee09f43748433090e32dc00b8c350db62c6a019c0310a2e02540058033006a2f2c6c48d7f1b1e058c34e809702b23b746658487165e250c6254035806a247c385403584fe145c76e4033838e022c6cb40318a2e02540188bb31a5a3b7413f827d1a620fec65b4031801603040048d888047065c5e5402180be1a24046401b80be23048d14017875a3d9a00ac0151b2a145c6a140158a36144c69e4009817a281a003c9f100262ed2001c00100be00544e080018012000400180a5000d002600180a50035001e002803c8007000c00385a90111001e00184ed08a215e47f9857909da0bfc000802700c2114403a83531e82170c1fc40038012001c0018037016900260038009000600dc63c801713a1002600386d700720004013800309d6002412181c71d72191432388e30e0609d400480390002)) (q (ReplayFast.packedGroup 2 0xc1aa89b3002a27bc4fe8011140a048c01e80831405003601e80130176123c032891f0756072c046800d00e1006600383450032266c1d489ff1d8a00f200cc345007a004c05d8ec507522f0a005c009091e002c024400f803e001c0448517001e008401380090122015c001804900ee09f400c8e9d13dd) (ReplayFast.packedGroup 1 0x4217848e8003009445480050002007c044800b001e008400480070032000c008800d00ae09f424980168023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27788 : (runProg 6 (evenMask 217) (s27788,get4 s27788 0) p27788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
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
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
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
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h74 h82 h83 h85 h89 h110 h111 h114 h119 h124 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s27788 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4402,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1247 96),(R (R (R Z6802 u68 68) u82 82) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2135,(R (R (R Z7244 u74 74) u89 89) u119 119),Z2135,Z2135⟩,⟨Z3335,(R Z7645 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z349,(R Z4682 u124 124),Z349,Z349⟩,⟨Z1485,(R Z6907 u74 74),Z1485,Z1485⟩,⟨(R u112 Z2281 112),(R Z7347 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3617,Z7771,Z3617,Z3617⟩⟩,⟨⟨Z651,Z5163,Z651,Z651⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7061,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2673,(R Z7442 u89 89),Z2673,Z2673⟩,Z3854⟩,⟨⟨Z1015,(R (R Z6714 u68 68) u74 74),Z1015,Z1015⟩,⟨Z1950,Z7155,Z1950,Z1950⟩,⟨Z2959,(R Z7552 u82 82),Z2959,Z2959⟩,Z4142⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4474,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1333,(R (R Z6821 u68 68) u85 85),Z1333,Z1333⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7294 u83 83),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3434,(R Z7672 u85 85),Z3434,Z3434⟩⟩,⟨⟨(R Z405 u68 68),Z4926,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1532 32),(R Z6950 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,Z7370,Z2341,Z2341⟩,Z3671⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5636,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1796,(R Z7085 u82 82),Z1796,Z1796⟩,⟨(R u113 Z2713 113),(R (R Z7492 u82 82) u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3875⟩,⟨⟨Z1101,(R (R Z6737 u68 68) u89 89),Z1101,Z1101⟩,⟨Z1977,(R Z7185 u74 74),Z1977,Z1977⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R Z7571 u83 83) u85 85),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4538,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1379,(R Z6843 u68 68),Z1379,Z1379⟩,⟨Z2213,(R Z7314 u82 82),Z2213,Z2213⟩,⟨Z3488,(R Z7697 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z531,Z4946,Z531,Z531⟩,⟨(R u32 Z1574 32),(R Z6973 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),(R Z7403 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3733⟩,⟨⟨Z771,(R (R Z6185 u74 74) u85 85),Z771,Z771⟩,⟨Z1845,(R Z7106 u83 83),Z1845,Z1845⟩,⟨(R Z2782 u114 114),(R (R Z7510 u82 82) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4022⟩,⟨⟨Z1152,(R (R Z6757 u68 68) u74 74),Z1152,Z1152⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z7209 u74 74) u82 82),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3141,(R Z7599 u83 83),Z3141,Z3141⟩,Z4266⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4606,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1426 32),(R Z6884 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2241 u111 111),(R Z7330 u83 83),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3555,(R Z7726 u89 89),Z3555,Z3555⟩⟩,⟨⟨Z591,Z4994,Z591,Z591⟩,⟨(R u32 Z1628 32),(R Z7027 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2515 113),(R Z7424 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3794⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6359 u82 82) u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1901,(R Z7125 u89 89),Z1901,Z1901⟩,⟨Z2878,(R Z7528 u82 82),Z2878,Z2878⟩,Z4078⟩,⟨⟨(R u32 Z1210 32),(R (R Z6782 u68 68) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7627 u83 83) u119 119),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6807 u68 68) u83 83) u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2145,(R Z7248 u74 74),Z2145,Z2145⟩,⟨Z3385,(R Z7650 u85 85),Z3385,Z3385⟩⟩,⟨⟨Z360,Z4702,Z360,Z360⟩,⟨Z1502,(R Z6914 u74 74),Z1502,Z1502⟩,⟨Z2300,(R Z7351 u89 89),Z2300,Z2300⟩,⟨Z3644,(R Z7787 u119 119),Z3644,Z3644⟩⟩,⟨⟨Z665,Z5225,Z665,Z665⟩,⟨(R u2 Z1725 2),(R Z7069 u83 83),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R (R Z2678 u114 114) u124 124),Z7453,(R (R Z2678 u114 114) u124 124),(R (R Z2678 u114 114) u124 124)⟩,Z3860⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R Z6720 u68 68) u89 89),(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z1956,Z7160,Z1956,Z1956⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7556 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4486,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z6828 u68 68) u85 85),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2192,Z7298,Z2192,Z2192⟩,⟨Z3449,(R Z7681 u85 85),Z3449,Z3449⟩⟩,⟨⟨Z471,Z4930,Z471,Z471⟩,⟨(R u96 Z1546 96),(R Z6954 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7381,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3699⟩,⟨⟨Z724,(R (R Z5974 u68 68) u82 82),Z724,Z724⟩,⟨Z1812,(R Z7090 u82 82),Z1812,Z1812⟩,⟨Z2749,(R (R Z7496 u82 82) u83 83),Z2749,Z2749⟩,Z3974⟩,⟨⟨Z1114,(R (R Z6744 u68 68) u119 119),Z1114,Z1114⟩,⟨Z1991,(R (R Z7191 u74 74) u89 89),Z1991,Z1991⟩,⟨Z3060,(R (R Z7580 u83 83) u89 89),Z3060,Z3060⟩,Z4218⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4556,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1396,(R (R Z6852 u68 68) u119 119),Z1396,Z1396⟩,⟨Z2219,(R Z7318 u82 82),Z2219,Z2219⟩,⟨Z3505,(R Z7702 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z544,Z4967,Z544,Z544⟩,⟨(R u32 Z1580 32),(R Z6977 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),(R (R Z7407 u82 82) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3759⟩,⟨⟨(R Z775 u111 111),(R Z6194 u74 74),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1852,(R Z7110 u85 85),Z1852,Z1852⟩,⟨Z2791,(R (R Z7514 u82 82) u89 89),Z2791,Z2791⟩,(R Z4038 u124 124)⟩,⟨⟨Z1163,(R (R Z6762 u68 68) u74 74),Z1163,Z1163⟩,⟨(R u48 Z2038 48),(R (R Z7213 u74 74) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3158,(R Z7605 u83 83),Z3158,Z3158⟩,Z4282⟩⟩,⟨⟨⟨Z308,Z4626,Z308,Z308⟩,⟨(R u96 Z1440 96),(R Z6889 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R Z7334 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3561,Z7735,Z3561,Z3561⟩⟩,⟨⟨(R Z614 u74 74),(R Z4999 u124 124),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1643 96),(R (R Z7042 u74 74) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2603 113),(R Z7428 u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3820⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6365 u82 82),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1920,Z7132,Z1920,Z1920⟩,⟨(R (R Z2888 u119 119) u128 128),(R Z7534 u82 82),(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩,Z4090⟩,⟨⟨(R u32 Z1218 32),(R Z6787 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),(R (R Z7232 u74 74) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u119 119) 127) u128 128),(R Z7631 u83 83),(R (R u127 (R (R Z3261 u111 111) u119 119) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u119 119) 127) u128 128)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4438,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1312,(R (R Z6812 u68 68) u83 83),Z1312,Z1312⟩,⟨Z2159,(R Z7262 u74 74),Z2159,Z2159⟩,⟨Z3394,(R Z7659 u85 85),Z3394,Z3394⟩⟩,⟨⟨Z382,Z4768,Z382,Z382⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6934 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2312,Z7357,Z2312,Z2312⟩,⟨Z3652,(R Z7814 u119 119),Z3652,Z3652⟩⟩,⟨⟨Z670,Z5376,Z670,Z670⟩,⟨(R (R Z1762 u66 66) u114 114),Z7074,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u49 Z2688 49),Z7473,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3864⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6725 u68 68),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1963,(R (R Z7174 u74 74) u82 82),Z1963,Z1963⟩,⟨(R (R Z2996 u114 114) u124 124),(R (R Z7561 u82 82) u119 119),(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩,Z4174⟩⟩,⟨⟨⟨(R u2 Z154 2),(R Z4502 u124 124),(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1369,(R (R Z6833 u68 68) u89 89),Z1369,Z1369⟩,⟨Z2203,Z7305,Z2203,Z2203⟩,⟨Z3455,(R Z7689 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z475,Z4935,Z475,Z475⟩,⟨(R u96 Z1556 96),(R Z6958 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R Z7394 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3706⟩,⟨⟨Z746,(R Z6005 u68 68),Z746,Z746⟩,⟨Z1817,(R (R Z7096 u83 83) u89 89),Z1817,Z1817⟩,⟨(R Z2756 u50 50),(R (R Z7500 u82 82) u83 83),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3990⟩,⟨⟨Z1141,(R (R Z6749 u68 68) u74 74),Z1141,Z1141⟩,⟨Z2004,(R Z7201 u74 74),Z2004,Z2004⟩,⟨Z3077,(R (R Z7585 u83 83) u89 89),Z3077,Z3077⟩,Z4234⟩⟩,⟨⟨⟨Z267,Z4570,Z267,Z267⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6863 u68 68),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2229,(R Z7322 u83 83),Z2229,Z2229⟩,⟨Z3519,(R Z7709 u89 89),Z3519,Z3519⟩⟩,⟨⟨Z559,Z4972,Z559,Z559⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6989 u89 89),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2471 48),(R Z7414 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6221 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1868 u68 68),(R (R Z7114 u85 85) u119 119),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2810 u51 51),(R (R (R Z7518 u82 82) u89 89) u119 119),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z4058⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z6768 u68 68) u89 89),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2047 48),(R (R Z7217 u74 74) u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3182,(R Z7615 u83 83),Z3182,Z3182⟩,Z4298⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4642,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z6896,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R (R Z7339 u85 85) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3575,(R Z7744 u119 119),Z3575,Z3575⟩⟩,⟨⟨Z621,(R Z5033 u124 124),Z621,Z621⟩,⟨(R u96 Z1648 96),Z7053,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2645,(R Z7433 u85 85),Z2645,Z2645⟩,Z3828⟩,⟨⟨Z992,(R Z6425 u83 83),Z992,Z992⟩,⟨Z1927,Z7140,Z1927,Z1927⟩,⟨(R u113 Z2921 113),(R Z7539 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4106⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6794 u68 68) u82 82) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7236 u74 74) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7636 u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4454,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1317,(R (R Z6817 u68 68) u83 83),Z1317,Z1317⟩,⟨Z2170,(R Z7284 u74 74),Z2170,Z2170⟩,⟨Z3424,(R (R Z7663 u85 85) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R Z400 u68 68),Z4922,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1521 32),(R (R Z6946 u82 82) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,Z7363,Z2319,Z2319⟩,⟨Z3665,(R Z7850 u119 119),Z3665,Z3665⟩⟩,⟨⟨Z694,Z5436,Z694,Z694⟩,⟨(R (R Z1787 u3 3) u33 33),Z7081,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2698 49),Z7488,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3870⟩,⟨⟨Z1095,(R Z6733 u68 68),Z1095,Z1095⟩,⟨(R Z1972 u110 110),(R Z7178 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3009,(R Z7566 u82 82),Z3009,Z3009⟩,Z4194⟩⟩,⟨⟨⟨Z161,Z4522,Z161,Z161⟩,⟨Z1375,(R (R Z6838 u68 68) u89 89),Z1375,Z1375⟩,⟨Z2208,(R (R Z7309 u82 82) u89 89),Z2208,Z2208⟩,⟨Z3463,(R (R Z7693 u89 89) u119 119),Z3463,Z3463⟩⟩,⟨⟨Z512,Z4942,Z512,Z512⟩,⟨(R u96 Z1560 96),(R (R Z6967 u83 83) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R (R Z7399 u82 82) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3718⟩,⟨⟨Z761,(R Z6127 u89 89),Z761,Z761⟩,⟨Z1828,(R Z7100 u83 83),Z1828,Z1828⟩,⟨Z2775,(R (R Z7505 u82 82) u85 85),Z2775,Z2775⟩,Z4006⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z6753 u68 68) u74 74) u89 89),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R Z7205 u74 74) u82 82),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R Z3130 u57 57),(R Z7594 u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4254⟩⟩,⟨⟨⟨Z289,Z4590,Z289,Z289⟩,⟨(R u32 Z1419 32),(R Z6872 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2236 u111 111),(R Z7326 u83 83),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3525,(R Z7717 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z565,Z4979,Z565,Z565⟩,⟨(R u96 Z1606 96),Z7011,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2511 113),(R Z7420 u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3769⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6349 u82 82) u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7120 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2843,(R Z7524 u82 82),Z2843,Z2843⟩,Z4066⟩,⟨⟨Z1201,(R Z6777 u68 68),Z1201,Z1201⟩,⟨(R u112 Z2061 112),(R (R Z7221 u74 74) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3193,(R Z7620 u83 83),Z3193,Z3193⟩,Z4318⟩⟩,⟨⟨⟨Z336,(R Z4662 u124 124),Z336,Z336⟩,⟨Z1474,(R (R Z6903 u74 74) u82 82),Z1474,Z1474⟩,⟨(R u112 Z2269 112),(R Z7343 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3613,(R Z7763 u119 119),Z3613,Z3613⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5091,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),(R Z7057 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7437 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3832⟩,⟨⟨Z999,(R Z6553 u119 119),Z999,Z999⟩,⟨Z1934,Z7147,Z1934,Z1934⟩,⟨(R u113 Z2933 113),(R (R Z7548 u82 82) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4126⟩,⟨⟨(R u96 Z1241 96),(R (R Z6798 u68 68) u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2130,(R (R Z7240 u74 74) u89 89),Z2130,Z2130⟩,⟨Z3324,(R (R Z7640 u85 85) u89 89),Z3324,Z3324⟩,Z4386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4406,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1250,(R (R Z6803 u68 68) u82 82),Z1250,Z1250⟩,⟨Z2136,(R (R Z7245 u74 74) u89 89),Z2136,Z2136⟩,⟨Z3337,(R Z7647 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z352,Z4686,Z352,Z352⟩,⟨Z1486,(R Z6909 u74 74),Z1486,Z1486⟩,⟨(R u112 Z2286 112),(R Z7348 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3618,Z7777,Z3618,Z3618⟩⟩,⟨⟨Z653,Z5176,Z653,Z653⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7064 u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2675 u114 114) u124 124),Z7444,(R (R Z2675 u114 114) u124 124),(R (R Z2675 u114 114) u124 124)⟩,Z3855⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R Z6717 u68 68) u82 82),(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z1951,Z7157,Z1951,Z1951⟩,⟨Z2962,(R (R Z7553 u82 82) u119 119),Z2962,Z2962⟩,Z4146⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4478,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6823 u68 68) u85 85),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7295 u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3437,(R (R Z7674 u85 85) u119 119),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z443 65),Z4927,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1533 32),(R Z6951 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7373 u119 119),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3672⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5800,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1797,(R Z7086 u82 82),Z1797,Z1797⟩,⟨(R u113 Z2724 113),(R (R Z7493 u82 82) u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3878⟩,⟨⟨Z1102,(R Z6738 u68 68),Z1102,Z1102⟩,⟨Z1980,(R Z7186 u74 74),Z1980,Z1980⟩,⟨(R u127 Z3044 127),(R (R (R Z7574 u83 83) u85 85) u119 119),(R u127 Z3044 127),(R u127 Z3044 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4542 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,(R (R Z6844 u68 68) u119 119),Z1380,Z1380⟩,⟨Z2214,(R Z7315 u82 82),Z2214,Z2214⟩,⟨Z3500,(R Z7698 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4947,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R Z6974 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),(R Z7404 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3735⟩,⟨⟨(R Z772 u111 111),(R (R Z6186 u74 74) u85 85),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1846,(R (R Z7107 u85 85) u89 89),Z1846,Z1846⟩,⟨(R Z2783 u114 114),(R (R Z7511 u82 82) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4026⟩,⟨⟨Z1159,(R (R Z6758 u68 68) u74 74),Z1159,Z1159⟩,⟨Z2030,(R (R Z7210 u74 74) u82 82),Z2030,Z2030⟩,⟨(R u127 Z3145 127),(R (R Z7601 u83 83) u119 119),(R u127 Z3145 127),(R u127 Z3145 127)⟩,Z4270⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4610 u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1430 32),Z6886,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,(R Z7331 u83 83),Z2242,Z2242⟩,⟨Z3557,(R (R Z7727 u89 89) u119 119),Z3557,Z3557⟩⟩,⟨⟨Z601,Z4995,Z601,Z601⟩,⟨(R u32 Z1632 32),Z7028,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2517 113),(R Z7425 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3800⟩,⟨⟨Z941,(R Z6361 u82 82),Z941,Z941⟩,⟨Z1911,Z7128,Z1911,Z1911⟩,⟨Z2882,(R Z7529 u82 82),Z2882,Z2882⟩,Z4080⟩,⟨⟨(R u32 Z1212 32),(R Z6783 u68 68),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R (R Z7228 u74 74) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u127 Z3250 127),(R (R Z7628 u83 83) u119 119),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6808 u68 68) u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R (R Z7253 u74 74) u119 119),Z2146,Z2146⟩,⟨Z3388,(R Z7651 u85 85),Z3388,Z3388⟩⟩,⟨⟨Z377,(R Z4710 u124 124),Z377,Z377⟩,⟨Z1508,(R Z6915 u74 74),Z1508,Z1508⟩,⟨Z2302,Z7353,Z2302,Z2302⟩,⟨Z3645,(R Z7804 u119 119),Z3645,Z3645⟩⟩,⟨⟨Z666,Z5353,Z666,Z666⟩,⟨Z1749,(R Z7070 u85 85),Z1749,Z1749⟩,⟨(R u49 Z2682 49),Z7460,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3861⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R Z6721 u68 68),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1957,(R Z7163 u119 119),Z1957,Z1957⟩,⟨Z2991,(R (R Z7557 u82 82) u119 119),Z2991,Z2991⟩,Z4162⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4490,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1360,(R (R Z6829 u68 68) u89 89),Z1360,Z1360⟩,⟨Z2197,Z7299,Z2197,Z2197⟩,⟨Z3451,(R (R Z7684 u85 85) u119 119),Z3451,Z3451⟩⟩,⟨⟨Z472,Z4931,Z472,Z472⟩,⟨(R u96 Z1547 96),(R (R Z6955 u82 82) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u111 111),Z7382,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3701⟩,⟨⟨Z735,(R (R Z5977 u68 68) u83 83),Z735,Z735⟩,⟨Z1813,(R (R Z7091 u82 82) u119 119),Z1813,Z1813⟩,⟨Z2750,(R (R (R Z7497 u82 82) u83 83) u119 119),Z2750,Z2750⟩,Z3978⟩,⟨⟨Z1119,(R Z6745 u68 68),Z1119,Z1119⟩,⟨Z1993,(R Z7194 u74 74),Z1993,Z1993⟩,⟨Z3061,(R (R Z7582 u83 83) u89 89),Z3061,Z3061⟩,Z4222⟩⟩,⟨⟨⟨Z261,Z4558,Z261,Z261⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6857 u68 68),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2223,(R Z7319 u82 82),Z2223,Z2223⟩,⟨Z3506,(R Z7704 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z545,Z4969,Z545,Z545⟩,⟨(R u96 Z1599 96),(R (R Z6978 u85 85) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),(R Z7410 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6202 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1856,(R Z7111 u85 85),Z1856,Z1856⟩,⟨Z2797,(R (R Z7515 u82 82) u89 89),Z2797,Z2797⟩,Z4042⟩,⟨⟨Z1164,(R (R Z6763 u68 68) u74 74),Z1164,Z1164⟩,⟨(R u48 Z2039 48),(R (R Z7214 u74 74) u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3179,(R (R Z7608 u83 83) u119 119),Z3179,Z3179⟩,Z4286⟩⟩,⟨⟨⟨Z309,Z4630,Z309,Z309⟩,⟨(R u96 Z1444 96),(R Z6890 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R Z7335 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3563,Z7736,Z3563,Z3563⟩⟩,⟨⟨(R Z616 u68 68),Z5004,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1644 96),(R Z7046 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2604 113),(R Z7429 u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3821⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6367 u82 82),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1922,(R Z7133 u119 119),Z1922,Z1922⟩,⟨(R (R Z2890 u119 119) u128 128),(R (R Z7535 u82 82) u119 119),(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩,Z4094⟩,⟨⟨(R u32 Z1219 32),(R (R Z6789 u68 68) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2079,(R (R Z7233 u74 74) u85 85),Z2079,Z2079⟩,⟨(R (R u127 (R (R Z3262 u111 111) u119 119) 127) u128 128),(R (R Z7633 u85 85) u89 89),(R (R u127 (R (R Z3262 u111 111) u119 119) 127) u128 128),(R (R u127 (R (R Z3262 u111 111) u119 119) 127) u128 128)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4442,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1313,(R (R (R Z6814 u68 68) u83 83) u119 119),Z1313,Z1313⟩,⟨Z2162,(R (R Z7268 u74 74) u119 119),Z2162,Z2162⟩,⟨Z3395,(R Z7660 u85 85),Z3395,Z3395⟩⟩,⟨⟨Z383,Z4904,Z383,Z383⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6935 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2313,Z7359,Z2313,Z2313⟩,⟨Z3656,Z7820,Z3656,Z3656⟩⟩,⟨⟨Z671,(R Z5379 u124 124),Z671,Z671⟩,⟨(R (R Z1763 u66 66) u114 114),Z7075,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u49 Z2692 49),Z7482,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3866⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6726 u68 68),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1966,(R (R Z7175 u74 74) u83 83),Z1966,Z1966⟩,⟨(R Z2997 u114 114),(R (R Z7562 u82 82) u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨Z158,Z4506,Z158,Z158⟩,⟨Z1370,(R (R (R Z6835 u68 68) u89 89) u119 119),Z1370,Z1370⟩,⟨Z2204,Z7306,Z2204,Z2204⟩,⟨Z3456,(R Z7690 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u2 Z477 2),Z4938,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1557 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z7395,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3708⟩,⟨⟨Z747,(R Z6034 u74 74),Z747,Z747⟩,⟨Z1818,(R Z7097 u83 83),Z1818,Z1818⟩,⟨(R Z2757 u50 50),(R (R (R Z7501 u82 82) u85 85) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3994⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z6750 u68 68) u74 74) u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2007,(R (R (R Z7202 u74 74) u82 82) u83 83),Z2007,Z2007⟩,⟨Z3078,(R Z7590 u83 83),Z3078,Z3078⟩,Z4238⟩⟩,⟨⟨⟨Z282,Z4574,Z282,Z282⟩,⟨Z1413,(R Z6869 u68 68),Z1413,Z1413⟩,⟨Z2230,(R Z7323 u83 83),Z2230,Z2230⟩,⟨Z3521,(R Z7710 u89 89),Z3521,Z3521⟩⟩,⟨⟨Z560,Z4973,Z560,Z560⟩,⟨(R u96 Z1603 96),(R Z6991 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2481 112),(R Z7415 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3764⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6243 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1870 u68 68),(R Z7115 u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2813 u51 51) u63 63),(R (R Z7520 u82 82) u89 89),(R (R Z2813 u51 51) u63 63),(R (R Z2813 u51 51) u63 63)⟩,Z4060⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z6770 u68 68),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2048 48),(R (R Z7218 u74 74) u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3184,(R Z7616 u83 83),Z3184,Z3184⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4650,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),(R Z6897 u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R Z7340 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3589,Z7752,Z3589,Z3589⟩⟩,⟨⟨Z622,Z5036,Z622,Z622⟩,⟨(R u96 Z1649 96),(R Z7054 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2646,(R Z7434 u89 89),Z2646,Z2646⟩,Z3829⟩,⟨⟨Z993,(R Z6509 u89 89),Z993,Z993⟩,⟨Z1930,(R Z7141 u119 119),Z1930,Z1930⟩,⟨(R u113 Z2924 113),(R Z7541 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4110 u124 124)⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7237 u74 74) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3318,(R (R Z7637 u85 85) u89 89),Z3318,Z3318⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z4458 u124 124),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1327,(R (R (R Z6818 u68 68) u85 85) u89 89),Z1327,Z1327⟩,⟨Z2176,(R (R Z7287 u74 74) u119 119),Z2176,Z2176⟩,⟨Z3427,(R Z7666 u85 85),Z3427,Z3427⟩⟩,⟨⟨(R Z401 u68 68),Z4923,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u32 Z1523 32),(R (R Z6947 u82 82) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z7364,Z2338,Z2338⟩,⟨Z3666,(R Z7851 u119 119),Z3666,Z3666⟩⟩,⟨⟨Z695,Z5441,Z695,Z695⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7082 u82 82) u83 83),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2699 49),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3872⟩,⟨⟨Z1096,(R (R Z6734 u68 68) u82 82),Z1096,Z1096⟩,⟨(R Z1974 u110 110),(R Z7179 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R Z7568 u83 83) u85 85),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4526,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,(R Z6839 u68 68),Z1376,Z1376⟩,⟨Z2209,(R Z7310 u82 82),Z2209,Z2209⟩,⟨Z3464,(R Z7694 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z518,Z4943,Z518,Z518⟩,⟨(R u96 Z1561 96),(R Z6969 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R (R Z7400 u82 82) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3719⟩,⟨⟨Z762,Z6159,Z762,Z762⟩,⟨Z1834,(R Z7101 u83 83),Z1834,Z1834⟩,⟨Z2776,(R (R Z7506 u82 82) u85 85),Z2776,Z2776⟩,Z4010⟩,⟨⟨Z1148,(R (R Z6754 u68 68) u74 74),Z1148,Z1148⟩,⟨(R Z2025 u111 111),(R (R Z7206 u74 74) u82 82),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3131 u57 57) u63 63),(R Z7595 u83 83),(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩,Z4258⟩⟩,⟨⟨⟨Z293,Z4594,Z293,Z293⟩,⟨(R u32 Z1420 32),(R Z6873 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2237 u111 111),(R Z7327 u83 83),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3528,(R (R Z7719 u89 89) u119 119),Z3528,Z3528⟩⟩,⟨⟨Z567,Z4983,Z567,Z567⟩,⟨(R u127 (R u96 Z1607 96) 127),Z7017,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u113 Z2512 113),(R Z7421 u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3771⟩,⟨⟨Z894,(R (R Z6350 u82 82) u83 83),Z894,Z894⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7122 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2864,(R Z7525 u82 82),Z2864,Z2864⟩,Z4068⟩,⟨⟨(R u32 Z1203 32),(R (R Z6779 u68 68) u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R (R (R Z7223 u74 74) u83 83) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7621 u83 83),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,Z4322⟩⟩,⟨⟨⟨Z346,Z4666,Z346,Z346⟩,⟨Z1475,(R (R Z6904 u74 74) u83 83),Z1475,Z1475⟩,⟨(R u112 Z2273 112),(R Z7344 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3614,(R Z7764 u119 119),Z3614,Z3614⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5100,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7058,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7438 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3842⟩,⟨⟨Z1005,Z6557,Z1005,Z1005⟩,⟨Z1943,(R Z7148 u119 119),Z1943,Z1943⟩,⟨(R u113 Z2936 113),(R Z7549 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4130⟩,⟨⟨(R u96 Z1242 96),(R (R Z6799 u68 68) u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2131,(R (R Z7241 u74 74) u89 89),Z2131,Z2131⟩,⟨Z3328,(R (R Z7641 u85 85) u89 89),Z3328,Z3328⟩,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4410 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1255,(R (R Z6804 u68 68) u82 82),Z1255,Z1255⟩,⟨Z2138,(R (R Z7246 u74 74) u89 89),Z2138,Z2138⟩,⟨Z3339,(R (R Z7648 u85 85) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z353,Z4694,Z353,Z353⟩,⟨Z1489,(R Z6912 u74 74),Z1489,Z1489⟩,⟨(R Z2292 u124 124),(R (R Z7349 u89 89) u119 119),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3619,Z7782,Z3619,Z3619⟩⟩,⟨⟨Z654,Z5197,Z654,Z654⟩,⟨Z1712,Z7066,Z1712,Z1712⟩,⟨(R (R Z2676 u114 114) u124 124),Z7451,(R (R Z2676 u114 114) u124 124),(R (R Z2676 u114 114) u124 124)⟩,Z3858⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z6718 u68 68) u83 83),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1953,Z7158,Z1953,Z1953⟩,⟨Z2965,(R Z7554 u82 82),Z2965,Z2965⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4482,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z6825 u68 68) u85 85) u119 119),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7296 u89 89),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3439,(R Z7677 u85 85),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z447 65),Z4928,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1534 32),(R Z6952 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7376,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3677⟩,⟨⟨(R Z721 u110 110),(R Z5955 u68 68),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1798,(R Z7087 u82 82),Z1798,Z1798⟩,⟨Z2734,(R (R Z7494 u82 82) u83 83),Z2734,Z2734⟩,Z3879⟩,⟨⟨Z1104,(R Z6739 u68 68),Z1104,Z1104⟩,⟨Z1989,(R (R Z7188 u74 74) u82 82),Z1989,Z1989⟩,⟨(R Z3049 u124 124),(R (R Z7578 u83 83) u89 89),(R Z3049 u124 124),(R Z3049 u124 124)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4546,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1383,(R Z6850 u68 68),Z1383,Z1383⟩,⟨Z2217,(R (R Z7316 u82 82) u119 119),Z2217,Z2217⟩,⟨Z3501,(R Z7699 u89 89),Z3501,Z3501⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4949 u124 124),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R Z6975 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),(R Z7405 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3756⟩,⟨⟨(R Z773 u111 111),(R (R Z6191 u74 74) u89 89),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1847,(R Z7108 u85 85),Z1847,Z1847⟩,⟨(R Z2785 u114 114),(R (R Z7512 u82 82) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4030⟩,⟨⟨Z1160,(R (R (R Z6760 u68 68) u74 74) u119 119),Z1160,Z1160⟩,⟨(R u48 Z2032 48),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z3147 127),(R Z7603 u83 83),(R u127 Z3147 127),(R u127 Z3147 127)⟩,Z4274⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4614,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1431 32),(R Z6887 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R (R Z7332 u85 85) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3559,(R Z7730 u89 89),Z3559,Z3559⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4996,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u32 Z1634 32),(R (R Z7039 u74 74) u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2519 113),(R Z7426 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3810⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6362 u82 82),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1912,Z7129,Z1912,Z1912⟩,⟨Z2885,(R Z7532 u82 82),Z2885,Z2885⟩,Z4082⟩,⟨⟨(R u32 Z1215 32),(R Z6784 u68 68),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R (R Z7230 u74 74) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u119 119) 127) u128 128),(R (R Z7629 u83 83) u119 119),(R (R u127 (R (R Z3258 u111 111) u119 119) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u119 119) 127) u128 128)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4430,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1307,(R (R Z6809 u68 68) u83 83),Z1307,Z1307⟩,⟨Z2156,(R Z7254 u74 74),Z2156,Z2156⟩,⟨Z3392,(R Z7653 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z378,Z4714,Z378,Z378⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6918 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2304,Z7355,Z2304,Z2304⟩,⟨Z3649,(R Z7808 u119 119),Z3649,Z3649⟩⟩,⟨⟨Z668,Z5374,Z668,Z668⟩,⟨(R Z1759 u114 114),(R Z7071 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u49 Z2686 49),(R Z7464 u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3862⟩,⟨⟨Z1044,(R Z6723 u68 68),Z1044,Z1044⟩,⟨Z1960,(R Z7167 u119 119),Z1960,Z1960⟩,⟨(R (R Z2993 u114 114) u124 124),(R Z7558 u82 82),(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩,Z4166⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4494,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1362,(R (R Z6830 u68 68) u89 89),Z1362,Z1362⟩,⟨Z2199,Z7300,Z2199,Z2199⟩,⟨Z3452,(R Z7687 u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u2 Z473 2),Z4932,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1548 96),(R Z6956 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R Z7392 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3703⟩,⟨⟨Z742,(R (R Z5981 u68 68) u85 85),Z742,Z742⟩,⟨Z1814,(R Z7092 u82 82),Z1814,Z1814⟩,⟨Z2754,(R (R Z7498 u82 82) u83 83),Z2754,Z2754⟩,Z3982⟩,⟨⟨Z1121,(R Z6746 u68 68),Z1121,Z1121⟩,⟨Z1996,(R Z7199 u74 74),Z1996,Z1996⟩,⟨Z3073,(R (R Z7583 u83 83) u89 89),Z3073,Z3073⟩,Z4226⟩⟩,⟨⟨⟨Z262,Z4562,Z262,Z262⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6858 u68 68),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2224,(R (R Z7320 u83 83) u85 85),Z2224,Z2224⟩,⟨Z3515,(R Z7705 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z548,Z4970,Z548,Z548⟩,⟨(R u96 Z1600 96),(R Z6981 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2456 48),(R (R Z7412 u83 83) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3761⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6205 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1858,(R Z7112 u85 85),Z1858,Z1858⟩,⟨Z2803,(R (R Z7516 u82 82) u89 89),Z2803,Z2803⟩,Z4050⟩,⟨⟨Z1167,(R (R Z6765 u68 68) u82 82),Z1167,Z1167⟩,⟨(R u48 Z2041 48),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3180,(R Z7611 u83 83),Z3180,Z3180⟩,Z4290⟩⟩,⟨⟨⟨Z310,Z4634,Z310,Z310⟩,⟨(R u96 Z1445 96),Z6892,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),(R Z7336 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3564,(R Z7737 u119 119),Z3564,Z3564⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5006,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1645 96),(R (R Z7049 u74 74) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2615 113),(R (R Z7430 u85 85) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3823⟩,⟨⟨Z989,(R Z6377 u82 82),Z989,Z989⟩,⟨Z1923,Z7138,Z1923,Z1923⟩,⟨(R (R Z2891 u119 119) u128 128),(R Z7536 u82 82),(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩,Z4098⟩,⟨⟨(R u32 Z1221 32),(R Z6792 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,(R (R (R Z7234 u74 74) u85 85) u119 119),Z2083,Z2083⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7634 u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,(R Z4358 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4446,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1315,(R (R Z6815 u68 68) u83 83),Z1315,Z1315⟩,⟨Z2164,(R Z7275 u74 74),Z2164,Z2164⟩,⟨Z3397,(R Z7661 u85 85),Z3397,Z3397⟩⟩,⟨⟨Z389,Z4913,Z389,Z389⟩,⟨Z1519,Z6941,Z1519,Z1519⟩,⟨Z2314,Z7360,Z2314,Z2314⟩,⟨Z3660,(R Z7837 u119 119),Z3660,Z3660⟩⟩,⟨⟨Z676,Z5421,Z676,Z676⟩,⟨Z1765,Z7076,Z1765,Z1765⟩,⟨(R u49 Z2693 49),(R Z7484 u119 119),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3868⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z6727 u68 68) u119 119),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1969,(R (R Z7176 u74 74) u85 85),Z1969,Z1969⟩,⟨(R (R Z2998 u114 114) u124 124),(R (R Z7563 u82 82) u119 119),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩,Z4182⟩⟩,⟨⟨⟨Z159,Z4514,Z159,Z159⟩,⟨Z1371,(R (R Z6836 u68 68) u89 89),Z1371,Z1371⟩,⟨Z2205,(R (R Z7307 u82 82) u83 83),Z2205,Z2205⟩,⟨Z3460,(R Z7691 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z478,Z4939,Z478,Z478⟩,⟨(R u96 Z1558 96),(R Z6965 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z7397,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3710⟩,⟨⟨Z748,Z6111,Z748,Z748⟩,⟨Z1821,(R Z7098 u83 83),Z1821,Z1821⟩,⟨(R Z2759 u50 50),(R (R Z7503 u82 82) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3998⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R (R Z6751 u68 68) u74 74) u83 83),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2010,(R (R (R Z7203 u74 74) u82 82) u85 85),Z2010,Z2010⟩,⟨Z3105,(R Z7591 u83 83),Z3105,Z3105⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z4578 u124 124),Z287,Z287⟩,⟨(R u32 Z1414 32),(R (R Z6870 u68 68) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2231,(R Z7324 u83 83),Z2231,Z2231⟩,⟨Z3522,(R Z7711 u89 89),Z3522,Z3522⟩⟩,⟨⟨Z562,Z4974,Z562,Z562⟩,⟨(R u96 Z1604 96),Z6996,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R Z7416 u83 83),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,Z3765⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6255,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,(R Z7117 u85 85),Z1871,Z1871⟩,⟨Z2840,(R (R Z7521 u82 82) u89 89),Z2840,Z2840⟩,Z4062⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6773 u68 68),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2050 48),(R (R Z7219 u74 74) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3189,(R Z7617 u83 83),Z3189,Z3189⟩,Z4306⟩⟩,⟨⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R Z1463 u124 124),Z6898,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u48 Z2260 48),(R Z7341 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3591,(R Z7755 u119 119),Z3591,Z3591⟩⟩,⟨⟨Z628,(R Z5044 u124 124),Z628,Z628⟩,⟨(R u96 Z1650 96),(R Z7055 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2647,(R Z7435 u89 89),Z2647,Z2647⟩,Z3830⟩,⟨⟨Z995,Z6533,Z995,Z995⟩,⟨Z1931,Z7145,Z1931,Z1931⟩,⟨(R u113 Z2927 113),(R (R Z7542 u82 82) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4114⟩,⟨⟨(R u96 Z1236 96),(R (R Z6796 u68 68) u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7238 u74 74) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3320,(R (R Z7638 u85 85) u89 89),Z3320,Z3320⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4462,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1328,(R (R Z6819 u68 68) u85 85),Z1328,Z1328⟩,⟨(R Z2183 u110 110),(R Z7291 u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3432,(R (R Z7669 u85 85) u119 119),Z3432,Z3432⟩⟩,⟨⟨Z403,Z4924,Z403,Z403⟩,⟨(R u32 Z1530 32),(R (R Z6948 u82 82) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2339,Z7367,Z2339,Z2339⟩,Z3668⟩,⟨⟨Z697,Z5492,Z697,Z697⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7083 u82 82) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2700 49),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3873⟩,⟨⟨Z1099,(R (R Z6735 u68 68) u83 83),Z1099,Z1099⟩,⟨(R Z1975 u110 110),(R Z7181 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R Z7569 u83 83) u85 85),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4530,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1377,(R Z6840 u68 68),Z1377,Z1377⟩,⟨Z2211,(R Z7311 u82 82),Z2211,Z2211⟩,⟨Z3465,(R Z7695 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z519,Z4944,Z519,Z519⟩,⟨Z1570,(R (R Z6971 u85 85) u89 89),Z1570,Z1570⟩,⟨(R u48 Z2363 48),(R Z7401 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3722⟩,⟨⟨Z764,(R (R Z6177 u74 74) u82 82),Z764,Z764⟩,⟨Z1840,(R (R Z7103 u83 83) u119 119),Z1840,Z1840⟩,⟨Z2780,(R (R (R Z7508 u82 82) u85 85) u119 119),Z2780,Z2780⟩,Z4014⟩,⟨⟨Z1149,(R (R Z6755 u68 68) u74 74),Z1149,Z1149⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z7207 u74 74) u82 82),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u127 Z3134 127),(R Z7597 u83 83),(R u127 Z3134 127),(R u127 Z3134 127)⟩,Z4260⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4598,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1424 32),(R (R Z6878 u68 68) u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2238 u111 111),(R (R Z7328 u83 83) u119 119),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3533,(R Z7720 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z588,Z4985,Z588,Z588⟩,⟨(R u127 (R u96 Z1608 96) 127),Z7022,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u113 Z2513 113),(R Z7422 u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3773⟩,⟨⟨(R u2 Z895 2),(R (R Z6351 u82 82) u83 83),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7123 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2865,(R Z7526 u82 82),Z2865,Z2865⟩,Z4070⟩,⟨⟨(R u32 Z1206 32),(R (R Z6780 u68 68) u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),(R (R Z7224 u74 74) u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7623 u83 83) u119 119),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4326⟩⟩,⟨⟨⟨Z347,Z4674,Z347,Z347⟩,⟨Z1483,(R (R Z6905 u74 74) u85 85),Z1483,Z1483⟩,⟨(R u112 Z2275 112),(R Z7345 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3615,Z7769,Z3615,Z3615⟩⟩,⟨⟨Z647,Z5146,Z647,Z647⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7059,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7439 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3847⟩,⟨⟨Z1009,(R Z6613 u119 119),Z1009,Z1009⟩,⟨Z1946,Z7151,Z1946,Z1946⟩,⟨Z2946,(R Z7550 u82 82),Z2946,Z2946⟩,Z4134⟩,⟨⟨(R u96 Z1244 96),(R (R Z6800 u68 68) u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2133,(R (R Z7242 u74 74) u89 89),Z2133,Z2133⟩,⟨Z3331,(R Z7643 u85 85),Z3331,Z3331⟩,Z4394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4414,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6805 u68 68) u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2144,(R (R Z7247 u74 74) u89 89),Z2144,Z2144⟩,⟨Z3384,(R Z7649 u85 85),Z3384,Z3384⟩⟩,⟨⟨Z359,(R Z4698 u124 124),Z359,Z359⟩,⟨Z1490,(R (R Z6913 u74 74) u119 119),Z1490,Z1490⟩,⟨Z2295,(R Z7350 u89 89),Z2295,Z2295⟩,⟨Z3620,(R Z7783 u119 119),Z3620,Z3620⟩⟩,⟨⟨Z660,Z5198,Z660,Z660⟩,⟨Z1723,(R Z7068 u82 82),Z1723,Z1723⟩,⟨(R Z2677 u114 114),Z7452,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3859⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R Z6719 u68 68) u85 85),(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z1954,(R Z7159 u119 119),Z1954,Z1954⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7555 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4484,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6827 u68 68) u85 85),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2189,Z7297,Z2189,Z2189⟩,⟨Z3447,(R (R Z7678 u85 85) u119 119),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z450 65),Z4929,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1535 32),(R Z6953 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7380,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3680⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z5962 u68 68) u74 74),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1800,(R Z7089 u82 82),Z1800,Z1800⟩,⟨Z2748,(R (R Z7495 u82 82) u83 83),Z2748,Z2748⟩,Z3881⟩,⟨⟨Z1105,(R Z6742 u68 68),Z1105,Z1105⟩,⟨Z1990,(R (R Z7189 u74 74) u83 83),Z1990,Z1990⟩,⟨Z3054,(R (R Z7579 u83 83) u89 89),Z3054,Z3054⟩,Z4216⟩⟩,⟨⟨⟨Z247,Z4554,Z247,Z247⟩,⟨Z1385,(R Z6851 u68 68),Z1385,Z1385⟩,⟨Z2218,(R Z7317 u82 82),Z2218,Z2218⟩,⟨Z3503,(R (R Z7701 u89 89) u119 119),Z3503,Z3503⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4966,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6976 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),(R Z7406 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3758⟩,⟨⟨(R Z774 u111 111),(R Z6193 u74 74),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1850,(R Z7109 u85 85),Z1850,Z1850⟩,⟨(R Z2786 u114 114),(R (R Z7513 u82 82) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4034⟩,⟨⟨Z1161,(R (R Z6761 u68 68) u74 74),Z1161,Z1161⟩,⟨(R u48 Z2035 48),(R (R Z7212 u74 74) u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3156,(R Z7604 u83 83),Z3156,Z3156⟩,Z4278⟩⟩,⟨⟨⟨Z300,Z4622,Z300,Z300⟩,⟨(R u32 Z1432 32),(R Z6888 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),(R Z7333 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3560,Z7734,Z3560,Z3560⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4997,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1642 32),(R (R Z7041 u74 74) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z7427 u85 85),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3813⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6363 u82 82),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1919,Z7131,Z1919,Z1919⟩,⟨(R (R Z2887 u119 119) u128 128),(R Z7533 u82 82),(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩,Z4086⟩,⟨⟨(R u32 Z1216 32),(R Z6785 u68 68),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),(R (R Z7231 u74 74) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R u127 (R Z3259 u119 119) 127) u128 128),(R Z7630 u83 83),(R (R u127 (R Z3259 u119 119) 127) u128 128),(R (R u127 (R Z3259 u119 119) 127) u128 128)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4434,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1310,(R (R Z6810 u68 68) u83 83),Z1310,Z1310⟩,⟨Z2158,(R Z7255 u74 74),Z2158,Z2158⟩,⟨Z3393,(R Z7655 u85 85),Z3393,Z3393⟩⟩,⟨⟨Z379,(R Z4722 u124 124),Z379,Z379⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6932 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2306,Z7356,Z2306,Z2306⟩,⟨Z3651,(R Z7813 u119 119),Z3651,Z3651⟩⟩,⟨⟨Z669,Z5375,Z669,Z669⟩,⟨(R (R Z1761 u66 66) u114 114),Z7073,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u49 Z2687 49),Z7467,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3863⟩,⟨⟨Z1046,(R Z6724 u68 68),Z1046,Z1046⟩,⟨Z1962,(R Z7169 u119 119),Z1962,Z1962⟩,⟨(R (R Z2994 u114 114) u124 124),(R Z7560 u82 82),(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩,Z4170⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4498,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1368,(R (R Z6831 u68 68) u89 89),Z1368,Z1368⟩,⟨Z2201,(R Z7303 u119 119),Z2201,Z2201⟩,⟨Z3454,(R Z7688 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R u2 Z474 2),(R Z4934 u124 124),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1549 96),(R Z6957 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R Z7393 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3704⟩,⟨⟨Z745,(R (R Z5987 u68 68) u89 89),Z745,Z745⟩,⟨Z1815,(R Z7094 u82 82),Z1815,Z1815⟩,⟨(R Z2755 u50 50),(R (R Z7499 u82 82) u83 83),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3986⟩,⟨⟨Z1137,(R (R Z6748 u68 68) u74 74),Z1137,Z1137⟩,⟨Z2002,(R Z7200 u74 74),Z2002,Z2002⟩,⟨Z3075,(R (R (R Z7584 u83 83) u89 89) u119 119),Z3075,Z3075⟩,Z4230⟩⟩,⟨⟨⟨Z263,Z4566,Z263,Z263⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z6860 u68 68),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2225,(R (R Z7321 u83 83) u89 89),Z2225,Z2225⟩,⟨Z3517,(R (R Z7708 u89 89) u119 119),Z3517,Z3517⟩⟩,⟨⟨Z557,Z4971,Z557,Z557⟩,⟨(R u96 Z1601 96),(R Z6987 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2463 48),(R Z7413 u83 83),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6209 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1867 u68 68),(R Z7113 u85 85),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2809 u51 51) u63 63),(R (R Z7517 u82 82) u89 89),(R (R Z2809 u51 51) u63 63),(R (R Z2809 u51 51) u63 63)⟩,Z4054⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6766 u68 68) u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2045 48),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3181,(R (R Z7614 u83 83) u119 119),Z3181,Z3181⟩,Z4294⟩⟩,⟨⟨⟨Z320,(R Z4638 u124 124),Z320,Z320⟩,⟨(R u96 Z1450 96),Z6893,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R Z7337 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3566,Z7739,Z3566,Z3566⟩⟩,⟨⟨Z618,Z5030,Z618,Z618⟩,⟨(R u96 Z1646 96),(R Z7050 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2628,(R Z7432 u85 85),Z2628,Z2628⟩,Z3826⟩,⟨⟨Z991,(R Z6415 u83 83),Z991,Z991⟩,⟨Z1924,Z7139,Z1924,Z1924⟩,⟨(R Z2892 u128 128),(R Z7537 u82 82),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z4102⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z6793 u68 68) u82 82) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,(R (R Z7235 u74 74) u85 85),Z2084,Z2084⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7635 u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4450,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1316,(R (R Z6816 u68 68) u83 83),Z1316,Z1316⟩,⟨Z2165,(R Z7280 u74 74),Z2165,Z2165⟩,⟨Z3399,(R Z7662 u85 85),Z3399,Z3399⟩⟩,⟨⟨Z395,Z4921,Z395,Z395⟩,⟨(R u32 Z1520 32),Z6945,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,Z7361,Z2315,Z2315⟩,⟨Z3663,(R Z7839 u119 119),Z3663,Z3663⟩⟩,⟨⟨Z693,Z5432,Z693,Z693⟩,⟨Z1770,(R Z7078 u119 119),Z1770,Z1770⟩,⟨(R u49 Z2694 49),(R Z7485 u119 119),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3869⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6731 u68 68) u74 74),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1971 u110 110),(R (R Z7177 u74 74) u89 89),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2999,(R Z7565 u82 82),Z2999,Z2999⟩,Z4190⟩⟩,⟨⟨⟨Z160,Z4518,Z160,Z160⟩,⟨Z1374,(R (R Z6837 u68 68) u89 89),Z1374,Z1374⟩,⟨Z2206,(R (R Z7308 u82 82) u85 85),Z2206,Z2206⟩,⟨Z3462,(R Z7692 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u2 Z479 2),Z4940,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1559 96),(R Z6966 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R (R Z7398 u82 82) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3716⟩,⟨⟨Z749,(R Z6115 u82 82),Z749,Z749⟩,⟨Z1822,(R Z7099 u83 83),Z1822,Z1822⟩,⟨Z2774,(R (R Z7504 u82 82) u85 85),Z2774,Z2774⟩,Z4002⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z6752 u68 68) u74 74) u85 85),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2016,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2016,Z2016⟩,⟨Z3115,(R (R Z7593 u83 83) u119 119),Z3115,Z3115⟩,Z4246⟩⟩,⟨⟨⟨Z288,Z4582,Z288,Z288⟩,⟨(R u32 Z1418 32),(R Z6871 u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2235,(R Z7325 u83 83),Z2235,Z2235⟩,⟨Z3524,(R Z7715 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z564,(R Z4976 u124 124),Z564,Z564⟩,⟨(R u127 (R u96 Z1605 96) 127),Z7004,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7419 u83 83) u119 119),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3767⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6315,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1873,(R Z7119 u89 89),Z1873,Z1873⟩,⟨Z2841,(R Z7522 u82 82),Z2841,Z2841⟩,Z4064⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R Z6775 u68 68) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2058 112),(R (R Z7220 u74 74) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3191,(R (R Z7619 u83 83) u119 119),Z3191,Z3191⟩,Z4314⟩⟩,⟨⟨⟨Z335,Z4658,Z335,Z335⟩,⟨Z1466,(R Z6902 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z7342 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3595,(R Z7759 u119 119),Z3595,Z3595⟩⟩,⟨⟨Z634,Z5078,Z634,Z634⟩,⟨(R u96 Z1652 96),(R Z7056 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2648,(R Z7436 u89 89),Z2648,Z2648⟩,Z3831⟩,⟨⟨Z997,Z6541,Z997,Z997⟩,⟨Z1932,Z7146,Z1932,Z1932⟩,⟨(R u113 Z2930 113),(R Z7545 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4122⟩,⟨⟨(R u96 Z1238 96),(R (R Z6797 u68 68) u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,(R (R Z7239 u74 74) u89 89),Z2110,Z2110⟩,⟨Z3322,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3322,Z3322⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4470,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1330,(R (R Z6820 u68 68) u85 85),Z1330,Z1330⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z7293 u82 82),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3433,(R Z7670 u85 85),Z3433,Z3433⟩⟩,⟨⟨(R Z404 u68 68),Z4925,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1531 32),(R Z6949 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,Z7369,Z2340,Z2340⟩,Z3670⟩,⟨⟨Z705,Z5606,Z705,Z705⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7084 u82 82) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2712 113),(R (R Z7491 u82 82) u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3874⟩,⟨⟨Z1100,(R (R Z6736 u68 68) u85 85),Z1100,Z1100⟩,⟨(R Z1976 u110 110),(R (R Z7184 u74 74) u119 119),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7570 u83 83) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4534,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1378,(R Z6842 u68 68),Z1378,Z1378⟩,⟨Z2212,(R Z7313 u82 82),Z2212,Z2212⟩,⟨Z3467,(R Z7696 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z522,Z4945,Z522,Z522⟩,⟨(R u32 Z1573 32),(R Z6972 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R Z7402 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3724⟩,⟨⟨Z767,(R (R Z6178 u74 74) u82 82),Z767,Z767⟩,⟨Z1843,(R Z7104 u83 83),Z1843,Z1843⟩,⟨(R Z2781 u114 114),(R (R Z7509 u82 82) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4018⟩,⟨⟨Z1151,(R (R Z6756 u68 68) u74 74),Z1151,Z1151⟩,⟨(R (R Z2028 u111 111) u119 119),(R (R Z7208 u74 74) u82 82),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u127 Z3135 127),(R Z7598 u83 83),(R u127 Z3135 127),(R u127 Z3135 127)⟩,Z4262⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4602,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1425 32),(R (R Z6880 u68 68) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2240 u111 111),(R Z7329 u83 83),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3553,(R Z7724 u89 89),Z3553,Z3553⟩⟩,⟨⟨Z590,Z4993,Z590,Z590⟩,⟨(R u32 Z1627 32),(R Z7023 u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2514 113),(R (R Z7423 u85 85) u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3774⟩,⟨⟨(R u2 Z897 2),(R (R Z6357 u82 82) u89 89),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1899,(R (R Z7124 u89 89) u119 119),Z1899,Z1899⟩,⟨Z2866,(R (R Z7527 u82 82) u119 119),Z2866,Z2866⟩,Z4074⟩,⟨⟨(R u32 Z1209 32),(R (R Z6781 u68 68) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R (R Z7225 u74 74) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7626 u83 83),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4330⟩⟩,⟨⟨⟨Z348,Z4678,Z348,Z348⟩,⟨Z1484,(R (R Z6906 u74 74) u89 89),Z1484,Z1484⟩,⟨(R u112 Z2279 112),(R Z7346 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3616,Z7770,Z3616,Z3616⟩⟩,⟨⟨Z648,Z5158,Z648,Z648⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7060,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7441 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3852⟩,⟨⟨Z1014,Z6641,Z1014,Z1014⟩,⟨Z1948,(R Z7154 u119 119),Z1948,Z1948⟩,⟨Z2958,(R Z7551 u82 82),Z2958,Z2958⟩,Z4138⟩,⟨⟨(R u96 Z1245 96),(R (R Z6801 u68 68) u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2134,(R (R Z7243 u74 74) u89 89),Z2134,Z2134⟩,⟨Z3333,(R Z7644 u85 85),Z3333,Z3333⟩,Z4398⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27788 ok27788)
