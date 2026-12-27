import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s39884 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3227955) (lf 9224065673668950442006) (lf 548875)) (node (lf 161631833489447) (lf 7822131141761518780444) (lf 161631833489447) (lf 161631833489447)) (node (lf 118211393151111) (lf 909815644542287880) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810593) (lf 7305649318299359805448) (lf 1810593) (lf 1810593))) (node (node (lf 42333143965709) (lf 3195235) (lf 9076689881661633511450) (lf 42333143965709)) (node (lf 1450159) (lf 8043564129339985739806) (lf 1450159) (lf 1450159)) (node (lf 59928551661581) (lf 13154656324) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132188991536) (lf 6125012663782550487052) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1237015) (lf 837756396606275614) (lf 9076707902657212792870) (lf 1237015)) (node (lf 8120639543) (lf 9372080988917983051816) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369477) (lf 1157562553523453978) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727731871803) (lf 9076473702282449567758) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983818403986) (lf 8043600150440423374864) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 9372026955618059157562) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139035) (lf 1107996569813041226) (lf 138003542139035) (lf 138003542139035)) (node (lf 3318163) (lf 10067214358) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 7453367393773962166294) (lf 9597689991)) (node (lf 26940786647049) (lf 8043591149838238384156) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 1157507577001721868) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876133) (lf 9224254817156718952456) (lf 1876133) (lf 1876133))) (node (node (lf 7527046286980976582788) (lf 3285391) (lf 7305658340891777351716) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 8855274911780210950174) (lf 3288702993) (lf 3288702993)) (node (lf 52232104534087) (lf 15570313320) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980418773) (lf 7453232280287582666764) (lf 16980418773) (lf 16980418773))) (node (node (lf 118208171532435) (lf 1135007169977540662) (lf 9076689904751377694788) (lf 118208171532435)) (node (lf 16711622809) (lf 7896107279136445759534) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 1157532867514368038) (lf 65426780905495) (lf 65426780905495)) (node (lf 138005018534075) (lf 738668409717555214) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 17044242358287) (lf 6862891440528599253016) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 9298140910026889052236) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 137449758998636) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 111061680865316) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188972293469110281) (lf 3162443) (lf 1125982378402660374) (lf 1188972293469110281)) (node (lf 128104447385737) (lf 7527172387765978988572) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 17248141326) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 9224416946743304585224) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113809185431687) (lf 3473785) (lf 9076689887159191650340) (lf 113809185431687)) (node (lf 20535787572) (lf 9150566932148176764958) (lf 20535787572) (lf 20535787572)) (node (lf 13893197967) (lf 891801246972297238) (lf 13893197967) (lf 13893197967)) (node (lf 140204444672243) (lf 909804097791148044) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 828750302635278472) (lf 1144046259834699888) (lf 909835981883523142) (lf 828750302635278472)) (node (lf 1126004373065261210) (lf 8043681236124437119030) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401673) (lf 1157533969039278148) (lf 5973401673) (lf 5973401673)) (node (lf 69827243728991) (lf 8560172033800502018062) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 7010483411371519295630) (lf 7895963151853741735960) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 581699) (lf 9298239996915272777818) (lf 581699) (lf 581699)) (node (lf 6376087639) (lf 7453124191697502322696) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 13154009156) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379382255801213173892) (lf 3424597) (lf 747682206042079258) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 6715371534432717832222) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 1157552657113350158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 90169349013516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398537) (lf 3359103) (lf 9224480012531250675748) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 7896107275837910876200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027448525) (lf 1157562553255018518) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070709319761976) (lf 108861181181966) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10404224882845128286218) (lf 7379409277394614468624) (lf 1107996566927065162) (lf 10404224882845128286218)) (node (lf 12684992669) (lf 9372062982216054931510) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1157536168196784198) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 78072574001166) (lf 1056893) (lf 1056893))) (node (node (lf 160531650773029) (lf 7896107267041817853976) (lf 160531650773029) (lf 160531650773029)) (node (lf 117111478853765) (lf 725157614459142152) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 135249057988616) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 15570108498) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 738672807764066326) (lf 1597573)) (node (lf 819750800968704134) (lf 9150296715071022415900) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 963883583311200390) (lf 1044923633363648520) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2105553) (lf 738665112927502344) (lf 2105553) (lf 2105553))) (node (node (lf 9887797121271134789642) (lf 3342691) (lf 9076707896060143026202) (lf 9887797121271134789642)) (node (lf 1433767) (lf 7379517371482252951582) (lf 1433767) (lf 1433767)) (node (lf 114912724082829) (lf 13288611910) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011328954544) (lf 8559982881516640485388) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 47832447049751) (lf 981871586225709086) (lf 1107976775717765158) (lf 47832447049751)) (node (lf 3825541145) (lf 9371864818334892130348) (lf 3825541145) (lf 3825541145)) (node (lf 1531274456747122756) (lf 882795697723179044) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 67627146502203) (lf 7231817309306648477710) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 51129237069837) (lf 7822320286348798918672) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 9371864833728054919240) (lf 12819226783) (lf 12819226783)) (node (lf 138003407790235) (lf 127554154201170) (lf 138003407790235) (lf 138003407790235)) (node (lf 3449251) (lf 91269800181786) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 9076680872263355498518) (lf 10134610055)) (node (lf 97318121824421) (lf 8043600157037493141532) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 882794047046451212) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 891787500258377736) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43431850270731) (lf 3482023) (lf 9076545771971115532324) (lf 43431850270731)) (node (lf 11879702701) (lf 7600959365160463040542) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588720590862) (lf 16509747233) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135043461781291188) (lf 9076545758776975998988) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 7896026205551489900690) (lf 981894683016511560) (lf 9076707919149887209540) (lf 7896026205551489900690)) (node (lf 67624059232283) (lf 9372080992216517935150) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441649815) (lf 1157536166049300518) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135045111048782010) (lf 9224110705267177717774) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 52228882915343) (lf 8043483061248158040088) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 9372062994310682837068) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 5239505895649074839560) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 135250937036836) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110510650499207) (lf 3293515) (lf 6125057707475405668378) (lf 110510650499207)) (node (lf 8560118009301034123428) (lf 8043708243428550230044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 50033081294923) (lf 738678859104550926) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255283307) (lf 5534662810227242549260) (lf 8255283307) (lf 8255283307))) (node (node (lf 113811198828687) (lf 3219847) (lf 909817291930681380) (lf 113811198828687)) (node (lf 4094074917) (lf 9372026940224896368670) (lf 4094074917) (lf 4094074917)) (node (lf 14966972559) (lf 88520753037334) (lf 14966972559) (lf 14966972559)) (node (lf 140204310421687) (lf 76973062373388) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 972878685320454280) (lf 1144052856904466556) (lf 9224281872839343685702) (lf 972878685320454280)) (node (lf 4094074909) (lf 9298077847537477845046) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 141300398178372) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577273406) (lf 7453376396575170412558) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 8191210140627843072142) (lf 7379481339386699038744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630403) (lf 9372081016405773746266) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 9076437670186895654920) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 137452107808836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454317793767399556) (lf 3539287) (lf 9224119719063502241818) (lf 7379454317793767399556)) (node (lf 11879686309) (lf 8043537107742221467678) (lf 11879686309) (lf 11879686309)) (node (lf 981897982156300482) (lf 1107963582316724238) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13429788191944845393964) (lf 111060070252556) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 8560172046994641551398) (lf 82209907429036952849055752)) (node (lf 105015642742935) (lf 9298077839840896450600) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027432137) (lf 882794047985975322) (lf 14027432137) (lf 14027432137)) (node (lf 136905775456441) (lf 9530343438) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87421711769747) (lf 8043492064049366286352) (lf 1107996566927278154) (lf 87421711769747)) (node (lf 4228341807) (lf 9371846811632964010042) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978075) (lf 1157552660871446598) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105597) (lf 9076842997451894620174) (lf 2105597) (lf 2105597))) (node (node (lf 95119098552453) (lf 9371909843336049639448) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 725162012505718792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778321) (lf 7453160220494521352200) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 15570141288) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 106662426886276) (lf 3522871) (lf 9224110709665224228886) (lf 106662426886276)) (node (lf 100067236438150) (lf 7379454319987958022172) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259987013) (lf 1107974028146950152) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 7453232278088559411208) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3342697) (lf 1125984577425915930) (lf 112711552868493)) (node (lf 105015105872015) (lf 9150404802561591132190) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769924) (lf 13557047370) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712097973) (lf 7305649320498383061004) (lf 16712097973) (lf 16712097973))) (node (node (lf 87421443301523) (lf 1080956277062393896) (lf 9224416963235979001894) (lf 87421443301523)) (node (lf 12416639145) (lf 9372026947921477763116) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 1157536165915082788) (lf 1761367) (lf 1761367)) (node (lf 13946297033705294348346) (lf 8559982882616152113166) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10478164998020239958028) (lf 9371846788543219826704) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516157) (lf 9150566955237920948296) (lf 516157) (lf 516157)) (node (lf 9224371956933029609626) (lf 135250735710290) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 10335436826) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 891795196839772182) (lf 13355901063)) (node (lf 97318121824393) (lf 7600896313666168111132) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 1157536164304470028) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598065704) (lf 909801898767892488) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 25840603750411) (lf 3252619) (lf 8560172045895129923620) (lf 25840603750411)) (node (lf 11879686313) (lf 8043699237328807100446) (lf 11879686313) (lf 11879686313)) (node (lf 14027448519) (lf 17249026170) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 882782500026875916) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1144026468625399884) (lf 1107993268392181828) (lf 1253401)) (node (lf 11585104751533025091610) (lf 9372026952319524274228) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804116066455) (lf 1157552658723962918) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732019261) (lf 747675608972312590) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572614550798358) (lf 6641539518842936737816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 9372026969911710318676) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 6124949611188743929864) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 111061815083046) (lf 3293463) (lf 3293463)))) (node (node (node (lf 92919001325701) (lf 3359055) (lf 738675006787321882) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 8855419025868775440412) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 50032947060747) (lf 1157532865903755278) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930667) (lf 7231763265011608305676) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927837191354318991) (lf 3342715) (lf 90167201906724) (lf 927837191354318991)) (node (lf 103366442524836) (lf 8855220874082240544808) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965263) (lf 1044923634303172630) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822262) (lf 1107962482066817036) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 50029859676187) (lf 7526956208386795044880) (lf 1126008766681727046) (lf 50029859676187)) (node (lf 8389107741) (lf 8043744286519220420662) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 107762944933956) (lf 8120901657) (lf 8120901657)) (node (lf 17114816735) (lf 9076689875064563744782) (lf 17114816735) (lf 17114816735))) (node (node (lf 270361) (lf 7896026202248525037592) (lf 270361) (lf 270361)) (node (lf 11953868503918762827842) (lf 9372081032898448162936) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6375989279) (lf 90169080578056) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 13288439878) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1812062219) (lf 3375457) (lf 8560172040397571784730) (lf 1812062219)) (node (lf 12684992653) (lf 6862963501421172195358) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 10805755926) (lf 1679437) (lf 1679437)) (node (lf 17114456239) (lf 135249326424076) (lf 17114456239) (lf 17114456239))) (node (node (lf 97316510998665) (lf 981891931351760920) (lf 7453376409769309945894) (lf 97316510998665)) (node (lf 855785096552431766) (lf 9150548923247225389096) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14027399313) (lf 909815645750247450) (lf 14027399313) (lf 14027399313)) (node (lf 16711884985) (lf 6051207674188580175886) (lf 16711884985) (lf 16711884985))) (node (node (lf 120409073885339) (lf 9297915697060171284496) (lf 135247849947218) (lf 120409073885339)) (node (lf 4228309023) (lf 8043708259921224646714) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195803) (lf 1157560357452955718) (lf 67626341195803) (lf 67626341195803)) (node (lf 3187075) (lf 84672461881366) (lf 3187075) (lf 3187075))) (node (node (lf 125906229502117) (lf 9372080980121890029592) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 747686057956655112) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 7231817306008113594376) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 16778215532) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 11074117765) (lf 3408193) (lf 8560036930209727168534) (lf 11074117765)) (node (lf 22542605918217) (lf 6862972507520915324956) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 725157614727577612) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 7453367386077380771848) (lf 1908965) (lf 1908965))) (node (node (lf 918820095555379332) (lf 3195245) (lf 1107970178648211482) (lf 918820095555379332)) (node (lf 3288719405) (lf 7600896314765679738910) (lf 3288719405) (lf 3288719405)) (node (lf 990906280989720716) (lf 1056850) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980582629) (lf 738667311950757900) (lf 16980582629) (lf 16980582629))) (node (node (lf 118208171548823) (lf 981891933230809140) (lf 7453376426261984362564) (lf 118208171548823)) (node (lf 12416622745) (lf 7600878309163263246382) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 90170758889508) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 6125057700878335901710) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 990895282853224602) (lf 9372026932528314974224) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 499761) (lf 9372081006510169096264) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 1157560359734657128) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 137449289236506) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3293511) (lf 9076707893861119770646) (lf 22541666230281)) (node (lf 128104447402121) (lf 8855274910680699322396) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 141296640294924) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 74774039117832) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961448981879765196810) (lf 3375481) (lf 7453376408669798318116) (lf 9961448981879765196810)) (node (lf 16174686377) (lf 8043744273325080887326) (lf 16174686377) (lf 16174686377)) (node (lf 13893198023) (lf 747686058896179222) (lf 13893198023) (lf 13893198023)) (node (lf 69826975031351) (lf 891789699281633292) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028833030774792) (lf 1135026965952036954) (lf 9224416979728653418564) (lf 10330573028833030774792)) (node (lf 12819325083) (lf 8043618185729653817398) (lf 12819325083) (lf 12819325083)) (node (lf 1108004270018969750) (lf 1157560355305472038) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980599005) (lf 9224119712466432475150) (lf 16980599005) (lf 16980599005))) (node (node (lf 105014032031887) (lf 7600770210677578252312) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 9372026971011221946454) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 6051171642093026263048) (lf 16980353229) (lf 16980353229)) (node (lf 3473689) (lf 135251071254566) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 3277139) (lf 9224110711864247484442) (lf 110511187435657)) (node (lf 1425580) (lf 9298239962830412316700) (lf 1425580) (lf 1425580)) (node (lf 58829174300683) (lf 88520216166414) (lf 58829174300683) (lf 58829174300683)) (node (lf 59930564993069) (lf 8559928838321111941132) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 26939175854093) (lf 3441021) (lf 9076843009546522525732) (lf 26939175854093)) (node (lf 3691307031) (lf 9150404808059149271080) (lf 3691307031) (lf 3691307031)) (node (lf 5436448785) (lf 1107967979624341526) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 84671925010446) (lf 2039929) (lf 2039929))) (node (node (lf 32437673615371) (lf 7379400270195359711248) (lf 1126008766681940038) (lf 32437673615371)) (node (lf 16980091067) (lf 9150666024534118629430) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 1157560357318737988) (lf 14564384921) (lf 14564384921)) (node (lf 140204310257855) (lf 909805197302775822) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319065) (lf 8043618169236979400728) (lf 1319065) (lf 1319065)) (node (lf 1459212463857246274) (lf 141300800765985) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 17114587355) (lf 111059801817096) (lf 17114587355) (lf 17114587355)) (node (lf 3522847) (lf 127556905664586) (lf 3522847) (lf 3522847)))) (node (node (node (lf 15944059559947) (lf 3490145) (lf 7453376403172240179226) (lf 15944059559947)) (node (lf 1360121175547961358) (lf 6862972508620426952734) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 42336231399437) (lf 17248321572) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654084542638) (lf 675616915422625804) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7674638256168252850312) (lf 878304192388087836) (lf 9076689888258703278118) (lf 7674638256168252850312)) (node (lf 9076653869361651826838) (lf 9298239969427482083368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1522263958689046594) (lf 1157552657918656538) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827377979483) (lf 7453160223793056235534) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073868947) (lf 8043564121643404345360) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341855) (lf 9150566947541339553850) (lf 8523341855) (lf 8523341855)) (node (lf 67626072629275) (lf 141300800831562) (lf 67626072629275) (lf 67626072629275)) (node (lf 3252619) (lf 108861718052886) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 6862900449926877265948) (lf 1368103) (lf 1368103)) (node (lf 1468220762757849154) (lf 882780302412906504) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1826977) (lf 693629116653715464) (lf 1826977) (lf 1826977)) (node (lf 3457327) (lf 7305604289999667413014) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 17314627594) (lf 3277107) (lf 7231862349700968775702) (lf 17314627594)) (node (lf 161631833538599) (lf 7895918118056491204636) (lf 161631833538599) (lf 161631833538599)) (node (lf 963883583378350274) (lf 1157536164036034568) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1777873) (lf 7453223270889304653832) (lf 1777873) (lf 1777873))) (node (node (lf 42334217707533) (lf 3228003) (lf 9224263834251578359834) (lf 42334217707533)) (node (lf 11879702695) (lf 6862999530218191224862) (lf 11879702695) (lf 11879702695)) (node (lf 100344237589254090412032012) (lf 13154394180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132188794928) (lf 7231817308207136849932) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 30238650343447) (lf 878304192522305566) (lf 9224281855247157641254) (lf 30238650343447)) (node (lf 3825639465) (lf 9371765739143089799212) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 747687708901818404) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827243630683) (lf 9224047654872394416142) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 981886983952621714) (lf 9371765723749927010320) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292335) (lf 9372080998813587701818) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 1157560357721391178) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326211) (lf 135249997512726) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 882787995840184342) (lf 10134560903)) (node (lf 57727112224777) (lf 6863008536317934354460) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 725164211797442572) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 7453376393276635529224) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3408241) (lf 7453232293481722200100) (lf 1171471)) (node (lf 3288670225) (lf 9150422816960100646942) (lf 3288670225) (lf 3288670225)) (node (lf 43435743043599) (lf 17248878696) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980418741) (lf 747674509460684812) (lf 16980418741) (lf 16980418741))) (node (node (lf 118209782210711) (lf 1144014369366499382) (lf 909834882371895364) (lf 118209782210711)) (node (lf 9150418326558640242840) (lf 9371864819434403758126) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103367511432038939215151126) (lf 891803996489564198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663513306) (lf 8560027918612425900046) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 34636696870935) (lf 7379400274593406222360) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 9298239989218691383372) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 141304022384748) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 11006525476) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989886728896521) (lf 3195211) (lf 9076843001849941131286) (lf 1188989886728896521)) (node (lf 128104984289417) (lf 8043681221830785957916) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 725162012908371982) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020815994978472) (lf 1107960283043561480) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113810124972175) (lf 3506553) (lf 9224263839749136498724) (lf 113810124972175)) (node (lf 20535787574) (lf 9298140884738121613342) (lf 20535787574) (lf 20535787574)) (node (lf 14966972615) (lf 1157533965952270358) (lf 14966972615) (lf 14966972615)) (node (lf 140204444672215) (lf 9076707888363561631756) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972865490711134344) (lf 1135043453861691459) (lf 8560199086184591867974) (lf 972865490711134344)) (node (lf 4094124085) (lf 8855337975369133785142) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 909834887673495620) (lf 8120901719) (lf 8120901719)) (node (lf 69827243728959) (lf 882783599538503694) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 8191075032088930599054) (lf 8855193843688383250456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 614467) (lf 9372026973210245202010) (lf 614467) (lf 614467)) (node (lf 6376087631) (lf 639585919380340744) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 127556503011396) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454313395251101828) (lf 3539285) (lf 8560036932408750424090) (lf 7379454313395251101828)) (node (lf 11068316686594672459788) (lf 6862945487022662680606) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99740291233316286277107722) (lf 88520216379406) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408012) (lf 91268860657676) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 82208726765350394861289480) (lf 3383707) (lf 7305793449980110340134) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 8043681228427855724584) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448521) (lf 738678859909857306) (lf 14027448521) (lf 14027448521)) (node (lf 16712130793) (lf 111060204470286) (lf 16712130793) (lf 16712130793))) (node (node (lf 10404368998033204142090) (lf 7526983229984559317008) (lf 1126010965704982602) (lf 10404368998033204142090)) (node (lf 16980091053) (lf 9372080996614564446262) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 108862456348742) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 1107963581578231822) (lf 1056889) (lf 1056889))) (node (node (lf 160532187643941) (lf 9298059816646293913624) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747289221) (lf 1157503178686709768) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587343) (lf 137448081276936) (lf 17114587343) (lf 17114587343)) (node (lf 3309861) (lf 884818) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 8560027923010472411158) (lf 1204359)) (node (lf 100067236446375) (lf 9297870667660967264284) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 1157552656710696968) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 9076536749378697986056) (lf 1712289) (lf 1712289))) (node (node (lf 95117487743109) (lf 3178857) (lf 1044919782925287450) (lf 95117487743109)) (node (lf 12819226767) (lf 7600878300367170224158) (lf 12819226767) (lf 12819226767)) (node (lf 121509793849541) (lf 17248600134) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023667) (lf 693631315676971020) (lf 2023667) (lf 2023667))) (node (node (lf 1252030385236410391) (lf 981891931754414110) (lf 1125991174495682598) (lf 1252030385236410391)) (node (lf 8120639529) (lf 9371909854331165917228) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 882795695575695396) (lf 14564368581) (lf 14564368581)) (node (lf 13946306041455445885018) (lf 7305604285601620901902) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 10478164982626875817996) (lf 7896107262643771342864) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114325167) (lf 8855401035659521736776) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967399051466) (lf 141302814277714) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3482023) (lf 107762474844186) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 9224254824853300346902) (lf 11208351879)) (node (lf 101716168335525) (lf 9150404801462079504412) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 1157532865769537548) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 9076689871766028861448) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 3506545) (lf 7305793448880598712356) (lf 25840603766799)) (node (lf 11879702697) (lf 7896107270340352737310) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 16510099574) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117025763797401780) (lf 7453367388276404027404) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 7896026202252887867526) (lf 981896882039767116) (lf 9224281871739832057924) (lf 7896026202252887867526)) (node (lf 4228341787) (lf 8043618184630142189620) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415255) (lf 91270270304294) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052310303523002) (lf 7231871352502177021966) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 52231030431771) (lf 9371648634557661675544) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 9372081008709192351820) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 76974940848136) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 137449960325156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261111943) (lf 3342667) (lf 7231862351899992031258) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 8043735265026314502172) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 58829174317131) (lf 747686058359308302) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742795) (lf 5682236762817187397644) (lf 7315742795) (lf 7315742795))) (node (node (lf 783713206245908614) (lf 3244411) (lf 9076707901557701165092) (lf 783713206245908614)) (node (lf 1387141674337476644) (lf 9372062969021915398174) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 8191291231262545068174) (lf 82472029798422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 135805995245751) (lf 1107962482066604044) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 5829855753602429288464) (lf 1044943972181098566) (lf 1269787)) (node (lf 8389107765) (lf 9371864823832450269238) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 1044942876494856260) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893308837950) (lf 891790797048430606) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1318945) (lf 7527055291976643887128) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 9298276037806919712880) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 9224011622776840503304) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 111063962566726) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 7305793443383040573466) (lf 1006739467)) (node (lf 11879686285) (lf 8855193846986918133790) (lf 11879686285) (lf 11879686285)) (node (lf 113263389532354) (lf 1157560353694859278) (lf 113263389532354) (lf 113263389532354)) (node (lf 17114734799) (lf 9395912716) (lf 17114734799) (lf 17114734799))) (node (node (lf 79724190736521) (lf 3539327) (lf 882796793678037030) (lf 79724190736521)) (node (lf 135802505322663) (lf 9371864816135868874792) (lf 135802505322663) (lf 135802505322663)) (node (lf 16174948557) (lf 1157532866709061658) (lf 16174948557) (lf 16174948557)) (node (lf 136905775325369) (lf 135249460641806) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102815008792731) (lf 7379454313390888255504) (lf 9224480033421971603530) (lf 102815008792731)) (node (lf 4228341791) (lf 8043699252721969889338) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905995) (lf 108862456561734) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 1107963581578444814) (lf 2105593) (lf 2105593))) (node (node (lf 125905692598437) (lf 9298239960631389061144) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 1157507576733286408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761945) (lf 675614716399370248) (lf 761945) (lf 761945)) (node (lf 3227943) (lf 135255500439656) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 9463472261) (lf 3506491) (lf 7231871356900223533078) (lf 9463472261)) (node (lf 1384489) (lf 8043537106642709839900) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 1157560353292206088) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 747672310437429256) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3457387) (lf 1044919783193903130) (lf 112711552835717)) (node (lf 12819226791) (lf 9371765731446508404766) (lf 12819226791) (lf 12819226791)) (node (lf 936861435992506508) (lf 17248632906) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980533461) (lf 7453223273088327909388) (lf 16980533461) (lf 16980533461))) (node (node (lf 100615582834835) (lf 981891932693938220) (lf 1107976775717978150) (lf 100615582834835)) (node (lf 12416639129) (lf 9298276000423524368428) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587207) (lf 90165456699425) (lf 48934106587207) (lf 48934106587207)) (node (lf 13946306040904549089338) (lf 693632415188598798) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 103914386186381) (lf 9371864802941729341456) (lf 103914386186381) (lf 103914386186381)) (node (lf 516153) (lf 9298239987019668127816) (lf 516153) (lf 516153)) (node (lf 1126020867820175514) (lf 141303753916498) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3178761) (lf 127553684439066) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 9076689879462610255894) (lf 13356032135)) (node (lf 128104984289447) (lf 7822257242551085383708) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 88520081948684) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 9076707886164538376200) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43432789794827) (lf 3277175) (lf 882795694166409252) (lf 43432789794827)) (node (lf 11879686289) (lf 7896134291938117009438) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 725164212468531222) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511255) (lf 9076680866765797359628) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 31337759301641) (lf 981897981551394894) (lf 1126007667170099268) (lf 31337759301641)) (node (lf 12685107355) (lf 9372080995515052818484) (lf 12685107355) (lf 12685107355)) (node (lf 1108007568621101254) (lf 91270270517286) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14020102025499227553852) (lf 8560036925811680657422) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 86441664369572614550798350) (lf 6862900447727854010392) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 8855419057754612645974) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 78074452492296) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 11140743206) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110511187370117) (lf 3162451) (lf 8560027925209495666714) (lf 110511187370117)) (node (lf 12550791341) (lf 9150566931048665137180) (lf 12550791341) (lf 12550791341)) (node (lf 58829040082955) (lf 891801246435426318) (lf 58829040082955) (lf 58829040082955)) (node (lf 62129722712141) (lf 7305550241306580729868) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 927837191354310790) (lf 3375485) (lf 1107975676206137380) (lf 927837191354310790)) (node (lf 1499191) (lf 7379517376979811090472) (lf 1499191) (lf 1499191)) (node (lf 5436465169) (lf 1157552657650221078) (lf 5436465169) (lf 5436465169)) (node (lf 1117028513516011702) (lf 1125976880844734476) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 32437539397643) (lf 7895891089861657165840) (lf 1044943972449714246) (lf 32437539397643)) (node (lf 12685107381) (lf 9298122883533751631926) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 107760797450308) (lf 14564384981) (lf 14564384981)) (node (lf 17114816703) (lf 9224263827654508593166) (lf 17114816703) (lf 17114816703))) (node (node (lf 270353) (lf 8043600154838469885976) (lf 270353) (lf 270353)) (node (lf 11953868503918762827842) (lf 88520216551438) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8523603999) (lf 91268592222216) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 135253218738246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033287691) (lf 3408225) (lf 882790196608270362) (lf 5033287691)) (node (lf 846773498580074636) (lf 7527046288075924013086) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921925) (lf 17248206870) (lf 44535388921925) (lf 44535388921925)) (node (lf 17047617742) (lf 137448349712396) (lf 17047617742) (lf 17047617742))) (node (node (lf 114908697043081) (lf 711654507528044572) (lf 891803991187963942) (lf 114908697043081)) (node (lf 1107989974287311014) (lf 9371909852132142661672) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16174948497) (lf 1157536165243994138) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302006923448) (lf 6124994650483552600078) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815008776339) (lf 7379472327789397770256) (lf 137447141638226) (lf 102815008776339)) (node (lf 8523341879) (lf 8043735281518988918842) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694859) (lf 1126008769299300422) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195139) (lf 90170020102166) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284316102788) (lf 6346391615862070296604) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12027664488512367419458) (lf 1157516372826439688) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1827033) (lf 7305604282303086018568) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 137455463252086) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 13221601413) (lf 3440961) (lf 747680008763654166) (lf 13221601413)) (node (lf 57727112241189) (lf 7379481341585722294300) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 10805673996) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 882780299258789896) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401540) (lf 3244397) (lf 1125984577426128922) (lf 918828891648401540)) (node (lf 3288719401) (lf 7822257243650597011486) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 2105426) (lf 1695823) (lf 1695823)) (node (lf 16980582613) (lf 9224110704167666089996) (lf 16980582613) (lf 16980582613))) (node (node (lf 118207768879239) (lf 918841538581725238) (lf 891820483862380612) (lf 118207768879239)) (node (lf 16711622837) (lf 8043618181331607306286) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 1157560355171254308) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578857179) (lf 7231862345302922264590) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8117414157133615939724) (lf 9372062961325334003728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 466993) (lf 9371909871923351961676) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 1157562558757945448) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 91270471270436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 1044917583902031894) (lf 40133852274697)) (node (lf 97318121808009) (lf 9150422815860589019164) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769540) (lf 1107974028415385612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 1125974681821265928) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961593105863934074890) (lf 3408249) (lf 891802891676336164) (lf 9961593105863934074890)) (node (lf 16174686353) (lf 9298122870339612098590) (lf 16174686353) (lf 16174686353)) (node (lf 113813078204559) (lf 1157516373765963798) (lf 113813078204559) (lf 113813078204559)) (node (lf 1684415537923153974) (lf 9076689873965052117004) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 101715094462601) (lf 1144034165206794330) (lf 1107993268392394820) (lf 101715094462601)) (node (lf 16845889723) (lf 9150422830154240180278) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061472918) (lf 1125991177113255974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598973) (lf 7305793436785970806798) (lf 16980598973) (lf 16980598973))) (node (node (lf 122606218076303) (lf 7895918115857467949080) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 9372062999808240975958) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 6124958618387998687240) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 137450094542886) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 3293523) (lf 7231871359099246788634) (lf 110512261177481)) (node (lf 1523884) (lf 9372026939125384740892) (lf 1523884) (lf 1523884)) (node (lf 58829979607051) (lf 78073983287310) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930637) (lf 9076437672385918910476) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854089) (lf 3473789) (lf 9224416962136467374116) (lf 26939175854089)) (node (lf 7986405415) (lf 9371765736944066543656) (lf 7986405415) (lf 7986405415)) (node (lf 7583965257) (lf 1107974029086474262) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070710259417144) (lf 90169483231246) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 50029859659787) (lf 8043483056850111528976) (lf 9224480031222948347974) (lf 50029859659787)) (node (lf 12685058221) (lf 9298239977124063477814) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 1126007669787672644) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 9076707889463073259534) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319057) (lf 7527172385566955733016) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 141304022384673) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 9127477256) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 13556875338) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42332338626571) (lf 3514795) (lf 891797394118197274) (lf 42332338626571)) (node (lf 11142112670088899641358) (lf 7379481342685233922078) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59929625469003) (lf 11141390374) (lf 59929625469003) (lf 59929625469003)) (node (lf 17047339182) (lf 8559964867118130970636) (lf 17047339182) (lf 17047339182))) (node (node (lf 7674638256168252833928) (lf 900827138327379996) (lf 9224263840848648126502) (lf 7674638256168252833928)) (node (lf 1107989974220062870) (lf 9372026945722454507560) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1522266157712302146) (lf 88521021685786) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827377979451) (lf 675618014934253582) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 837756402579759250) (lf 7379517363785671557136) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325111) (lf 9298140900131284402234) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 1044946171204288545) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 111060741341206) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 7379409283991684235292) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 1157532865501102088) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 9076491713382424199176) (lf 1810649) (lf 1810649)) (node (lf 3506479) (lf 693636811490279446) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 1106053) (lf 3309875) (lf 7305649325995941199894) (lf 1106053)) (node (lf 100617059377319) (lf 8043492070646436053020) (lf 100617059377319) (lf 100617059377319)) (node (lf 927851487757353094) (lf 88519813513224) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2105561) (lf 738665111182671880) (lf 2105561) (lf 2105561))) (node (node (lf 42334217805837) (lf 3260771) (lf 909811792627712026) (lf 42334217805837)) (node (lf 12819226791) (lf 8043591150937750011934) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947084) (lf 13288128545) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380161131920359472) (lf 7453178237092054122508) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47830836387863) (lf 900827138461597726) (lf 1044926379995054118) (lf 47830836387863)) (node (lf 3825639449) (lf 7527172396562072010796) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429731908) (lf 1157516374705487908) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827243630651) (lf 6051225688587089690638) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1286173) (lf 8043618164838932889616) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 8855355999663247949896) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 1126010968322555978) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 137449020801046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 8560172038198548529174) (lf 11208302727)) (node (lf 57727649128457) (lf 7379517370382741323804) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 1157509776025010188) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 891787498513547272) (lf 1908841) (lf 1908841))) (node (node (lf 17043571204107) (lf 3441009) (lf 747687703600218148) (lf 17043571204107)) (node (lf 7583703081) (lf 9297996769550045495326) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534031) (lf 1319020) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135043461781422292) (lf 8560036924712169029644) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 6715326495144419672198) (lf 981891933633462330) (lf 8560199085085080240196) (lf 6715326495144419672198)) (node (lf 1531963) (lf 8043708253324154880046) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215052822) (lf 1157533967026012198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663513274) (lf 738668411462385678) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 52228882915351) (lf 7526974227183351070744) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 9372026965513663807564) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 1126035157578367094) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 127554355527716) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188989886728962057) (lf 3244363) (lf 9224416954439885979670) (lf 1188989886728962057)) (node (lf 128105521160329) (lf 8043699236229295472668) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443753096) (lf 1157507577135939598) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621220008) (lf 9224479997138087886856) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113811198713999) (lf 3539321) (lf 909817290185850916) (lf 113811198713999)) (node (lf 1482805) (lf 9371927861033094037534) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 909815645481811990) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672183) (lf 9224281840953506480140) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454294) (lf 1135043458626453624) (lf 909835983628353606) (lf 972878685320454294)) (node (lf 4094124061) (lf 9150485880549023481910) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 1157536168062566468) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577470014) (lf 9076680867865308987406) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 8191210140627843104918) (lf 7527046284777389129752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 680003) (lf 9298276025712291807322) (lf 680003) (lf 680003)) (node (lf 8523604059) (lf 8559928836122088685576) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 13154222148) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7379454317793297612932) (lf 3359063) (lf 747682207786909722) (lf 7379454317793297612932)) (node (lf 11068532865974057410572) (lf 7379454321087469649950) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 99740291233317385788735498) (lf 141296774512654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314407980) (lf 107761535320076) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 82209907429036952849072140) (lf 3408255) (lf 7453367402570055188518) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 9371846801737359360040) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948559) (lf 747686059164614682) (lf 16174948559) (lf 16174948559)) (node (lf 16712130777) (lf 9530130446) (lf 16712130777) (lf 16712130777))) (node (node (lf 10404369013426501156891) (lf 7600770206279531741200) (lf 9076843030437243453514) (lf 10404369013426501156891)) (node (lf 16980091037) (lf 8043681238323460374586) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 141300532396102) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 1125977980356149262) (lf 1056881) (lf 1056881))) (node (node (lf 160532187676709) (lf 9371864807339775852568) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412670172896167502018) (lf 10805641224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14966972575) (lf 6051207670890045292552) (lf 14966972575) (lf 14966972575)) (node (lf 3326245) (lf 16509747282) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 738672809508896790) (lf 1597575)) (node (lf 95668787273862) (lf 9371657643955939688476) (lf 95668787273862) (lf 95668787273862)) (node (lf 44535120453701) (lf 88519813726216) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445732885817342951584) (lf 9224110701968642834440) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 95118293082253) (lf 3211625) (lf 84669643767834) (lf 95118293082253)) (node (lf 1564847) (lf 7896026205547059920926) (lf 1564847) (lf 1564847)) (node (lf 112713566560397) (lf 13556596769) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056435) (lf 9076491715581447454732) (lf 2056435) (lf 2056435))) (node (node (lf 1252047979033067543) (lf 819747495654899752) (lf 1044926380263669798) (lf 1252047979033067543)) (node (lf 8120639513) (lf 8855419034664868462636) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 891802896977936420) (lf 14832804037) (lf 14832804037)) (node (lf 13946306041455445884986) (lf 7453178238191565750286) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 10478164998020239958042) (lf 8043681215233716191248) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325151) (lf 9150548940839411433544) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253801626) (lf 10805411922) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3514795) (lf 108861986488346) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 7453376400973216923670) (lf 13355835527)) (node (lf 92919941079177) (lf 9371765730346996776988) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 891801246301208588) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 909801897023062024) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789811215) (lf 3539313) (lf 7453367401470543560740) (lf 43432789811215)) (node (lf 11879702673) (lf 8043681222930297585694) (lf 11879702673) (lf 11879702673)) (node (lf 14027448523) (lf 16509837430) (lf 14027448523) (lf 14027448523)) (node (lf 1135040162306883764) (lf 882782498282045452) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 7896026205551489900678) (lf 1080976068271767619) (lf 1044942872669470788) (lf 7896026205551489900678)) (node (lf 67624193450011) (lf 9371864822732938641460) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068487) (lf 141298384912422) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 7305658328797149446158) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 6198817661073102192664) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548449) (lf 9372026966613175435342) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 5534653800828964536328) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 107763280150566) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92918464454789) (lf 3391821) (lf 7305649328194964455450) (lf 92918464454789)) (node (lf 8560118005452542083208) (lf 8043744272225569259548) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 43435877294091) (lf 1157516373229092878) (lf 43435877294091) (lf 43435877294091)) (node (lf 8255266891) (lf 6051171644292049518604) (lf 8255266891) (lf 8255266891))) (node (node (lf 927828394321764486) (lf 3277179) (lf 9224281854147646013476) (lf 927828394321764486)) (node (lf 12416622757) (lf 9372080983420424912926) (lf 12416622757) (lf 12416622757)) (node (lf 5436465229) (lf 141297311170582) (lf 5436465229) (lf 5436465229)) (node (lf 140204310192311) (lf 1125976880844521484) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 17044376608779) (lf 6715299469142098378768) (lf 108858899578950) (lf 17044376608779)) (node (lf 4094009373) (lf 7896134305132256542774) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 1044942874347372612) (lf 8120901705) (lf 8120901705)) (node (lf 17114816759) (lf 8560181040999756775438) (lf 17114816759) (lf 17114816759))) (node (node (lf 270367) (lf 7895990173451506008088) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 9372063014101892137072) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 82472499068936) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 13288226886) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1812045835) (lf 3473755) (lf 7453367395972985421850) (lf 1812045835)) (node (lf 12684992677) (lf 9297915704756752678942) (lf 12684992677) (lf 12684992677)) (node (lf 119860459299010) (lf 1125988427059118094) (lf 119860459299010) (lf 119860459299010)) (node (lf 17114734767) (lf 127552744914956) (lf 17114734767) (lf 17114734767))) (node (node (lf 97316511015053) (lf 900799095143686160) (lf 9076680881059448520742) (lf 97316511015053)) (node (lf 135802505322647) (lf 9298086847040151207976) (lf 135802505322647) (lf 135802505322647)) (node (lf 14027432081) (lf 891801247240732698) (lf 14027432081) (lf 14027432081)) (node (lf 16712016089) (lf 137448483930126) (lf 16712016089) (lf 16712016089))) (node (node (lf 102814874558611) (lf 7895963147455695224848) (lf 127550597431378) (lf 102814874558611)) (node (lf 8523341883) (lf 9298077849736501100602) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195859) (lf 141300532609094) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105585) (lf 1125977980356362254) (lf 2105585) (lf 2105585))) (node (node (lf 99517145063557) (lf 9372026936926361485336) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 725164211529007112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056857) (lf 6051225685288554807304) (lf 1056857) (lf 1056857)) (node (lf 3260711) (lf 137454523727976) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 7305658333195195957270) (lf 11074084997)) (node (lf 26940786663461) (lf 7379472334386467536924) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874311) (lf 1125988426656464904) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 747672312182259720) (lf 1990851) (lf 1990851))) (node (node (lf 112711552966797) (lf 3506539) (lf 9076843004048964386842) (lf 112711552966797)) (node (lf 11745419407) (lf 7379535385880762466334) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989769868) (lf 671777) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16980533429) (lf 738667310205927436) (lf 16980533429) (lf 16980533429))) (node (node (lf 118207768879251) (lf 918841538044854318) (lf 1125991174495895590) (lf 118207768879251)) (node (lf 16711622839) (lf 9372062976718496792620) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587159) (lf 90170758676516) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204713140443) (lf 9076491716680959082510) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 121506572230797) (lf 8043708236831480463376) (lf 121506572230797) (lf 121506572230797)) (node (lf 516145) (lf 9372026963314640552008) (lf 516145) (lf 516145)) (node (lf 1126021967331803290) (lf 141304022384722) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211529) (lf 10335649818) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 9224263832052555104278) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 7896044218846057807900) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 141296640081932) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 9224281838754483224584) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43433863536651) (lf 3309943) (lf 9076680879959936892964) (lf 43433863536651)) (node (lf 16174686381) (lf 8043708244528061857822) (lf 16174686381) (lf 16174686381)) (node (lf 14027448463) (lf 738678859641421846) (lf 14027448463) (lf 14027448463)) (node (lf 69827109511223) (lf 7453376395475658784780) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774806) (lf 981902379597906006) (lf 1044942872938086468) (lf 10330573028833030774806)) (node (lf 16845873339) (lf 7379535399074901999670) (lf 16845873339) (lf 16845873339)) (node (lf 999917878962077846) (lf 141298385125414) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14020102025499227422780) (lf 747675610717143054) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86441664369572614550765582) (lf 7379409281792660979736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 9150666042126304673878) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 5534662808028219293704) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 127554489745446) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111941) (lf 3195219) (lf 738675008532152346) (lf 110512261111941)) (node (lf 12483674284) (lf 9298140883638609985564) (lf 12483674284) (lf 12483674284)) (node (lf 58829979639883) (lf 1157533965415399438) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712109) (lf 7453124193896525578252) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1187857) (lf 3391869) (lf 1125990074984054820) (lf 1187857)) (node (lf 3825655847) (lf 7896026211044618059816) (lf 3825655847) (lf 3825655847)) (node (lf 5436448841) (lf 88520753250326) (lf 5436448841) (lf 5436448841)) (node (lf 1144050661371592886) (lf 9224479999337111142412) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 50029725442059) (lf 5829873768000938803216) (lf 9076843028238220197958) (lf 50029725442059)) (node (lf 12685107373) (lf 9371909859828724056118) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 141300398391364) (lf 14564384969) (lf 14564384969)) (node (lf 17114783967) (lf 909805195557945358) (lf 17114783967) (lf 17114783967))) (node (node (lf 1319071) (lf 9371765728147973521432) (lf 1319071) (lf 1319071)) (node (lf 1459208065542299714) (lf 1319041) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14967070935) (lf 107761266884616) (lf 14967070935) (lf 14967070935)) (node (lf 3440927) (lf 137452242026566) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033385995) (lf 3440993) (lf 9076680874462378754074) (lf 5033385995)) (node (lf 1433647) (lf 8043555122140730982430) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 10805788698) (lf 51132458688581) (lf 51132458688581)) (node (lf 17047617710) (lf 6051207673089068548108) (lf 17047617710) (lf 17047617710))) (node (node (lf 7674566190327676371080) (lf 878288799225069596) (lf 8560181054193896308774) (lf 7674566190327676371080)) (node (lf 1107989974287310998) (lf 8855419032465845207080) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 50033618231379) (lf 88521021472794) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 7231799294908138962958) (lf 2056315) (lf 2056315))) (node (node (lf 120407194820755) (lf 6715398548333900709904) (lf 1126035154961088594) (lf 120407194820755)) (node (lf 4228243487) (lf 8043744288718243676218) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 1157562556476244038) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 91269531746326) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682362613892) (lf 6420178592157042720796) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468216364308684866) (lf 882780298318979080) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1827025) (lf 693629114908885000) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 6051225692985136201750) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 13221798021) (lf 3473729) (lf 9076545764274534137878) (lf 13221798021)) (node (lf 57727649128487) (lf 8043564128240474112028) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 17248124940) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 8560172030501967134728) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453732493) (lf 3309933) (lf 9224480007033692536858) (lf 918828892453732493)) (node (lf 3288719377) (lf 7896044219945569435678) (lf 3288719377) (lf 3288719377)) (node (lf 44535523139655) (lf 15570108449) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980582581) (lf 7231871351402665394188) (lf 16980582581) (lf 16980582581))) (node (node (lf 118209782161559) (lf 963877534855512118) (lf 8560181070686570725444) (lf 118209782161559)) (node (lf 12416524441) (lf 9297996778346138517550) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 1125990077601628196) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578857147) (lf 7305649321597894688782) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 990895282853224588) (lf 9372080975723843518480) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 8855419052257054507084) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 135250735710316) (lf 8389369947) (lf 8389369947)) (node (lf 3211535) (lf 107763145932836) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926016521) (lf 3457353) (lf 82470620512278) (lf 40134926016521)) (node (lf 101716168319113) (lf 9297996768450533867548) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 1125988426924900364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621449416) (lf 1044909887589253128) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9961593105864873598986) (lf 3424633) (lf 8560181053094384680996) (lf 9961593105864873598986)) (node (lf 3959873589) (lf 9371909846634584522782) (lf 3959873589) (lf 3959873589)) (node (lf 14966972619) (lf 882794047717539862) (lf 14966972619) (lf 14966972619)) (node (lf 1684412239320891446) (lf 9224263826554996965388) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119307280507017) (lf 1135039055815114819) (lf 1126007667170312260) (lf 119307280507017)) (node (lf 138001528610971) (lf 9297996782744185028662) (lf 138001528610971) (lf 138001528610971)) (node (lf 1108007568553853078) (lf 1157562554328760358) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606779068) (lf 7453367389375915655182) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 105014031999119) (lf 8043492068447412797464) (lf 105014031999119) (lf 105014031999119)) (node (lf 9445588753034933305504) (lf 9372081014206750490710) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353181) (lf 7231763262812585050120) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 108864805060676) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 3342675) (lf 7305658335394219212826) (lf 110512261243017)) (node (lf 1523886) (lf 9372062967922403770396) (lf 1523886) (lf 1523886)) (node (lf 99740291233317385855918146) (lf 141296774299662) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930605) (lf 82472767504396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 3506557) (lf 1107975676206350372) (lf 44531361898505)) (node (lf 7986405399) (lf 8043618178033072422952) (lf 7986405399) (lf 7986405399)) (node (lf 5436416017) (lf 1157560354231730198) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070710259286072) (lf 91268994875406) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738740763) (lf 6715326490739862650896) (lf 1044946171204354122) (lf 50031738740763)) (node (lf 12685058205) (lf 9372026953419035902006) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 1157562556342026308) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 9224281842053018107918) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 7600959361861928157208) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 137449759055994) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 127552476479496) (lf 14967038159) (lf 14967038159)) (node (lf 3195173) (lf 135253487173706) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42333143932939) (lf 3539297) (lf 8560181047596826542106) (lf 42333143932939)) (node (lf 11879702695) (lf 7527055295275178770462) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710733) (lf 17248337958) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 9076473701182937939980) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 981891931620196380) (lf 909818389697478694) (lf 10403111059)) (node (lf 1515577) (lf 9298275998224501112872) (lf 1515577) (lf 1515577)) (node (lf 1522266157846519874) (lf 1107974029354909722) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727732002907) (lf 8559964868217642598414) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981871590655615122) (lf 7600878292670588829712) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 9371927876426256826426) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139083) (lf 1157552661139882058) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 10067001366) (lf 3285391) (lf 3285391))) (node (node (lf 1324087980348211239) (lf 7526983236581629083676) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113812943986823) (lf 891801246032773128) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810641) (lf 9224065665972369047560) (lf 1810641) (lf 1810641)) (node (lf 3162419) (lf 8559982887014198624278) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1204357) (lf 3326259) (lf 7453223278585886048278) (lf 1204357)) (node (lf 96218610196615) (lf 8855148809891132719132) (lf 96218610196615) (lf 96218610196615)) (node (lf 963880284776317062) (lf 141296371646472) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1777825) (lf 8560027915313891016712) (lf 1777825) (lf 1777825))) (node (node (lf 9887797121270329483274) (lf 3309923) (lf 8560199061995336056858) (lf 9887797121270329483274)) (node (lf 11745419407) (lf 6863008537417445982238) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082885) (lf 13288874054) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145137) (lf 693631313932140556) (lf 16175145137) (lf 16175145137))) (node (node (lf 47832447000599) (lf 963877533244899358) (lf 91266713534502) (lf 47832447000599)) (node (lf 8120639541) (lf 8043699245025388494892) (lf 8120639541) (lf 8120639541)) (node (lf 1531274456747122770) (lf 882795691481792545) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 69827243499579) (lf 6125012664882062114830) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025421) (lf 7527172381168909221904) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325175) (lf 9298077857433082495048) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356763) (lf 1157562556744679498) (lf 138003676356763) (lf 138003676356763)) (node (lf 3416479) (lf 90170288537626) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 882787997585014806) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 7896026204447548293148) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 110514274869385) (lf 747686058225090572) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 8560181037701221892104) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 25839664226315) (lf 3457393) (lf 747687705345048612) (lf 25839664226315)) (node (lf 7583703057) (lf 9371783745845017919518) (lf 7583703057) (lf 7583703057)) (node (lf 12322848423588720623686) (lf 2105452) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1135043461781422260) (lf 747674511205515276) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 7895918115861830975622) (lf 918844288233209928) (lf 909834884116725828) (lf 7895918115861830975622)) (node (lf 4094124059) (lf 9372026949020989390894) (lf 4094124059) (lf 4094124059)) (node (lf 135804250415303) (lf 909818394999078950) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663316666) (lf 9076536752677232869390) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870927) (lf 7895909108658213191704) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 9298276018015710412876) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 1157562559697469558) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 11006738468) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454791) (lf 3260747) (lf 9224480004834669281302) (lf 92918464454791)) (node (lf 6789194545579406164104) (lf 9371864809538799108124) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 725164211931660302) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 78074720927756) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198697607) (lf 3187075) (lf 8560199067492894195748) (lf 113811198697607)) (node (lf 3825639461) (lf 9298239963929923944478) (lf 3825639461) (lf 3825639461)) (node (lf 13893165199) (lf 1157536164975558678) (lf 13893165199) (lf 13893165199)) (node (lf 136905775308983) (lf 1044912086343893004) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7969822190145161576584) (lf 1144052852273938499) (lf 9076707920249398837318) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 9371846809433940754486) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 107762944720964) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 9224254820455253835790) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140627843104910) (lf 9371720692151699734552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 9372063002007264231514) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 639585921125171208) (lf 6376087583) (lf 6376087583)) (node (lf 3326235) (lf 135253084520516) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7379454317793767399558) (lf 3424599) (lf 9076545766473557393434) (lf 7379454317793767399558)) (node (lf 11068532865973856010252) (lf 7895963155152276619294) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 120410416455883) (lf 1107974028549603342) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429734148749316948012) (lf 108861046964236) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 82209907429036952849072136) (lf 3441023) (lf 882796791933206566) (lf 82209907429036952849072136)) (node (lf 135802102669463) (lf 8855355982071061905448) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027448465) (lf 1157516374034399258) (lf 14027448465) (lf 14027448465)) (node (lf 16712130745) (lf 127552879132686) (lf 16712130745) (lf 16712130745))) (node (node (lf 10404369013426501148682) (lf 7895918111459421437968) (lf 9224416983027188301898) (lf 10404369013426501148682)) (node (lf 4228341815) (lf 9150485882748046737466) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 1044943976006484038) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 1044913186124136462) (lf 2105599) (lf 2105599))) (node (node (lf 99517413531813) (lf 7896134288639582126104) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 17248092168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 7231799291609604079624) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 16778215506) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 9076536757075279380502) (lf 1597587)) (node (lf 100066833784966) (lf 6862945485923151052828) (lf 100066833784966) (lf 100066833784966)) (node (lf 48933166964805) (lf 141296371859464) (lf 48933166964805) (lf 48933166964805)) (node (lf 23757406274) (lf 7231871349203642138632) (lf 23757406274) (lf 23757406274))) (node (node (lf 112710479126669) (lf 3309929) (lf 1107970178647998490) (lf 112710479126669)) (node (lf 1433743) (lf 8043600158137004769310) (lf 1433743) (lf 1433743)) (node (lf 121509793849485) (lf 13557309514) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846348531) (lf 7231862344203410636812) (lf 16846348531) (lf 16846348531))) (node (node (lf 1252047979033116695) (lf 981891932425502760) (lf 9076843010646034153510) (lf 1252047979033116695)) (node (lf 12416639157) (lf 9150566939844758159404) (lf 12416639157) (lf 12416639157)) (node (lf 120960776315076) (lf 1157533966891794468) (lf 120960776315076) (lf 120960776315076)) (node (lf 13946306041455445753914) (lf 693632413443768334) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 85837127663781805736280076) (lf 9298059812248247402512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9371806279240076607646) (lf 8855419050058031251528) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1126021967399051418) (lf 17247862866) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3547567) (lf 111061009776666) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 891795195094941718) (lf 11208417415)) (node (lf 128104447402149) (lf 7379535384781250838556) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 909815644810723340) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621357445551554600) (lf 8560199052099731406856) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863553039) (lf 3211639) (lf 882795692421578788) (lf 43433863553039)) (node (lf 16174686383) (lf 7600977379558972555294) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 16778535034) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043460841767092) (lf 8560172032700990390284) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 7896026205551422750854) (lf 1144026463994478659) (lf 107759387951172) (lf 7896026205551422750854)) (node (lf 8254873627) (lf 8855419039062914973748) (lf 8254873627) (lf 8254873627)) (node (lf 135804653068439) (lf 1044926383820439590) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727732019293) (lf 7453232281387094294542) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52231030431767) (lf 6420178589958019465240) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105533) (lf 9372081009808703979598) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 6051162634893771505672) (lf 16980353243) (lf 16980353243)) (node (lf 3277079) (lf 108862791794726) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110510650499205) (lf 3490125) (lf 7453223280784909303834) (lf 110510650499205)) (node (lf 8560118009301034123400) (lf 9371909845535072895004) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 58829979623499) (lf 882794047180668942) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630370142566047818) (lf 6124958620587021942796) (lf 1630370142566047818) (lf 1630370142566047818))) (node (node (lf 927837190414786694) (lf 3309947) (lf 1044925280483426340) (lf 927837190414786694)) (node (lf 12685058213) (lf 8855211866882985787432) (lf 12685058213) (lf 12685058213)) (node (lf 5436465225) (lf 1044917583901630486) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371822294) (lf 9076842996352382992396) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 32437673631771) (lf 7379382255796850196496) (lf 1107994367903809606) (lf 32437673631771)) (node (lf 8389107757) (lf 9371900852629469298742) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 1157552660737228868) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889919) (lf 891790798793261070) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270365) (lf 7379517368183718068248) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 9372081028500401651824) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 84671522357256) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 127556637229126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033271307) (lf 3318163) (lf 882790194863439898) (lf 5033271307)) (node (lf 11611185293) (lf 9371702681051725103134) (lf 11611185293) (lf 11611185293)) (node (lf 119860593516738) (lf 1157562552718147598) (lf 119860593516738) (lf 119860593516738)) (node (lf 16174932143) (lf 9396125708) (lf 16174932143) (lf 16174932143))) (node (node (lf 97316511015049) (lf 963877532842246168) (lf 9224254833649393369126) (lf 97316511015049)) (node (lf 135801968320663) (lf 8855401018067335692328) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948553) (lf 1157533966220705818) (lf 16174948553) (lf 16174948553)) (node (lf 16712016057) (lf 5682272792713718054926) (lf 16712016057) (lf 16712016057))) (node (node (lf 120407060603027) (lf 8855193839290336739344) (lf 1108013059601662034) (lf 120407060603027)) (node (lf 4228309039) (lf 9371864826031473524794) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905947) (lf 1107994370789785670) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 9224480000436622770190) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499013) (lf 9372062965723380514840) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 738678858701897736) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 6125012661583527231496) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309863) (lf 16509747308) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 13221568645) (lf 3375425) (lf 747680007018823702) (lf 13221568645)) (node (lf 31338833174565) (lf 8043555121041219354652) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 1157562552315494408) (lf 57729259986953) (lf 57729259986953)) (node (lf 16242213058) (lf 9076545756577952743432) (lf 16242213058) (lf 16242213058))) (node (node (lf 774704907479523460) (lf 3178861) (lf 9224416956638909235226) (lf 774704907479523460)) (node (lf 12819226767) (lf 7527109338470707314718) (lf 12819226767) (lf 12819226767)) (node (lf 990904631520952460) (lf 1318994) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16309199029) (lf 8560027917512914272268) (lf 16309199029) (lf 16309199029))) (node (node (lf 87421443301511) (lf 981891932828155950) (lf 9224480013630762303526) (lf 87421443301511)) (node (lf 12416622761) (lf 9372080991117006307372) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 1044925284308811812) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204713140411) (lf 9224065669270903930894) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 121508719730843) (lf 9371909838938003128336) (lf 121508719730843) (lf 121508719730843)) (node (lf 499769) (lf 9372062992111659581512) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 141302814310504) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 135250265948186) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3260743) (lf 909809593604456470) (lf 1122313)) (node (lf 128105521160359) (lf 8043618171436002656284) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 88520082161676) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 1044909887320637448) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863667727) (lf 3342711) (lf 9224254832549881741348) (lf 43433863667727)) (node (lf 11879653521) (lf 8043735266125826129950) (lf 11879653521) (lf 11879653521)) (node (lf 122609439695047) (lf 1157515274254319638) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528440148023) (lf 8560181039900245147660) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210760) (lf 1117012567442522202) (lf 9076843027138708570180) (lf 84628054252200188107210760)) (node (lf 138001394393243) (lf 7896044233139708969014) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108007568621101206) (lf 1107976778603741222) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 14020102025498287898684) (lf 9076545759876487626766) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 87421577519247) (lf 7526983234382605828120) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 9298239994716249522262) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 5682236760618164142088) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 11140956198) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3227987) (lf 9076536759274302636058) (lf 92919001391241)) (node (lf 12483674284) (lf 9371927859933582409756) (lf 12483674284) (lf 12483674284)) (node (lf 50033081278475) (lf 909815644944941070) (lf 50033081278475) (lf 50033081278475)) (node (lf 68726792478765) (lf 639588118403596300) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9346855575561) (lf 3416479) (lf 1044925280752042020) (lf 9346855575561)) (node (lf 4228309031) (lf 8855256902879259574312) (lf 4228309031) (lf 4228309031)) (node (lf 7583965261) (lf 141297311383574) (lf 7583965261) (lf 7583965261)) (node (lf 1144050111280234678) (lf 82472901722126) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 50031738724379) (lf 6862891436130552741904) (lf 1107994367904022598) (lf 50031738724379)) (node (lf 12685107357) (lf 9298140897932261146678) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 1107993271278157892) (lf 16711885015) (lf 16711885015)) (node (lf 17114783935) (lf 8560199055398266290190) (lf 17114783935) (lf 17114783935))) (node (node (lf 1319069) (lf 7379535382582227583000) (lf 1319069) (lf 1319069)) (node (lf 1459212463588810818) (lf 141300398063649) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967070927) (lf 108860778528776) (lf 14967070927) (lf 14967070927)) (node (lf 3490079) (lf 13556662346) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155085) (lf 3473761) (lf 9224254827052323602458) (lf 1155085)) (node (lf 1360121175547961382) (lf 6715398556030482104350) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 59928551710789) (lf 11007172644) (lf 59928551710789) (lf 59928551710789)) (node (lf 16107815086) (lf 7231799293808627335180) (lf 16107815086) (lf 16107815086))) (node (node (lf 7674638256168252850316) (lf 837755297094647836) (lf 891803992932794406) (lf 7674638256168252850316)) (node (lf 1107986675685179542) (lf 9150566937645734903848) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12470404365078758056002) (lf 141297579606042) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69827377979499) (lf 7305586271203111387150) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120409073901723) (lf 7379481334988652527632) (lf 1108013059601694824) (lf 120409073901723)) (node (lf 8523341871) (lf 8855419042361449857082) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694811) (lf 111061479604298) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227907) (lf 107762206408726) (lf 3227907) (lf 3227907))) (node (node (lf 1026919682631049348) (lf 6641539521041959993372) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468220762355195970) (lf 882794046778015752) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105567) (lf 8559982879317617229832) (lf 2105567) (lf 2105567)) (node (lf 3359023) (lf 7231817313704694988822) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 882795696314450053) (lf 3506497) (lf 7305793441184017317910) (lf 882795696314450053)) (node (lf 57727112241161) (lf 6862999529118679597084) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 725162012774154252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876165) (lf 9076680864566774104072) (lf 1876165) (lf 1876165))) (node (node (lf 918828892453707908) (lf 3342701) (lf 7231871364596804927524) (lf 918828892453707908)) (node (lf 7583703087) (lf 8043618172535514284062) (lf 7583703087) (lf 7583703087)) (node (lf 44535523139599) (lf 15570575464) (lf 44535523139599) (lf 44535523139599)) (node (lf 16711852213) (lf 7305658327697637818380) (lf 16711852213) (lf 16711852213))) (node (node (lf 100615985488019) (lf 981891933365026870) (lf 891820485607211076) (lf 100615985488019)) (node (lf 16711622825) (lf 9371783754641110941742) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907527) (lf 882796797234806822) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204578660539) (lf 7453223274187839537166) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1302559) (lf 5829873772398985314328) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 9150566957436944203852) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 141303753916524) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 108862657576996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 1107967979624742934) (lf 40134926082057)) (node (lf 128105521160357) (lf 9371783744745506291740) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560226109437932765320) (lf 10805690382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621449384) (lf 9076842994153359736840) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 96216999387271) (lf 3449251) (lf 891802893421166628) (lf 96216999387271)) (node (lf 20535754804) (lf 8855419026968287068190) (lf 20535754804) (lf 20535754804)) (node (lf 122609439694991) (lf 1157532866440626198) (lf 122609439694991) (lf 122609439694991)) (node (lf 1684415537855774774) (lf 909804096046317580) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119309428007049) (lf 1144046255204073539) (lf 9224480030123436720196) (lf 119309428007049)) (node (lf 16845856923) (lf 7896107283534492270646) (lf 16845856923) (lf 16845856923)) (node (lf 5973401685) (lf 891820489163980868) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 882783597793673230) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 6715371531134182948888) (lf 122606218043535) (lf 122606218043535)) (node (lf 565315) (lf 9150666044325327929434) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 7305550239107557474312) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 111063828348996) (lf 3195163) (lf 3195163)))) (node (node (node (lf 6198790635083801870468) (lf 3391829) (lf 7453232287984164061210) (lf 6198790635083801870468)) (node (lf 1417261) (lf 9372080982320913285148) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1044923633766301710) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722466349) (lf 84671790792716) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361882121) (lf 3539325) (lf 1125990074984267812) (lf 44531361882121)) (node (lf 65424633159703) (lf 7527172394363048755240) (lf 65424633159703) (lf 65424633159703)) (node (lf 7583965201) (lf 1125988427595989014) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445145505848) (lf 107761669537806) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738707979) (lf 6862900443329807499280) (lf 111057922834506) (lf 50031738707979)) (node (lf 16980091061) (lf 9298276005921082507318) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 909835987185123398) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 1044913185855520782) (lf 1056895) (lf 1056895))) (node (node (lf 29140078370853) (lf 7822320290746845429784) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 1157502079175065608) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 9127690248) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 137452510462026) (lf 3227941) (lf 3227941)))) (node (node (node (lf 24740957921293) (lf 3162467) (lf 891797395863027738) (lf 24740957921293)) (node (lf 11879702671) (lf 7895990176750040891422) (lf 11879702671) (lf 11879702671)) (node (lf 59929625468997) (lf 13153894433) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722695729) (lf 6051225687487578062860) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10335994003) (lf 756691603313459230) (lf 909818391442309158) (lf 10335994003)) (node (lf 3825655833) (lf 9372062974519473537064) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 1157560354500165658) (lf 1744981) (lf 1744981)) (node (lf 68727732002875) (lf 675618016679084046) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 981886983952629915) (lf 7896026197850478526480) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 9298239979323086733370) (lf 12819325087) (lf 12819325087)) (node (lf 121510733373595) (lf 141300801044554) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 127553416003606) (lf 3293443) (lf 3293443))) (node (node (lf 161631296618535) (lf 7600770212876601507868) (lf 161631296618535) (lf 161631296618535)) (node (lf 118210990497927) (lf 1157533965012746248) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105565) (lf 7231862342004387381256) (lf 2105565) (lf 2105565)) (node (lf 3195187) (lf 693636813235109910) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p39884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c02e89d4a577303c3b3876d16ba0a9434088a50f1222f43b58b610eba1b82340c7670eda2d743ae8680854b0a941538adb00b6260a95cc60507760ed40a452b78ece1db45ae876916c60f6c5a5865b181e10dc6cb52b5854e4ace26f80e8a56315e46bc52af91764ab646b88d4a5574a9c4c18039255305244ea52a78c120eec1dc809101f54a9641787e503c94a8e3f1882d90de20b246cc8bf11b14a863c787bca53f079c168529da44e22ea94dc3d52533183c4129297918e21fa94ac60507760ed40a2802302914a4e2ff83bb075e0672948c3af074e31ac1a0528f878601cc230528d84362bea5cfc76d0ed62e7c32d8bbea51713f43bdc00310b222843bd52898c12181400d801308891e4e4638792a3db1fc48f683f6a50f0b648fe528580621022941c2b103ce091a940c5430ec60c041b786b7073a1b7c92b881a88130f24204527589d249d293fc3a70bee071a0b6c16d002149f60eb8198a4a317bc9288508a4f717bc3a588e110e149ae0eb85b124d549e60eb835706f60ef293bc68d0c2d49d61ed843ca4d7175c306525d878e138c2eb926b24ba1834233855b07d91a263b684ef0d1149ce6148c2b077949c62fb85f9077949be34782f4a4db1db4344526b8b5616b41f64c7998f231dc1de526988ce132a933c81907394976271925d0c1949961088246a4c70f1c1f5524ba4960e72930c1e704a1497e34586d0a4bb108c265525b87920ff400852598f1e21f292bc789117949562f787cb11ae21ca929c39d04c6206446b87f4a4a321cc927c8d710bd21e63c688790bdd4936860851b21a5213e43d884ea497205c470c8e311c11eb646487aca49343542ba90cca48f235c4045245849e00cc221524382ce215c3e0c8b10f81490630d83ea9087210c3d6523f83b2051c30283bca47b064416587cd101722fc405523b8d1e185a91cc35b05620ef20a0c1d9028107060ea81c0a46f31ec63e83bc935b07540ec89ac828f07640a3479d88c21e74421c8c91085478e8f187e8a46b211442b5233817a48bc41a523186a248a23f5c0bd0fd648be458879ea45b0f2c237522b8e9a1b5a241c4490905100e1e484028e971d7c3a552298ec216a41ce81911032489e46b87caa44b1d94342839d114e22a440e52238ec21d9433248a391ae228a910c857243f22c4465521d878e1094201521b84de025a90cc6210c2d2196471886490a3238c4284897918e225a90bd1cb03fd4856440860ea4271fb43d7c8a10f5d48462ff85f702ea163a591c76d0ed21d9c5948b270cb62c8a907c6090bfe008c0088017241b004c24c520b8aee47a2904c3b9075e007400d82728dfb18241dd83b9012203da37bc7690ece1bdc37f87050e122f2237bc7690ece1bdc5be86fd17051bde38186f716f5481e8f983f4907321bc41c47858fe213f43c2885ca40b00840665203a35e1f9a900c49b23492ed63b6876b176947fe3c287f0a3e31fc41fc91ed8f0a20ea635c76d0ed61da43b385ff0bee31ac34787230e4a19cc36786d10ace0c942c6849b0a220b4c25c82c3238e1ffc6b287758eea0f0441983f8a3cf0f148f34c6b8eda1da43b391ed0c2219d43928275064a46ec63547bf8342059c05e87bf239323243ce4c6b8ece1db48f68675051e33fc63580710ed21d9c3088725064a1c8c2b38d93078a47c48e451ed8eda1d9c8f686729a37084c10f821b1826346c00a81f2a3fb46f410151ed8ed21d9c8f6868d0e4546ee16d91bb236947de1e0876d0ed618f431f840b04260fd40ff91f3907221bc3f751ed893607e41d383b505e61db43b591ed0796130425c846723e60f048fb8cff18d601c43b9877510660fd420591fb0c7a36628fdc40b0822105c6ac8c13002e0fa28fcc68d0d4947de3b4876705b647e43ba87ff23ee0b0a8fcc3c10eda1dac3f4883304020fe41fa82130a32102c5ac86471b1547ce6b28d7119de315403891f30ed21d9c8fbc32523eb1a3439251f3878a46d4401c80323e31df48f7c77b000547b62ff85f70b1947ae00b801096b31db43b5862b0c5a2d628f4c3c523d12ed6315862d176947a628c91e787f213f48f2c83323c7232442a4845916221128f0c3d923bf20943b8876f8ede000a3f2c7850fc947761e5801b091a0fb28edc3c509f547668cc8852a31f000c8c781e4a3af0b6c28c91c6a3ab008c00851d390de216a8e7d1cf0c1d474630784fb239f22148e6c8a110b1472e30787e9119222028e4c3c50ed61da44018859058213ec16284ff0d51471e1e284fd0586471642d886f1009470e10d8200a3830b6c8d5c60f23560b0a8dfc01b002146f63f487750ffe0b0a8ddc20322f61ffa8dcc7750fd208028dbc2d919b946d616d82c2a367221430751b18ffa46be46387da8f33231c3cc51ad8786192c3bc517da2fa21128d5c88523532284401477791621dda8d3c0eb0042033a8d2d18108c921264378848a3470f0c23b8462a34300b4008477988c621143bc919f8eee000a8c0d181108946768c18842a33721048ccc8c71049465e1e1860ea32b080c8c3d1870fd11e0630788870eff1e043bf8002a32700a400851918006463e3ed88c70edd46360108010a3170fe48c4c833230f1dd43b9c773000546164409183919220ca8c0c77922ff220c307517d9162220a8bdc8c90fd145e63b68767051219d227bc3c509ed) (ReplayFast.packedGroup 6 0xed41dc83d10ece2e245758247000a1da45d5876d174a18242ff83bb075e09cc07d8b091326197461c807f01ae291c632819b050e09540b580ca97131dac10981850eda260a5b7c039181506163b5876717521db45d2818515d61a063148ca2830b0f443b5876717521db45d2818507720ed41288249004a1a044ea8b888d030ebc1dc83d104e6004c3b3893100ee00dc3b58ba90eda2e943ae85ff07760ed41d3805b00ba264c04c89e503a60a9c26f80e90aa20c343d287890f6e22f409b86dd02021ac40cc816d05a20bd45b78b2d057a06ba0c2c3d10ece1dac5d4876917561db45d283b9076a2c2432e8d970c4e18a45c48aeb04a2016c02a8993030a291c04d929287a31d9c3b58ba90ed22eac3b68ba507a200643408aeb0c524acc58481f30cba18746cb52b384de0f428c2d1850c1d4aae3b587690c0a17fc28786a89147228c3fa468187a2006403b81dd0ed61d9c5d4876917561a044c992ab148e027c2d4835103ce2cb4183923d839e48f2955c3d10ece1da45d5876d174a0234497cb090cba329a340c0d507a2006434043d183ba1dac3b38ba90ed22eac3b68ba507720ed41e886250c4e18a45c48aeb1646264c0e9892f03ce2cb41a592ab22f2093a955c307006e01744f285510272491e16592470f694916304860507720ed40259244a50300cc127492f8ece1dac5d4876d174a0f443138b890c522bac59189930ed22eac2ff83bb075e2c2432e8c3900fe24ba591c60907760ee402d80fa925f067452348858ed21d9c16d8da70e4a0cfc635487f8ed618fa1e8cca30ece18743b5876d0bfe0eec1d7819d148e18fc3b383d1165a328c3b48bab0eda2e9430483bb0772079c0f68241161203ec0c2899290b318743b6876b045e18fa1e8cca30c3a1dac3b4876d076a0e9c16283d10d4e1a2c31f8d9f045e1df69558d3487a31dac3b3876917560b14651861d125e1db45d2860907760ee41da83a70ca21a9c345863f0c7a090411780fb05e6264c0d781d3054e183c20582c50ed21dac35484ff0ece1db45d28bab0cba2c241a5892f175218142fb887f110a1dc43be882510b20f4415e8b6f04a62c8c9408b9b09f214cc2128d48a5570bcc16d81aea5534a641ec52a790fe183a8bec60f22fa11825b0d2a303c12d763e588d70f69229e3c588a6969f00ac07c4b4b87720ebc00881ef168f004c1394185830a097c32e807f014230e2581c76d0ed618fc02e863c95b72ffc5fd8411181520f6370841f11821abe454883c8d531abc30886a895270074516c01704a1191e00a918c83e31db43b581f103ce191a0d7c76d0ed606bc51686190c7928b63b3876d16ba1dac5b081af168e27563138ca2835f1d9c3b68b5d0ed22d8c0d78b4b0cb6329a3d1c76b0ed20ed41d7861f0d5e0fb400e82d08d0309bc04d41af835e00dc3b6876b0c12181434087a307b611144c1c6190c7d1e8e3b3876d16ba1a0456d81af006e1da45b1860507760ed43d1865d25562c0a3d1c7670ed62d843b68b5d0d022b6c31484711b2e18643d146818d02329a491c0fd00211e8e205876712461dac3b486050bee1abc35282c50d16367c6c782bf0ffa1dc441283d51aaa10946b685330a322d52340c1af006e1d9c3b68b5d0ed22d8c30486050bfe19749598b03254e260c3408499088a01dc04a8625145a1e8c0d780370ece1dac5b0860507760ed42a892a88f471da43b38b6306a216a43b68b5d09be0a9c0e9876b16c21d741dd86e1117622f43c387890f961e9443a818f01ca17bc0a581a9014649fc54946818ece1da45b192b30ed62d843ae83cd07b62d3c2a485a30d02189437088bb0f0e217c2844681835e00dc304860507720ed4221824f00660a961448210835f1d9c3b58b610eda2d743b48b630c1218141dc83b50d0218943148adb035e303c22282510cba196c3118b031696079c1ed86ae835f1d9c3b68b5d0ed62d84340862915b61da45b1875d054a017402d89d51306074426f81af1696196c3d1807701d21ea43c688ab0d051e8e3b3876d16ba1da45b1865b1872020495d41af8ece1db45ae876b16c21a043148adb00b6260c02e89d5257a0a9430485ff035e12641ed83dd0f464adc581807f25774a4c51652b78ece1db45ae876b16c218a456d876907720ebc13981e70d5d1e8e3b4876716c61dac3b68b5d07720ebc61c865d0d5e2c0c0f38272835f1d9c3b68b5d09be1dac5b0855103a21da45b1807701d21e8c3d287a70f0e1e243c587cb0fea1edc40e8877026e06bc5168095160619741a78264835f04043b4876716c61d742fb83bb074e16a41a885ef031e0e740d7814b038a2a4a340c6050bfe4acc34092b70a1d4ace3b3876b16c218141dd83b5061a4af495446818ece1dac5b08b4f0a921da45b1876d16ba1a0432d8b4b0cba2c0c3ae83b9075e1b8445e87890f4a4aec60592a71306186415386af256609cc0f3863ea5771d9c3b58b61169e15243b48b630eba1b84460878b0fe622f43c487a50eda2d74340865b1696197458186090bfe0ee41d782a52566126413983dd03ba089c35781e715b54ace03b80911306074c95946818ece1dac5b0876d16ba1d7460782a50d0222943c488bd257a4aec5a785490dc14aee3b3876b16c2303c95e8d97086210dc6aa8d6d0816248c27f92bb0a860fdc1eb92bfa33220c295ec30b061a)) (q (ReplayFast.packedGroup 6 0x22ec65f478d97d632ec3b6876707720ed4669824f0f1932fe18685510eba3102639c76d0ece19d23c6c21f15f519e66638cd70c1217fc65f849108ee061220ac7670ed61db45e692d513da0c342a881d10eba19e401b81370f761e3446184151883189437044158ece1dac3b68bcd25aa27b4186855103a219e401b81370f6e1e2443a87b50f0e1fd43e585f7074e0eec07181c9159231146618cbb07720ed4669841504924a3465b44158ece1dac3b68bcd25aa27b42a881d100ee1da45e7875d03ba09bc588834f04c6099c150821d07a2266457d818500b6023c5ca8a5b082a16a40c781a90bdd19e63b3876d0bee0e9c1dd80e303922b246228cc319764b5430483b901f24b7426c86791332187413a80ad23ed038e14787670eda2c9c33c80a30ece1dac3b68bcd25aa27b4186855103a201dc01b80eb026e26643db829d0f121e94071467989b209bc12c44d997d632ec3b6876707720ed41238cb704322bea063c7670eda4b544f680c70cf21d9c3b5876d179a18242fb83bb07720ed41d380f900460094024804703922b943228ac909b2334a5f1c7670ce5100600580050eda1d9c3b585f707760ee41da83a7006200b401981c9049e091c564861d080218f45dc925b020a2eb40568c449613002c002876d0ece17dc1dd83a724b600b45d68be3039202b456444d98206081e17881ae818f1d9c3b68999001600143b58bcd25aa27b4186855103a21d7430486050bee081c62084d909a613740c28bad172a496c0638afb007204e45f387bb0042008c012878d099631cc461848d25b64a0c21d40c7800a1db43b3800b24b6012c96b80c70ce9081e3b3876b0eda2f3496a89ed061a15440e8875d07720ed414e82a305422c9c57d8b11040e2c2409c8be70f76008c013878d18e6230c13792db04924a0e35886250dbd31063b3876d13321dac5e692d513da0c342a8807707720ed49708037007600e45ca8afb248a1894620824716122c443b487670eda2f3c1a781dd0ed62f3496a89ed061a154403b875d0dc222ec3c387f504c52c2601b83b507721d9c3b6803915f6310412381dd00762e5492286250ed62f3418685510eba4b8c9418b3116120b2a620c76d0ece17dc1dd83a7005600bc1038c4103922c9c0558ac8a5c71da43b3876d179e17fc1dd83b5075e0d441a5834714b62cc45c08199250605ac0158207159231040558b26a5c3074409c80e925bf1edc45f87a4a5bb182430283b9076a093c22189e4a5b71db43b386050bee0ed41d3853b05f24b665dc8107035d10063b687670c120eec1dc8401004e0ffc5d680f9172a266401d80ad17c54b5e3b3876d0c120ee41dd80f9133218142fb84d309ba13645d68b95030a132c246843ca5ab4a5496992d7102304043b687670ed62f343ae811125aa045408980fd1592296c5dc81af0daa150c35b830106e233fc0a78b810dba4a4446282e10f1e204296bd2d70eda1d9c4a08010a5af18141dd83b50026052296ac5ff07760ebc96980fd03314b4e1dd83b50c0a051292ad255031d4b4630485ff0f962b6c03b8498a59f146c5dc52cd9186365e43d87ba9a9f10446ac85191a9135061b8839c95b70d440c84a47948e2b6c6a084171a9d2b963b6876715ca189c6cb4ae58eda1d9c5728b94a4c30ee41da926096df18a45b752cb8bde03940a388768f4f4b24438478b8f6e22fc43a41478f161e9a08bc6050bee0eec1da83a7022e051c01081c8a593238c3e848d991b22182963c13916ba0642962c6bf25871ffc457c8c9115d4b0619791aaa57b335c1da83a705ea367c16e81ae975318142fb8537175224c295dc76b0ece1b4295bc76b0ece0ed41d382f105e61a2c29886cea5670ee41d78d6d813209ca5d4c76d0ed61d9c5d44a4795b610645234b2d9ada363c28c8d9e87a31db43b4876707a22cb45e7477d9b3e0ed41d3877ca54703ec4cc4d978c5a2bea607c62103e9264e3048605088a1dac3b4876713ca303c32d8bd1173227c458086271325303e3048605088a1dac3b38d971aaa303c20c8ae5172d4a4e6ac84771b052b963148ae4a36f27bc35b89e898171da43b3876b17a21db45e786090c0a11145cc86270076302a5d4cb4f0cb62f345d2c6b717712d3e3b587690ece2f4435b8bbc965b197c58b4679817e030433c43d18eda1d9c1e84a47882635a24f2c76d0ed619143b38bcd13da2bec5ca862d132700fc6054931a36e34e21e8c65b0cc22c420c2cb2d030a18941e8876b0ece2ea43b68ba50eba24c494a89e50aa21b8445e8789114a291c5a7899317370a9c5c4c4df0d09291e0c2861910ff1db443f4931830a18643b6876b0c7e291c3b3893100222cb40c2861907a21d9c3b483af0772291c31289310ed62ea43ae86050bee0eec1da82d10d4e4aac345868d07d2109421b8533048e05245cd89e50a86074437088c30f1a1eec5c481af020e04d25c4c3b5075e0e9c17a820501fa0d0412e4b2d87a21d9c3b58ba9076a0ebc18382d116592d3e30483bb07720ed40238b4f048d2c26370880911ae22ea575d2a303c524be3b3876d174a1da45d583af07720f44139892e948f06141e887670ed22eac3b68ba50ed617fc1dd83b9075e2bac5c482731612197461c8c0f033a291c03f8993009a013c32247ab8f1e1eaa575caeb1713006c95583af07a20ed41684aeb806e) (q (ReplayFast.packedGroup 6 0x1e44907811b02222ec41ed8b948f231da43b3876d179e038c3c387cb018e308440887f313d907c63c887670eda031c1d783b903e209cc588860904ce25041dd807f04c2266465b80f701f6483c12c825b01fa0a1c9488d048f231d9c3b680e30f0e23543b48bcf06a216a43ae873683e307c4071878710be1da43b3876d179e16a4063876b179a18242ff826709320f341ed8bb10a921422133c0e30f0e061446a87cb0ed21d9c3b68bcf06a216a40e789410eba17fc2fb87350e6e1bd4133847d031a052c64983eb8b1e11b2133c6f50ed21d9c3b68bcf06a216a40e783af074e063c0a5834104cd089631183ea83e31d9c3b68769179e038c3c3876b179a0d4440481dd0f222cc411281f103ce2b9465142258ed21d9c3b68bcf06a2038c3c388d50b521d7439b8225039e1f2c0c6814b002a031c1e8892f25a2188c0f9822d18fa4a4412d4791860e0b2a112c76d0ece038c3c3811b17621f2c3b3876d0c120ee41dd80c701f626643b48bcf0b52073c2ff8adb010224bc24c83db023f2e543b3876d0c120ee41dd80c701f6266430283b502922f9c01d89ec82371d9c3b6860907720eec06380fb1332217c3e58769179e16a40e7876b179a17fc2a48adb0a1202041e68499125d04463b3876d0c120ee41dd80c701f6266430283b517be00ec0a489ec81c71d9c3b681cf0ed62f343da80e313da1544186813481c718141dd83b5028a031c3b3876b0eda2f3430483bb0772038c4cc80fb044a015c02c880e81c71d9c3b5876d179a046c5dc80e30616044457d40e38ece1db408d8bb90ece1db43ae88bb0ed62f342a1860507760ed40a4811f01c61b8208fd2950ece1dac3b68bcd0a8625043ae8011023e1b72088c3bb076a18140a492950ece1dac3b68bcd0a8621cc3b48bcf0b52073c4a0875d00ba01445ca84dd0bde173456481110021046e3b3876d10321da45e78351039e1dac5e6875d0232045408e811b159206bc1808371073a1d9c3b6876b179a18141dd83b502921e443fa899900ae0894407c64519451fd63b6876712820a8c57d805100211e463b6876700b201744cc82a315f50b8630283bb076a04540a2422580ae0164572411f8ece1dac3b68bcd022a044c5dc86b7035d038e029805115c9031e3b487670eda2f3c3b58bcd00ee4b544f681d10aa20c343fa82e10fea08943b3876d023e2b2406392d513da07444a085ff07760ebc0cc814b02da038c0088b8111a605bc1b5879117861f442e381b081c71da43b3876d179e038c598834b044a031c4a0875d02da00445c0816f1786167438087348feb1da43b3876d0ed6038c08f8ac925aa27b41da83a7020204140818bb9035e0bd436592ab0c3e1a9a3f9c1d10b522b6a33cc8a90fe5038e0718225076a0ebc168862104de07ca26cc1d1258d038e11287670eda047c56480e3018e4b544f686090bfe0eec1dc83b5075e0b440ee822d03ce2c4426c81af020608443c68679024a03f40cc8097050e03e23c6c76b0ece497a33cc7670ed61db45e686050bee337429b8ba489b31da43b3876d179e0d3c08f8ac901c61dac5e692d513da0c340e880770eba081459383750532494a20ac8bf0f6d08961da83af0829047e063876d0ece25041da83af074e089433c82f5023e136233cc0c70ece1db44a083b5075e13643b3876d074e17dc1dd822501c60bbc0e2814b0d621dac5e692d513da0c342a881d100ee1da45e7875d02d2296c2d48351031e4a7436e42258ece1dac92f81af018e1d9c3b68941076a0ebc11284d98022105600c801b05a24aaa170ca5b0b522b6c5ae813484c7206c1ce42258ece1dac3b68bcd0c0a17dc11286b71772048429b42258ece1db496a89ed0c0a17dc11280fd19ba14dc13142258bee0eec1d38225038905a62ff83bb075e05a40cc42258202038c0fc87670ed61db45e692d513da0c342a88769179e1d742ff83bb075e0e9c0cc8a5b0dba16a41a888b911761e443c3880f11aa0b8439a83670dea081e1a08b8081c7031c3b6876712821dac5e6820701c6004407e82251592047c09081af17721b5435b8cff1a7231ac9488da704cf0cbc5c042258ed21d9c3b68bcf075e038c10380c71282004407e85ff0776066452d835125aa27b4080876b179a0c342a881d10eba0ee41da83a704ce1e1c3da8819117604dc37086dd006e1894358824f05e62bec0d782251a81099e3b487670eda2f3c1d780e3040e031c4a0801101fa17fc1dd819914b60d442d492d513da074403b875d0bee1f2c46a818f0e6a054437a858f1785038e3b3876d25aa27b4071876d0ece18142fb83b5074e099c17881af020e2ee495d853684cf1db43b386050bee0ed41d3868b05f214dc96c4263820e2ee2103c76d25aa1dac1dc83b50032004c12389e513064a22071c7670eda4b544f6876b179a1054639827501c63114339849b0972331c10384d90f1a098c3fa88d7197d081e63983b9074e038c20a876d0ece19cc25c8cc7093632ec62285f70776072456482750ed62f3496a89ed061a15440e8875d076a00dc09b87b50f6e1e1c3c487f51036098c65b820704ce0e7410a8afb049219e4218879d8c3618f2133c7690ece1db45e783b5075e0d2c1688b30840f0ed41d38371040d098e03980770eda1d9c49f8769179e07741378b11069e098c13382a10cae0f443ce80ba997f) (ReplayFast.packedGroup 6 0x46c08b83c904ce03f41e883e306010446088818487c71dac3b483b5075e00441f1801d0d970b44354426782360f241da83a704ce06bc1e882f50d161b2a2a1c3c9002e109c1f443018c1217fc24c426785a61e341dd83b50c0a05141d785ff033a046c063876b0ece17dc29b8267069e1cdc32e830114ba150c52747378ed61d9c58a8b0b0a871adc3c7430185a61e3430285f70a6e046c1d785ff077606741da814504ce0d3c08b814b06010d3e3b48767169e1e3c5de430183a21d743b84267818e1dac3b487670eba271c4d589ef13e227a4404834f0b520c0432e854304ce1cda3bec1d1061a154409a92cd0dc11dc62d483510e6e06340f7c8dd03cf21ec3e7411b8ee2045c1e4876d0ed6182430285ff0bee0eec1da811b0f124adc0d7878d0efa07bc00880fd0f9605144988537125e12643f981e71012203c31f87f4901f109c03247f58ece18241dd83b901f6203c3fa8996901f1dac3b386b7020e2bfc4cd803917d520263b58767236d1fd6063876b0ece2eec5b78af28fe70f243b587690d520f6c20341ef83de007495547cb81fa2ea23c4c11702361dc41e488590f1206143e5801101fa1e443ecc68b0c2d1f2e30283bb076a005400e81e90292264a3c8c0c70ed21d9c30285f707760ed41d38537257a051417a865b035e2d3c5de89f10f1f041c66e47898ee20f243b587690c1218142ff85f7076a0e9c24c92090022185c07e868b0a6e0bd4203820f07b6079c3544117875e0e9c08b834107921a34365868d07921e241e8c18507a2329a365c6090bfe12642a4c61f0c2d047e08f8a57147e0574506411787921b2c2a481170c1217fc24a8787897248b208fc11f154e05445be41178bfe0ebc1dd819b018e1da43b3818508da1e3c653865b0f0e045a3c7c0c70ed21d9c52f8a57147e1c0432d8da28f131dc430b47879792055c5c1477187720ebc31082728d971da43b391f48a9317fc2fb859109f6119c07144fb879212e4235440187b612621efc78f0fb1081e2138062823f055c0a78ac482370ee41d7827281c71db45f140df9a620b6c6cc40c78eda1d9c2ff83bb075e031c06f819d14b5037e06387670eda18241dd83b901c603ec4cc80df030a020460e411187a230e206fc609018e037c2ff849481c71da43b3876d179e0d442d4876b179a00dc071879113da1544088411799e611f461240e381c604043b687670c0a17dc1dd83b5074e052c0e28ac902a20f7c5e140df81c604043b487670eda2f3c1a885a90ed62f3430283bb076a081c0a58117006e037c5d886cb0a9204460e7830d02722d740c640df822e081c3b6876701be2f0c07186050bfe044428781010eda1d9c4a086050bee0eec1da83a7002e00440108027039214d45648bb9020a1b2a088c58902021db43b389410c0a17fc1dd83b5074e48440a2850f159204444f64117840e1db43b380df178616240a580e30202250430285ff07720ed41d783a7247e27b408d8bb1022e48442878ac90223187c0818105035e2ee408882f4822f1db43b382070296046c5d883b9074e0ebc1da80e3020248fc4a0876b0c0a17fc08b8611023e27943f9863d0022094400e850e823f1db43b382070296046c5d8860907720eec06380fb1332037c49f89410816047c5ef8c070fea020427d801110a60f843b88bfb104a0f4a08fc76d0ece081c0a5811b17621dac5e683b9074e0ebc1da80e3020248fc4f6830d0aa218241dd80c701f626643b48bcf06a216a40e789410eba00e40c68afb0f961e1c45d8c410c121814222924507c2004208dc7670ed61db45e683b9074e0ebc1da80e3020248fc4f6830d0aa218241dd80c701f626643b48bcf06a216a40e7875d0c0a046c0c687870f9a1ed445d878902721b84430803b0c4a14245ca83cd0889045e3b3876d07720e9c1d783b501c6040491f89ed0c120eec06380fb1332250430285f7023e00443f987f500722bec2008535022e2ee40828ac88feb1d9c3b6860907720eec06380fb1332038c080860517be2c240409275125d1fce3b3876d07720e9c1d783b5020248fc4f686090776031c07d89990c0a17dc5ca89e5007610046038535259e2ffa08fc4ff0ece1db41dc83a7075e0ed40718101247e27b430483bb018e03ec4cc80df127e1fcc5ca803b17be301c04084fb125e214c08f877117f620941ec47f38c0a17fc1f0850e81bf1db43b380df0b822ee407181010c0a17dc2e18bad074e0eec2e38ac9039212ec29a41178bee04041d383bb03921db43b587670c0a045c016802b13da14d436792da81bf081c0a580e30202031c3b687670c0a0eec1da8145183a037c4f6420781c604043b687690ece17dc1dd83b5074e071456487f3178605443c889ed020606bc1038d0124de1c8a103c7690ece1db45e783af074e1bd4380820681bf1d9c3b5876d179a0c342a88769179e0d442d481cf018e1d7430483bb077206343e587870f6a21cc09c85ef006e037c95147f381c604043b3876d0c0a0eec1da83de8f23038c08092d287bf0f7c365c14513d90f7e3b3876d074e17dc0718101077607145648769179e1dac5e6875d0c0a17fc2a8830d020a2ee429b858f0d621bd41a885a90e6a099e95786dc83e3040407f411f8eda1d9c00b83df023d0446365861681c7099c0718787018e1db43b389410c1217fc24c81f11842)))) (q (q (ReplayFast.packedGroup 6 0x68405e80030eee1e7a033c069000a019a20ec1cf061204e202cc139083a01643de46938d261a8430b46cb856603da220c4f3057603e221fc43f0c0611021b2c3650e790e66270926881cb06cc3e888e30f421f240728399031d1a1627485ad0c191a063b286848cff076408c81c8833b075c0ce45a78be217d424a44d78aaa1774271860c89a300a406544838bde1e9c0da43d183a602042d38190869f073c1a6807f03210cae18685510bde1e2c09a430b8ab2051214fc0291245089e8f68200833312541f34169850e097208dc76d0ed610943ce40bf8616089a050c48d01310166411883e80ab169426c404990f61ea2023c7690ece1dac5e880c70eba01543128059252a27c418685510dc222f445f88a50142011c5cd899c808f1db43b583bb0c120ee407c8049008e1912050c0a100ee1da43b3876b17a2016494a89f1061a0154312875d0aa21b8445e88bf114a1e940e880c70146045c4ce80bf01822ca45d7829f09a21a1208bc2a709be0392050c0c70ece1da402c80a1133a0a9c3ae876b17a24a544f8830d00aa18942a886e1117a22fc4528b8881430eec30483b901f6008407b405980aa18941f187690ece1dac5e8876d0eba0eec2ff83af0142046c02c8169033a297c0cc89f1061a154437088bd117e1e9408b8b230c7d045e0e78037018e1da43b383b9075e267402f82a709be090408b419980aa02841f18b0282d3015405083e30ed21d9c0b48b0313e105a603b80a1006e015431287690ece1dac5e880c70eba074418685510dc222f445f87a502d24ad44ce41698ed6028402a805907c61db402d863e8237028401b80550c4a1da43b3876b17a22524063876d0eba0eec2ff83af000e005c00992ab033a297c0e7811b1732191426d854d00a201344f8899d061a0a9c37088bd117e1e94074807f16962c5a08dc7690ece0ebc2ff83bb0026067452f81cf002a00dc02a86250ed62f44063875d0772014c02789f1133a0c342a882a709be1b8445e88bf0f4a045e074807f04e62c5a050c0550c4a1da43b3876b17a21d741dd8605076a05244f880a102021df2050c05900aa0f8c08b842510fe028495580550c0a17dc1da83af074e0b4411782f10f1a14da050c7670ed20eec1da8605029227c43b580a0822f1da43b383bb076a18140a489f10c0a17dc29a876b0ece028605081118d161b3a050c7690ece0ed41d3834e80b31dac02a83e30eda18f202ac7690ece1dac5e880c70d961da43b3876b17a20eec1da8605014205244f88551061a01641d785ff00aa067403b819907c62524063875d0c1211142219289079a00440b4816f01fa2b345e4811b0d621a2c36e86a50d9e22ec1ed83fb11ae2eac5d7884d09ae166c24140a180b20ebc2ff83bb00aa06740cc814b07c61da43b3876b17a22524063875d0c0a17dc1da8037002600440b6816902de03f45c18acd1792051408d836b039a171c4f886b10d160c342a886dd0d4a22e428788e3079a1f4408881b117320414213867e80b30eec3b487670ed62f4406385f7076a0e9c94a89f100b20094011802103922b340508b990c4e334c08182f116c5028602c8023004e1da43b3876b17a2031c30285f700962c0429a862907a101663b38769252a27c43b58bd1018e0eec30486050772045c5cc924508862c040168b6f01f2267202ac7690ece1dac5e880c7077618241dc8055252a27c402c811701422e6407d9245133a2dbc58040598ed21d9c3b58bd100aa297c06380270d9618243028059087502863b3876900aa4a544f880050776182430283b90142045c5cc8443065600b407c8098822f1d9c3b4876b17a2275406340a18ed21d9c1dd86090c0a0ee42228c0b17322674523802d01f101563b387690ed62f4406386090c0a1a0402a84450d95015634087670ed20284599876b17a2031c30486051946189c3148b99160210ec02a805b022e0ed41d7929f012d1b6e00980108d031d9c3b4876b17a2031c34086cb93aa2e62340c7670ed202845998a5f0ed62f4406386090c0a0164221811700360cac04f92610d022c02195c3e30ed61da43b385ff0bee0f6c24686a50d1a326c6588c930b1615cc5e440598ed21d9c3b58bd100b20c2c1868b0100ba27c202cc427006e1da43b3876b17a21d7402c89f10aa21b2c36e8c9b0656322a365c7690ece1dac5e88551039e230c43d87bb027119fe29a8bbc80b3109c01b81cf07c61da43b3876b17a2031c3ae805900ba267458082a709be18a46c58d690656366436d868b117a1a9445f83db0f4a2eac04080e886571da43b386050bee1ac428c8533177902863b4876714be1dac5e880c70eba0eec30283b5058a0c1c95583cd065627c40a48037022202845cc411189b6189c2a6883c81434aac1dd83b50c0a052400b87690ed61aa43b38a5f07b6016402e8bab133a303c04092b301420442195c3e30ed61da416286a70d161a3495586a906921d9c5e88307039e251c063875d0aa2328c658862717320f6c5d585a70f22329c080867f0c9204d430787bb0f6e220c43d88bf1162207c3e688cb073a0634195870c869f0bd41a743e38c42187c3b4876b0c0a17fc1da83af0a1e1b2a1e8cd691b16334c28d8bbc869f0d3c5b143018d16099e30c861682371da43b3876b17a218142fb83b5074e14dc17a8bbd035e1adc0848cdc822f) (q (ReplayFast.packedGroup 6 0x132c06f86fd079609d424d9179077603f43f98d990fea369c3cf91fc8feb0f041fc83f51a9e105c4ea8c128fe71ae43b3876d0ce619d48bc83a7076a0bcc13a849b0772296c4e382db11aa102c6a787f30c46092235cc6090ece1db433985f70cea0a3c26580df0d721bf63b48767067e27b439346b981be45e43b3876d0ce6126c33a8275077603f42fb83c1051e182426583cb0fea1ae437e89c710360b6c3cf83f5082e47ec9078c1290371d9c3b6867504a645e41d383b505e6182433985f7051e132c1e5827509361e7446a8399081625046a747f59b4e206452d46b98eda18142fb85330ece19cc33a83c122f20e9c1da82f304ea126c37e89c7165a19243078881119220cc3f483f503fe102c10986b91a351bf61e087670eda19d413a8673093624bc3cf83f887771fd440d892e81bf18243b3876d0ce617dc33a828f09960f2c06f83010ece1db433a828f0ce6126c8bc83bb189a1bf467347eba3120fd237ec0711a4a260c37f43bb81be1d9c3b6867504ea19cc24d83bb23ee184437e43bb98d60eea37ec0df0c121d9c3b686730bee19d414784cb0796099a06fc6090ece1db433985f70cea0a3c26591790ed61da406f86fd1a5a1fac34786d10d9e1c8c39282d30a2220f62b38825864a471a3f5cd2d19ce34c41e5876b0ed2182430285ff0bee0ebc1d383411a7a163c197857708da251c5bc862716ca10ec51f83db0d161a9237ec0df0ed61d9c2ff85f718d64a442c786fd1aea1bdc45289ef11791bf63b3876d0cea037c33983eb84ea126c345876b0ece1b4436782d30a2224ba06fc6090ece1db433985f70cea0a3c265849b22f20ed41d382f301be349469c83eb0d1a339c69e920b1a590fae69283cb0ed21d9c30b83eb0e46159c4cd43eb99ce34c4692876b0ece182430283af074e0d0469e861f065e10ec6908411166a2da435a8b6681bf1d9c3b6867504ea31ac06f83bb9ae235d441e8cee81bf45e43b3876d0ce6126c33a8275051e1fac30485f709964a4412d8c6b07960f0406f8a5f0c220eec6d388250f3e0fd420591fb082e10441cc86fd1826356437b8023002e27a403143bba2f21d9c3b6867504ea31ac06f86090ce617dc14784cb2522096c1d383b505e60eec93f86050bfe0ee41d78a5b0a2228ac0cd826f07d609245534a2ba52231ac3b5876905b606bc3598b3b15222d7c51586fb029e34021f5c3cb0bfe17dc1f54a5fa2f21d9c3b6867504ea31ac06f83c10ce6126c14786090bee132c948825b0796185c5628da7104a1e7c1fa84111ab2188c52f479fa2f220cc46488810c1e19243cf4ac58c121d9c3b686730bee19d414784cb0796185c8bc827518d6037c948825b074e0ed4179860514b61444562862303d62a9a562c6090c0a0ee41da824914be2a9e21d86b881bf037c6cd4a5f879617fc2fb83b9075e09cc1f5c48d07d5296e3b3876d0cea09d4339849b141b0b6c49747eba52231ac3fa87eb14b635c46ba8cef065e283252dc3a7076a0bcc3fa81af252231ac3b58769104a2834359852116be1bec67047eb8fd631346928cbb19ce0f041fc8071034248ca3f5c92f18aa33bc661807103421fac1014a578eda1dac304860507720ed4123843d0c89293e29083f88d731ae43e74a4787820f146b24a3f8c1218141ee843a909b213469e4a0d874e0ed4179876b0c0a17dc3fa853b035e2cdc3598b3a93e32a34056897e90bf009c3db406980e201a23e5c02523d5037e42f80de8d731ae43e549ef8a220b4c36a48b3914222ca466c8a111991ae635c87f293db162463549e98426485a40ccd751032369a4c1c9831a71279600a91d493ab005c8ea49c79ad2366428c8d8a90c31dac43049aba4124752430c861133b2bdc3138ae29307349428c8d2c8f971dac3e58982933747a469648198a3236523e5c76b10322ed43e549998ffe2324419899787820fd24c9c08b04e5260e40c8b8d0c522b823edc1e50c1e4a5c3ed497992f24ac467b49798aee15cc67949498bfe17dc2c5479d8f3a1e443b481af0f3a1bec5ab49478eda1da40638bc10df62dda4a0d20907d124fe023860e926301d43bd492f878247c410148d58782481c10148d3a2f6209a45ecd65078a35d49608cee914b35941e28d7519de15dc404487f8c92473a430c76d0ed62e3c5df862d15e9217e1978cf8909b0b6467047a980521ea2412cda71a72209467f483d85b6209619791fc9037206c41e8d709037209440d483f84ea47f241ecd650a3a330a412c5190a42333240cc76d10311fd63fa8cbb05ba24c23d3c76d0ed61da43d3481b9b26146c66e481995de2ed45c547cf8ed61d9c0638ae50f9e18ac5cb48118e26488427e47a981fa06dc097470590661ea237fc3c12315011e37f8705008d20268e784fc8fe71db43b587f316b22d0c3148b448feb0b6c49840df9a62037c8fe47f38eda1dac56b8ad90c4e2b4a3e8d1cb04011f3e3b5876715ca2bfa3e6c029036e034a3e5c62715e11f2616d8d2c8f7b222430747bb8d721c4a3dbc01500211ea628883f88f4f2f2c57c862d17251e8601091ea8f3f34d416d8d9e8f3b1da40d78b390df22cf23c8c7070e02011a3c7c769030a2db437c8b6a8f1711dc67547899106465a3bec649242d1dde3b88969016e25e23b8c0ad015e2a0239bcba1173a197458346a1970e2c1432e8b8480d3) (ReplayFast.packedGroup 6 0x2cee3d6810e966f1f5c1ce4b3589361f32572cae507f12b8624d8ae090271f5c4094b33884a101a598d18507ed2cb623884ff07d92ca61e1847722f92c9e2b384fc96470f1c30d8616962f102c27f92629623086490b4b0b8d7a18b41004b09882e0fda46ac8d50c1d2c1e2518461233a0fe2582c77f100a0afa581c1b709a10cf618882f4866f0cdc19e4b018d1a1cac39487530e760ef257fc2cd0456303a465c62311952bee27680f8867b0cf41de47518ea219ca57cc8bb15ef4ab439a4af5a3320f4a579c4a30dfd2bc616286aa95df104c1fb4adb89ca2b6a572c49b0d7e2b8639f867a91af235c2024adb857249b256cc22303c12b5e10981e0959b1194564c51109361022562c575080a101c24d8511154f119491a88949523084c1064a5f88160f5252dc40b0936101252bc68d0e721ca2523c2750cfa19da3cdc0d7233e1e6c0434a3f857e28ae8d881e493df11844f6d19b07a927a641488870cd127961e380108a930f1c3468548938f48544d5c8af0d79266e1e488b0930721e44744941864a222a49fc72d0cfa198a3fcc7f90f0524be311801d07d9238e23b83d891af126c23048d5a3a613e2465c01d03ed2326230840b08e20fa2463c773117f460c1fb48bd89f247641ec48b18d1a4862449c3c9112522a6213802700c1229623e846091430b0c403884a913711dc1ea48958aea13f2449c0311245223625183f891171afc27e873f0ace1caa419c56710651e161e2878481cb073c07240598a9e0162408c3c5102106661e38198865707441954889869248f243dc1cf245101562a5805490df073c918441d8a961072407c017101d081e00b8206902b0c5c91c43d9877e0f62370c7630dc11b7e3b186de831f073c0c7418d839e06320c5c1cf031506460e781908e8f1d7c3a347498ebe1d223a2c75f0e890f4e1df83d287af0efc1eb43d5877e0f5236ec7630db91cce3b0873287e70f041f943f787820fda074c1d301d104e60e88138826b074409a413783a204da39ac7610e6911861e1846088c70f0c231445f8786117a22ec3c308b911961e184648d071d9434147d790f61f5a001c8150005201e40a88068f8f20543e347b3902a1eca3e2c86f0f891ec643787b08f2f21bc3cb4875915221d23fcc8a90ff1219e45f886690d7235c43547c391421f0a443c8b111351e6e458879a90fb2324446479591921e5243bc8c71115193e44a864e90eb224c327460f910e183a2f7c87d0bdd21ce43b85ee90e321d42f7481f90e617ba40ec8710bdd0e7640f839c8f0720741ce40038f06000a27cc3c509f113f61e284fc910b0f1c8df41b1839a06c20d9c1cd0365039e0e980e687f30f041fc41b5839a06d233fc5e10cfd0e662eb839886cb1da41b246cb83b61b2a050c01b01410c2e0ec830a844b0074112411783a6045a3d1c3c70f45220e2ad92749103006490d485b878e490207dc1db01f503d60ed80f481f3076c07c43e9878e0fa207bc1db01ed066e0eb819a88d70f2c23541c983aa07220e2c1d503890f9e1e383e687db0f1c1f643e5878e0f92203c3c9080d10161e48404829307640a4414383b2050a0a2c1d9028911a61e5846888db0f2c23646f38ed61bca0e1c1d50385071e0ea81c68eb71d9c3ad473d8ed21cf2220c1db088120ce396872890430e742f792591041205e40b839c90470e7441188209037131c0168408903303ac04d47bb8c1e46ac443888310de22c442d88cb0f7613f23fbc0eb01951fd603a87f188ee46b2113c3c1044d1fa647187f68f3f12341394705a3061f7237ec27304b11bde16982c28c8b0c9412f825a88df0f2c237817701a50fd603991a487d70a1c015821081bf0f2c30b4051867e0972023c76d0ece18242fb86730cea0a3c26583cb00a20c0430487670eda19cc2fb8675051e132c06f805107ea45e41f58d31008e34f21fac7690ece16243478722808f18243b3876d0ce617dc33a828f099645e424d83cb00a2291c69286f704b6037c32280fd008e232441983f5082e10445f989ab1a411bde192876b0ece34d432491ab0c1e0b4c44086d511921c121f5c0df22f2014432280fd0c121d9c3b686730bee19d414784cb079609d437e83eb1ad235d437b879f03fe1fa446480468f3f086c10f8d0f13ca2ffa023ca470ffe215444080468def1d9c3b6867500a209d419291fd05a61e321f5c7670eda19cc33a83eb00a1011e3078a4700a21d9c3b58649008e1bdc2b38d8f058627bc27e46b9858a0b02322c76b0ece18142fb83b5074e0bc429a86d480a31d9c3b6917900a219cc24d8d2507821da43b38d2d13060fe441988c90ffe215427e84f90ace191416083250f221c9c69e464589fe1dac3b483bb858a1aa2028c0df0c121d9c3b686730bee19d414784cb04ea126c8bc86fd0d721e7c1e591f70c3a186c52b83a7076a0bcc3b6876b0c0a17dc29983bb01fa008c008812b00a2014c32246b98c121d9c3b686730bee19d414784cb01be1bf413a86b90f3f35c46ba82db04061fc43f48815119222243ff879e8fe71e7419291fc8f3f291c49f91b48d731d9c3b68675051e182433985f70996037c37e86b90c221e7c1e083cb04ea126c8bc83bb0fe6206c4e3881901fa011c8c287f48f3f0f043b3876d0cea09d4339849b125e0fe43cf888490370f0430487670eda19cc2fb8675051e))) (q (ReplayFast.packedGroup 6 0x446063876d0ed61d9c5d986b30222476c6c941998dea25220c7c6090bfe498c1f2801b092905ae08e80e3018e1be437a876d0ed6066408e856d0cc2038c06386f90dea1db42ff85f702d6052c2c88947236e2c320b5c6250816038c238811d0ada19843168307018e05ac2e987412526031c37c86f50eda1dac3b385f7074e1a2c3678047129214c4639828f03922afa0b5c56d0c4a102c0718471023a19843168307069a19942a684d50e5e1d7440f816b244e063a332cbd708ee2f621a6c78b19e50c1e3b683e92412250c567418f8bfe1bd42fb840b01c615b4063811d0df21cbc398862d0b1611c4312876d10c229444a1818f090211f46a2416b8ada0474397854d0eba135440e92c910f218b4330847101c6031c37c86f5081618943b686050bfe17dc183858b10c2251c4a1816b25262afc3a186b303622ecc0808536860f230c37a85ff0bee1ac436e83070b161db41da83af10c22c3494f8b2e823b15b432480e3018e1bd420586250eda1dac3b4875d0bfe17dc3d3893d179615342c58bc10f2217144bc92a716fe052c44b86630cca11c426a859b12860474358834d14b205ac35c8ac6869b073c1a6808524a91ae63ae81cd06f249ea08ec76d0ed217fc37a85f70b162f042cd89790296031c2e2876b17961d7430292930e861ad43598b5b176e14dc080811d024627ac56381d103620f7c2f7456d81c6102c6bf83c30c9a1ae43d382130ad91ae66bf864d0786038c06386f90d7218b42b649458a2213f235cc6f509b71db43b581998bfe17dc2c58bbe81c7136c31581990d2e196c3268c7322f20a3c13a80e309362fec62680730f111a5e32683c30adb31cc8bc8275242e34d20ccc4db0c4e102c312876b0ed218242ff83b9076a251457e856d04be1ae432f8ba70922066454991790c2e092434b81f68d73189c58a84da8adb1dac3b4862507720ebc58986b9161e2e9c2b68273187233bc23c8d54962b1bd43b587690bfe17dc6c7858b0ae62f12587c7690ed62c4c30485ff0ada125235cc64d0786189435c8a5d972a19a235cc47108ee11f435c894395260fa235cc7690ed62c4c615856d87720ed4137919a89b7189c315876b0ed218242ff8d7f0c92136c6a28491077e15b45d3865f09022c4c61887bd0fca07841378d108adb35fc37a865b030a1be44a48b9e89b735fc3248bd90c4e136c37a840b0c4a1dac3b3875d0c1217fc2fb86b90cba1cbc398865b161e46b43e78b15030a46cc0cc84951af2162c8e684ff00ee02545e38a5d0aee15b40c784f9244e150440f46b99afe192431386f5081618943b587690bfe17dc4a18afd0f7a4a9c40388970b162f143c88a9307d211c4334825f239e1ae40fb4a9387720ed45494199878e335c0cc4b0f9afe192437a876b0bfe17dc37c865d235a35e42c58b0f236648248e68b6924c50c2e1858406a3e3086c0ff4afd88161dac3b487a70c56189c57e51ed845a07ca8f5c57300de1de28efd1cd23b5473e1dc83b5233535866b082c0a37f086c0f0920303fd46e61e18778a36f094c6394be784262f9a8d6c3c5078635e28cec0270db5466e8bc8248964f2c9c91651978eda1d9c25c8672a31720141615187919a1c4a8bec0710efd367e013840686170ed40088065022a0c2a6cdd29907ad366601380109afb4ab440f4a2d8ae613f20ccc6090bfe0ee41da8225145a06626bacd3d05b6369a6b8c4670b1535a616c91aa8f3701ac3cd4d658a621b526b0d1c523b535660f091b90fb9353e8c382009a8308b46924d319afa35842088d449a4b00941064d1b88223412687d2bf132d34164cb8cff971a20c267cc41125350e6e0e9887310e2051c20a80e7073604e267bc0c919cd33be00e83e899d700cc1084ce78712071a02ec05d063a052266ec55b0aa6100a66bc01b24c531466278c510c19334e06980cd19870ab407d4cbfa3a613f265dc51d09f932de28c83f8994708bc5e4820f03ea0c3c1c182f4993706f40694c9399a633441de4c8b8a3a13e263ec2d3041d315616d8200988b0b7c1004a5f94be1012620c4e524d930d624d83f8984b0b741614c21a3de1f0c0b14c1d86b60aa41de4bab87862eaa609cc3518660ef2607c2db03f9302e16d82be980f084c0ff4bff89d649b25fdc3c3242d2fce300860b03ae076c248809897d711f423b8e9c97cf0b140fa4be385b62f7e1008b8584262e140fa4bd1a4ae1b825b1c51d16c52f3e28c83f6979b13942024bc9845e08325e1d24b0e912ef620c889a97770c5c1274bb99592225211fc23f176b0b346074bb1881614442034baf8a220fe25d6c033005a3cc2104d26504112d2e21b8b4a8ea70c443a982f49757467c5c5884511ad2ea62588b58974b12c4214840491932d841ea42fb8946232217bc2fb07420bda464c8c9132d2e6e20883d49733087c1004b978c3610941f448d78816235a5cac897254d2e4e8d78b4e81db03b404b4b8da3320f525c5d1df07a92e2641c83f8970f08dc171820e970b0b1415f478988c221143c44b8390720fda5c0c72d0cc92df614182330419099e3468266954f15d45534b6f802e018a5b6c3ed16d313fc8ed4b6780662cca5b1c2df021d27be20484070936102c4f74b5f802e109c9314b59884210125abc42508092d3e10c81e09697005c42d4b4587861dfa5a1c02d00623bd259ec2df0405) (q (ReplayFast.packedGroup 6 0x11e06180468f1b084c0fe4789864a09723b6c56724591dae3e78ac28ed3054451e476780d61dfa39bcb1d163e1be458d40c3a32e030a35cc49b132d1a5e10981f48c130efc3c0460584be09622ffc575237117de5018103134d1146470874887c72914558814f16d50ee64f98a7502ae29c21dac0eb00c107b62288780835f0cfc12d40c3808e0f241f19277018632c20c2c64b02370f0c3c040c3808e030c3b5876d07c618fc1dc863d08620ed408d9179048d046e30280470186216495b878d0c1217fc08d84910dea06bc3b485f70b1607b42b989211b2606143e486f9169107b602380c310b24adc3c686090bfe046c24881af03da1e3c3ce847725260b6c69041ed8c1217fc02380c3023612441f1876d0ed618f4218863f035e0ee4639828f04a603e439b92ab0f4e07b404d460581860f8c3b6876b0c7e084c34b81ae87eb09d41d7c21f03fd030e0d780c31b1615cc32683c30eda1d9c639828f0ce60fd463040c381860eba1d3c3c322fe21148d991cd112e1172061c3e301860e9c2ff86f50bee162c0d7860907720ed400d8013003221843df849104a215cc37c89210d710ebe0d7864d075e1e240d7864d0eda1d9c639828f0ce6126c0d783c307c645fc496884509fe119422e807308e20fb43024789835e0f0c3b6876718e60a3c3398c5d07eb126c1fa43af808e06bc2b9879112f2224c8bc8c73199a34b413a9286874f17fc37a85f70b1606bc3268789074e0ebc61c806f07861db43b392010ce50ebe30485ff092a06bc32683af0f4e1e8c496c3c323a11e8e27f87a2875f1cdc8db878e874f19341e183b9076a0ebc1d38d8f182601bc23e87788f1306bc32683b9076a0ebc1d385731b1e304c037847d0f1124866c784771a91244623288978936251420448618eda1dac1dc83b52512004c00c8b91171e0944314899c909b298456a8105137d206620589968fe746445a741afa2f20f8c02383c9035e49dc6c341af835e1db43b387f30ce9203e29882f28fe7011c6948275256e17fc37a85f70b16203c6c182db0fe5203e3b587671ac906be69483b5074e331c17882d9035e35fc324876d0ed21d9c33a8275040647f48bd86fb124248523e7cb7b029e2952302c6090c0a17fc2fb8c6508ee31423dfc3b9076a004c94482510f9d1e3e3b4818517421bec3c747378eda1da439b47898ece1db4339849b0f111e9e1dc83b5075e0e9c3d3847d24e611dc3d3cd5508f230e23c5c01310311d762ba91da8e8701d42324741a3021172397d1b323520afa35cc76d0ed61da45d18ae90c522e9a315c62b03c11ad65b083d68d6709d412c4665910e199a330c3c10f0115b62888b888a9b009400844db80e21efa20dca9d150e041c4d9430b84e6096a170c48d08d5081e32587888187030c02340e38066101a061c0e3023a36546d18d870c960f0c061840b040e0b848bc884c85c300c4203853122f235d2103d1b3239a1ef44039215115e0afc1038ce10062101c28885310d7a369a103c2c50ed61da435486a709fe1a2c27c851d1b4d0666307816b80e62d12088c26f003207ca063c2d307d5031616e89c68187038c02383c90ada038c0cc9179008e0f2408885670c4e031c3b4876701861c9c330833f25220f0c69440c381c606640619179008e0f2408886250c5a102c1dc83b51b0e34f41e187bd0c1e47fc42480c502d6093c24d8015040e1184947807518de0804680829f1099081e238854309b503161e18bdb0792189c06385c508161d7457e859d018a305c0138015061503163de91ff0a9a18b420d8879242e080447483770cc9030e8bc80470792189c06381110b8a159c312862d0a9a038c205876d0eba0ee41da824915fa24442ce82e1014600b420282070ada066495c89c303a219846c38c17083600ec2f7896f07be03140618ad114d60ddc0d985751b2919863b487670c2e1c9c3478325067e19846358d388adb49dc6d14207808e0b8401691790c4a0ee41da82490d66081c2b68ca68d67011c20582e1005a10141dc83af018a1aca170c11122f218941dc83b504922bf42ce80470792189c06385c501c6102c35c8027080e185c35a856d002e203c17080108adb45e431283b9076a092431686270eda18242ff84910ada2b9a35ccafd0c4e031c2a6862d0eda1d7430483b901f225bc0e984dd103e21e495688e90e920e4439a46b58d1a368a359c0eb0df9199635a87468cc71a3c29b46618d6a46aa0c7c01523d904460718111031e368a183c3c90c2d044631380e3081618943b68769033204443d3893d254e225c3318471128615b20b5c3b9076a05aa088c0e3033218b4313840b0c4a04442388661060e15b6071818f09b7361c23b8d5c8333192c6c3818f808e04761e49276822304441e186270c5a102c312876d0c1217fc1dc83b5237246cc3078073239a212422e849b023a12440238ae702d710140139280823b063c27f91db0cc9044620586090bfe0444248818f09fe46b48d991df1af104460718d870c5a189c20586250eda24b457391b3128647346988d450832300c01384070a2235e43b5876909ee13fc8fc40e388161db430485ff0bee1bd407180c70ada192408e86f902d6136c08884910b162e72088c18f033246b430788492366473427f81110a2213dc6bc91b908ba01cc24d866598ba011c1a6c02d0809) (ReplayFast.packedGroup 6 0x25de0ed81d512c207644a7810312f60eb41d983b7074a31e44b589a3048e08140658977016230fa4c5c1db03aa25840ec894f024e262c0828c70831700140038c1b0032004c0c589d717ca00e41d683b3076e0e9463c920b190207540eb89dd139205f45568c7502aa268a4eec005000e306c00c80130316275c5f28039241632041d683b3076e0e9463c81d503ae27240be89a3029a31d24ebcbe500720ecc0ea81d7076e07644fd8a11048e275c1028125144a040c63849d783ae07544fd81db0196277450d49c99836004c5f2818b00720eb41d98019076e0e9463c920b1902001c00281d51392299412389a303b607544eb89df13c72b1c61f49df83b607540eb807100e602a463a8c8f155248d40bd49d783b607540658a7b014e30fa4e4cc81075a0ecc1db83a518f2076c0ea81d70c1618044d180a5029a30fc63a80cd019605ec4e488c904be027423384909393076c0eb847104a602724d1c3bf03b6075c3b78b8b235e11c491081e08317306c9058c8103b2075c4d181d5136a062c0a6814f13ae00144e483bf03b6094c04e8471171527260ec81d5136a076c06589c913bb02ac61f418b800e075c0ea8c1b18ea05ec0be81d9136a268c90586070bf2076c300850f13be16940c581e711ba278c2c59231015602b44e489dd246b094c233809c93c71bd438c89e324670d4439a523183aa00140ed8c3f09820332914c76f235e076c0eb8b8b03ca11c4910c25f0139486e30c92189007200c16152198dc6190a908c6070c02143a907c1db03b22b4c4e7803912f5482e00d8c1a80fb076c0eb807b00fa2562904c41908222ff2903c317061e083a900c3bf0efd47ee2bb84fc833b05ec2d8819ca3f310c40138404a3ef3b6c0d08f8692cf259c0818952a3eb019402f855509e218328f6c00d056e0aac06751df854e137c34051cf8c2a184c35286ab06be0c5c1de453d861a154409b92df01cd14e629e85f30a7146de1e383c90bf617f421d51ad8792155429951a581560dd40da42cf8c2a002430982cf0d4e0d8c0fb519b878e0f242fa85f30875465e1e383cb0b7212428c0c3110556081412751798bce07226d3c023025d368e2bb91da9b2b16c42c74d9389f2363e8ec83d6979b12ec23546898d122f349364d8b898211aa6c3c79300850ba601782e90421360e28d84f89aff13c407c4d7d841e0e0c18780469af3188c0fa4d75871a179c0e34d658b5e1cf26aec4131a0935562408d1a9a931cf43564d3d84d234f26a2c25b04ba09b41348285077934f6136822f0c3a094c5e4820b000a0dec0fa830f0779300e1378c029a731394337825904d249b269ac315077934c630e923a9a5b18843ec4c03980609625dfc5b9177d34a613784989a43176438f875a9a230e2c1c0825c8abb15842ae82249a030e0c57e4cf38ce23386346872a98bb00743118c5c977f250c5df873c8bc7178c1c3875a97f72fec2354cd78ce6333633d8cc7855e49b25fdc01d0c462fea658c46b245a329e2028409172317545c84c4d8bc2339a601c28d04b600641378111180631340fb4c73867e19c43934c6f9afa1cd2635c57323b531960028c5d84b609640f981f718560d4c62e4c4d86a63132630c33f030131761be8c4d85560ef261cc5bb033930c62db819c985707dc18b81f2983b005411e81f2982f10641ea4c0384de0064088831703ed2fee67784c10f9211b25edc03308092f6606b8042979700541168bca97af16cc3064bcb83e60d6c0fa4bc78a6204aa5e2c03308112f06136825a977f0d6412d449785122e8a249c4970bfa124a5dbc41307a92ece2b98b8e80bb158c02e4ba78c7609425a2c28700562d140b44ba384ba0d5412c4ba184fa2e7e15a8258973b0a2412c4b95866605ec1b0825a972708e46924b918aaa1a125c7c465171348d427e4b7f851208325b5c28900a12d86261840896bb0cd412d4b5b905221149474b4986ae05c493e44238916108c3064b1f80662c7a5a2c20d04b20dec597c31116192c7e106831104ba0dec587cb0f04b9048e1c281230bc2072258ec289162a29ac1bf81c904b200bc108820d05c62c3258ac5e50bce19ea589c27104b52c3e12c8b0d85620d541de4b01850e00ac1064afd86f60972574c26904b12b9e0158ac695b7076c0ec8025002a08b402f4ad183b607545634acf95620f62563c28701952ac68ec91da9527146c8f34a75843207fc538cb930fcd279e0ed81d503b2279c4a980ad137529ae144825c94c317840e14a59821e0fe43d9883a948b008c4914a158bba18324f9c74d0d9d27ae33a867b15b608324e3c37f0bb605dc0e249938566264a4e1c3c323491ade8bd918307ee1adc10049bf85b2353a4d3c0eb00261e2c04c899d86c249f24bcc0fb12e70ab412c496f8aa614da4a4c5df070e1b343ad494784ba09641aa82b304e5250e1b1873c810b250c040808512e5250e50a808312b10aee15d80fa927b15940a2492da4da2486133873c912f00c429884088d2b2d7409a412d8d2a185a094c129001604b2449c25906fa096a430c09f01320acc07c4859846e0b941074047808e307240ac04716010cde02383368d0b011c34244d7808e135a3e4c04724b91efe023926a8f4f011c40a47a3808e49e2306c0470c190ef602383bc8f3b004c014813d07691e4628c83f28f1f11c4061c49b08d5))))) (q (q (q (ReplayFast.packedGroup 6 0x764000856700d601c44b28c371846162461e8649242a46cc8bd91cd09fa14444ae8c2704060b4c16c8129183d195e235847101ca181c2fc81db03ae182c30081d90cae188424c898718a22514624894f012e097c46482130436088c6258be1004a017a4c3c0e50c160edc936807112ca289c6a8895d130d289e23586010c16126423880e5144e0f542058419104a2f92513c071105a00043078c75194a16243248cae8caf195c4c6cc3f00d6306a32bc657187d253e300860b0bf2181c628840b083220945f049458c02182c2fc860718a201dc009844517c21064099465792ca076c0eb888101ca182c1db926d08d611c432b8d191aa225141ea882722f647c44ae8d32928b35442058419104a303232bc96500e2076c0eb888101ca182c1db926d08d611c464b856712ba261c4a286490cae34ec2c48ce48caf03941d983b70c1649b44ae824912e2195a4a2c001254e46cc8cc91cd128a253a4b8c3cb24ed195e324896503b60eb4300873d1a3a47c410d87e712e246bc32b81e0930f00046848ce91a3e162410d877d1ab525761448676929f0f54205882508064822412c1db03b2004c0c580608f0b01ac4c6407d80fa04ca072c3cb144a20944c586070bf2325c29b856703b6075c3c280a1130e075430083a50002099c3ad858f1516039466a8cdf1972192416d91c112ba0c94621894f02f503960a5807703aa075c28e84fd10ba474c40380e5144e1024005817b064a3092513c0011ae62aa46b540e58a3a13f442e880710aa460c1d686010e7a076c0ea81d723ce0fdc26782dd184a25744bf8a8d144e2d545a9836d0ba216a40724aa98c92183a545cc970ace076c0eb80a1130e2a2c16e8c70951718042fc8c970b1e075c0ea856712ba2a2c0bd894f187d2a2e0ed81d5064a2b9c6218a7b8a3a471a4c5c3b3074a0bd2412ca250796181c2fc81d50c0207644c582d31049262e4c589b8904b325c51283cb0bf218044c581d503ae07642b38a41005e099c093858f0a2220940bd4a4187660e94179498b81fa099c2c749878c0e17e41d981d503ae0e940ec898718ce01c467e898b01fa05ec19289b905a60bcc8e3802f0a22049a4dcc125025200c4299498b8c0e17e41d981db03aa0e940ec853705ea336c4ae89b9131602a44b38107129526e60ed81d503b202940848966931707540ec89b9020e2aca4aec1db03aa25744be80a5151525760ed81d5015202cc4ae49879aae181c2fc83b303b6075430583a503b226444c380cd0a6610f46b78c11005600a4515841305f2336c59f8aab020627823c2cc9703b607542b38785192e181c2fc83b303b607541d28567148229ec03580711876308c554853705ea307c28e82dd13152aa60ea81d703b203f40bd83252376309c0178125024e0b4c28891c694f7290464b85f903aa075c1d28c1918ce01b462385890eb6263407e817b064a29ec33d498d98ce181c2fc83b303b6075c1d2853718860bd428e82dd131929ee14491bb189529062fc83a504ea259460c806d188e16243ad867a8f0b2b9c4c8898701a2033413a8029148228ac1d283b305f2181c2fc85330f0a13f442a918322f629ec69b8c3b19b627741014a7b83b607641fb8a7b17d200f401f895294f7076c59e8c2717e2277401e897e94830e941d982f90c0e17e429981db03ae30b46b78cc11a46147416f898c8f0b181c2fc8533148235bc6608d230a3a1e140ff4a41874a0ecc17c81db145613f442a91830f5a45ec0ff8c2719722fc44ee83f712fe00ec0864a2b8a32146c66d4a2587960c024eec1db03aa075c0ec89dc943707540ec802f01fa0bbc09249f1985a01ac62949e38a360b648e3496583b6075405880b5014e25924efc40b0426190a4eec5f700f2259a4c3c1db03aa481203ec1db03ae01f44c380791481275e60284171b11272630381db0c16076402f8067002e10ea4d1c1db03aa0a3c26080d09323076c0ea898f805a12ec066498d92fe01e4513498b93e22d320c5c0270c0e076c30581d90876062c0334989881601824bdc40b253525c657680a912e125de10c88c8929f076c0ea81d7000e002c4a7809892c30ecc1d683b7074a304a4accced08262fb24a7c467019923b651582c090df104c0994741851e032a34acbe9043232d21cbc2d904050886147825c83631b8c35341ad800219343a0418b87660edc1288025049104ce0ed81d5031625840ec894f03ae256460d80130032482c003800507660eb41db83a517ca2f546408c79131606b49088133131231c42d2854b024a1a541cb8221036231d42e9817b10de2642110c1db11da07544b081d9129e075c4ac81cb029a268c914830904420d243eac1350fa7105413143978fa61f54913841503220e5c09a486f8d9a348234ac39107261a540c841ad83b607544b081d712b205f44c6815118e904ce00283b318360eb41d283b7003231e40098be50316482c6408977043248dc11081db03aa25840ec894f02662f5447681d712b2072c90889890b4a21bc91483490322079c1ce81ad13c521be0c5920b183600141d983ad074a0edc00c8c7900262f946408977043248dc109820d10de0a5461f486f800e075c0ea8c1b03b6062c4b08959029a31d40bd801317ca0eb41d98019076e0e9463c8005241632044bb822103b2253c0998601035a21bc19f873d131d) (q (ReplayFast.packedGroup 6 0x49b44608a5087370d1c3b0872d03aa075c502836b03b6256c39b80e10c0e0ecc0e5860b076e0e6c393811f0ad249b43798a510d620a9c3a288e511d64ab44118735060a168c510869f149515a60708da103ae076c4ad81d5140a15a4528865b0cba0f8c50b8571182a00ec01c8a430c76284a2b8c1db0c1618040ec85710c6e18ec21b920d00bd18de0ed83ad076e0764033806104822d1a2b8c021004631b40d08cde8ad3075c0ed895b03b21e0c31a8a130837019c01c8c1487371cb42fc83a507361d6c346872887371cb40ea81d7140a1cdc07081d90d821b143618a290252040c3948cde81c317e41d286f507361d6c31b86c50d86038419781d503b218041d686f50e7a076c0e581d70c160edc54f898516f628dc4ec8b7516721d842d483510a8a173417f83710dc649b45bb82a709be2082070c6f50bf20e943ad86b10c020eb439e81d5039607642b485770ae21b7445687690ec203840a889a108362a742a2852390e2219c29140e18ec207540ec812903b6072c0eb89f912ae288c51a810305fe0dc42a2852319aa21a443287312542205c40e80e1026d1b760ea81d70e0118de1cd8601075a1bd439e81d503ae18dc36e870182ba055c3808a0a8dbb1bd42fc83a50eb61ac40ed81d713521b744d0815112ae137c2698a390cd628c236ec8ad0aa20c3430083ad0dea1cf43b487610ae215a40e586dc9367076c0ea895f054e2a824d4c1d503ae2a8c0a88a3a8ed307540eb87689343076c0ea895f09be134c550866b153122b60ea81d703b226840a889b28dbb21e446186dc8c6f1bd42fc83a507361d6c3588601075a1cf40ed81d50396182c1db81d90c6e49b44d48b65153e26145bd89d916f22ddc3b08351061a154415388ad2542208c0d1813496cb076c0ea81cb06520cb439b814f15822b0c4b48b65157d26a60ed81cb03ae076451b8a5514a6256c4d48a5106520cb45b2c761061a1544460c2a7104622b646286dc8c6f1bd42fc83a507361d6c3588601075a1cf4312832f0c6d1dae0a785a915851cde0ea81d703b226f40a789a88c6f076c0ea81cb03ae076454f898516f628dc4ec8b790ec216a418685510dbe230446188a723be2ddc3358b710ba2134c43c439b8c020eb437a873d03b607540eb860b076e076408f875f0ed648c454f898516f628dc4ec85d30b5222b415382a3053a2ddc56e873724da18dc31c866f16f22d945b8855100761374056839a915b075c51b8601075a1bd439e8b7b0b520d440ea8a9f0ba60de40ec89d903b626143af81cb0c160edc91a882311d623143a586b1115a2ddc936862524722de431a8b6509ba153c410523983b2276491bc5510dc122b60e58823115a07644ec81db130a181c1d984df23be208431285510de62de291ac1d5153e174c1bc81d913b2076c4c2875f0c0e0ecc0e5830905fe0c341828add16722de4595878316ee137c91a86f30d3e1ac43638b730e962dd429f8982a46b189431d868116ca22ac2a788788f07182c1db863724d9051e07381470f052cde08182ff166e06d23b5c1d503ae1c1c37d876aa46307540eb86f90ed31da4552522983b6075c1d683b704e6006c04c522199e2308c23e8cfaa423123400d82e108da2f343e483e8a41719c43955205855209ca52bc5ad14ad47de8fb8f72933b16c44ce51d18ef6476a8ddc5d50a692cc61e084111661367e133875a9aaf17840e24d51812a30e207dc2b301f5347603880028a1b142c286860c9927217427e4aa780ea2a9a628c35b05a1310e347872a987b47ec2bb9242987711b4270922c8cff005c1f341198cfe156408c83a10289307e2d6849497db109c6cf4b55909611925a6c28b04fe0ef2576c6a506361ab2559c1e515531914160444b87aa112c4cb4225878e08924e4c0132319204e1df92a886630f148e8430b805a03320d9c36b0662204c0d940018c0217e4000858d0b160c2c4c3c28f00a120660038098861700046478073187d01f603e806b00e630ba03ecc5700de3062000cc970c0e18042b380010936119c4c3830b09fe01f48ed88552306143c30f83e190320fa203ec567192e00042338987061613fc24d83cb07660eb41db83a5000a001c4e48aed07c2005c03e8b4d0a3628ac5f48301082e324a185caed03b6075c0508c1b0002261c24d8c970ace0c2c00280071392479c28d8c70939307540ec8ab3024d0c2e000846715da24bc0ed81d70142261c1f78c970c0e0eb430583b70ace0f9c1f682730c36110c4e4865704b60c2c1928023155127261f783b303b607541db802113922b9c1244b5384c20782576caed130e0fbc00084670c0e076c0eb860b131a0264009843d00fa32042098be4969b0fe48f284f695db13040004ac78c7610ea559c51123cd2aa603583ef0c0e17e429a8c430a3627748e3430b87960eb41db801102f20c2a546c1db03aa2b9a545c4b918a5261e000894f8972321a407c3b303aa0e940ec8031024a203c09346578cae01ac0388c228caf30640368c468003268c00040e58e9a19ca000c0e5193e039464b81db03ae182c1db80010ace195c050926d129e3064631806d188e16246368649242a1ef48d9917b100e473427e8511130e25746254987930e289e10182c30f1309d43c4498783aa076416982d90252310a4a7c0e50c160edc32b926d03b6075c0508c9703aa) (ReplayFast.packedGroup 6 0x1544073414783ae23e42ce8599147a1a4c51940e783b6075c4ab84df054e1d9430381cb0c1621e440e85ef115621443d586810952039c312862707de00dc2218a2e822f076c0eb80bf02a2255c47c88f702b622b407081d5072a0de40d381a306ea0dc408f8a19144619b41318a391352137c29e80390efe283c3f7820503fa34ec3a68a40817f07540eb80bf153e045c5bb814706f20dd408f866d1635051e0eb80bf146e075454f89250c160edc08b8b7724da06943e783510b5207644ec814716f2154418681a903b6261407081cb0546047c2e9874911d223ac43c882309a60a745b8866f16350a8e0ed898503aa2a7c0e5866d0cd62c6c5b8829d0ba2134c41041ab95f21b820d2c3ad0c02248208bc1d9017e27640a38b790aa20c340d4892503ae28dc0ed898503aa2a7c0e583ad0c020a9c26f81ab0f9e1cf434681a5022e0d2459586a30c2d069649281d913b2076c4c281d5153e075c1bc81a703460dd41b8811f0a7a2c6c59c8569006e00e48c08adc822f069426f82a710420e740c480491b2e045c0d08134834b0a9c0d241ab854e15441868351054606960d581a50fa90a8e1a885a909be0a9c2a8830d1042068c1954147835202fc49281d913b2075c0ed898503aa2a7c07082a3028e0c2417f830515ba2ce4595878304c62ddc08f84df0ba607644ec81d7146e075454f81cb0d3e1a745b987cf0b4a152c63741a9817e2494070860b076e1d945ee8b77029f099c9364147817e0d14151814703b227640eb8a3703b626140ea8a9f01c2072c1ce92671b2e4ab40d48add007210740a78b72835302fc1a282a3028e076c4c280e10f0606a426f8b76868b24940ea8a9f03ae0de41b8811f04c62ce2151c1d7017e28dc0ea8a9f06920d44595869d0f9d06a60ec89d903ae28dc0ea8a9f03960e749338d97255a053c5b985a50a9620840d28134829f1a6c3e785a90e69051e0ed898505460a9c56e878316ed02fe07081db03aa072c39b81a9029e0d144b480bf0bda17ac2a5854f0aa22adc5568ac1028e0d3c1b3882305460a9c53483d3157d0d9e0ea83050d3e2a121a7c1d511be1a6c1f141538c0e17e41d983a50d8606420a3c1d51216075c1b3836d151e098c08f40bf83aa06a40a781db12d2242c1a287370396075c0a98a6900720a8c184834f023e051c55f876509be0e4c1b38a8f04c62b0431480bf01d22f443d240bf86120a8c01c81d503ae0eb41db807700fe0ee409c82730f72077433c80be87270c242b8414783b607544b481cb0cd619b455a80d11502134c3b8836917a6051a1a7c7370612076c0ea814f12d20d140e5875f06da15c20a9c1d50352053c0ed896912161cdc07081cb03ae0d3c0a9839305fe0c341828a8f15822a143c18abf09be098c08f85050d621b1c55c85cb0e8e23a443c869d0ed514160ea814f03b625a41a2860707661a74379876b1586189439a88db114e477a131c6070bf20ecc1d286c50323367c37941538352053c0ea890b02a603840eb819106d20d9c1b68a81151e047c102866d157e098c561867114821d346d086510cb648b48dc8d8484c70eb4300873d0ad219720c8c1a9029e0d3c0ed81d512d203840e581d7075a18040c8829d054e2a0455f83d30cde19b45568ab5023e338426e85cf0e7a1d243b589828323072c0d4814f069e0d1413184150e6e064409c43d187a22e2c28443e38e6a2b0a1e9c60b076e18e4936439b807604e21a7c1d50eca1d8c55f8783158106460ea81a9029e242c1d6860b0c020edc0c887650ec22afc4968ac2832306a40ea814f12121cdc0ed896902a6000c417885d00762ab401b890b068a038430381cb03ae182c4118263073a218c20a81e7026a0f441f18191156e0f4c1ed8d5b04ce11120c8c3d103b6075430586010b4a0d3c0c880770f36126424a8c3f079a263c2828c870a3613f20d4c7370766076c0ea81cb03ae0edc502895b06d60e6c52a81a90d3a1a6c5108a4b06860c142a58bd50ae2284c3c18a51054e098c20a880b02720b2c01b803b03ba2e9c521457180720a8c3e98138835318041d681d70736295439e81d5140a0dac39b860b076e294c2b8926d14a218dc19381d703b6256c26f82a70aa20c343b181d5140a072c4118817073a23143f480490dc2189c3148a43142606a42e680ab015a28743388a488b9b07540eb8a0511fa072c59b82791452197450e41a983ae076c4ad81d5140a181c30585d10b9a06a45248a4d01ce0fec01b84428cbb0ecc1db82051162092231bc1d70736295430083ad19c21cf22b8c1d70c020eb439e868d11fa1cac2b4c5f9074a0c046cf439b83aa075c502836b03b6256c39b872d068e0e6c529830d0aa215a439385710c4a18dc14e82a7143a19b452846378aa20c343b081cb0c6d15c6186876103ae076c4ad81cb0c160edc9368a51054e137c411922511be038439981d7076e182c9368a510c4e290c46f81d501c2196c1f187350c0e075c30586010b46292c1ed84910f0e10ea2b4c76103ae076c4ad81d5140a03842fc81cb0c160edc1d285690eb6047c2e985710c4a49b452882a7178518de41188c50dc115c60ea81d7140a174c3a48bd111cd15a63b081d703b6256c07081d503961ac42b486250dbe22e446288e110460a741538a1d14a219b43a2811e8ad31ac43b081d703b6256c0e5860b076e))) (q (ReplayFast.packedGroup 6 0x2b12150c07315e507463258b2880b3074402c40838542020a211c01b12891086210842289a70efc8cf44a980e62c1a253c03910290a8e27082a289070f04001441d8026291220dc0fb12f1105658f8cea880309f457443b580260ed21fdc3c1149d09362d49232849709341d8824a87c72d141f543d38baa25ba1e8c1d516390ee6347922a87371a3c4f94395851219ea131c02f04c50e4e1b08d5087230e348bc4377878e157215dc4f305750dce190893c86e30e0469043698b72250a1b3c62319dd0d960178b86869f16f41b243478d6e18c21a2c01100c203f4195c31d02890c36301849885ff0d8c153c5b50e790a8e271861f07d109ee2ca85f10b25099629083f684c70bbc10841cb875a180438b873c8107020c13241ad8a12493c3da415389be054a0d5c7d90eb506a621d8060834b1d3462141a38936270a0c8c1db03aa2ad44ca80ab16490556260922c82a70a9c341414799d2181c3058959087a04ca096c6190dc618f208fc2891a49045e30c86e30c7d03a65c4846281cf06b48dc40e18a32283205fccf119f6076c0eb8471244211dc04e8881245233a2024c72d14b900e60eb81d5007205fc63a403983aa075c1d6860101c202fc01c815d02ae039c024811f19c20db439e8749141623942ce834715ed012607381d7017e00e40ae81db03aa055c4aa8049140e137c3b288f5039603a408b91df1156051c43c4117817e00e40ae815701d2039c0eb81db03aa25540248a0709be1d9407081cb075a180408b874d0e7a282c2ce834718dd045e31281d703aa23d40ec899f0c0e17e41d983a50eb61bcc504830d0c4e27ec08b812d028f16742cc8a0b0d262802096c0e903ae076c0ea895509be1d940ec899f039621c420a8138822f181c30580370a921112074c1d703aa23d40ec899f0a8a154450181531411039e0eb80bf0072055c0ae81d511ea039c1a38343141627dc351812c81cf00e405f815d02ae07540eb85c5023e170c4ff867113ea0da40ec899f11ea1704501815314120c340ed89550092281c26f82a711e6057c07081cb244a189c4fd83fb01d235cc040d18907e5012605f803902ae05740ea81d7009217142e1811f0cd627fa024c0bf007205740ab8081009207540eb88f50c160edc93681a514160d1c2ce876101c2072c637408183aa07640eb899f0a9e15444fd81471411012601c81d5017e05740ab81d711ea182c1db926d034a282c1a3876103b625540ec899f01c2072c2f484d309ba27fc4fd866b0cde051c08f89f514120db414e830d178500e605f80e103b607540e581d7075a182c30083b7115a039c48189f912be012401c89a9061a02042f484df09a62a8454c866b0cde24b408f8a790ed20ddc14e83511785020605f88ad007226a42a881cb03aa075c07389f90b3e0124040811f0b8a21e446e88e901c20eb43008ce10e921cf41c887350ed1020602480bf115a00e44d4855103aa075c07389f90b3e072c08b887911860c3430583b7010249b431286e08103075407381a31532012405f88ad007226a42a881d713f2167c0e581170bde4a8440e885110f222ac186815503b6257c48086070c162a844d980810d060e6c0c88a95006e110c1f784a7034f192c3c041a3809202fc4568039135215440ea81d701ce27e42cf81cb022e17bc950887911560c340aa81db12be240430383b30c160edc3358671154226cc0408681073618a454a8a63032200dc221824f0efe33ac40286f683234a8409c4117817e075407385c3153219c412e40e98e9a181c2fc85328103189407381d5017e22b401c89a90aa20c340eb89f90b3e240c07081a50ed20d440d54039809207540738903017e075c0c88039022e17042e28a9d02a6047a024c1d501ce240c0eb860b076e1d943af8aa1023e15a4936403983aa039c0eb89f9120602fc45686070766152c2a2854f15362a7454a8153023e051c4d9808100721bcc34f86c70d362a0c543876906960c141b9887a8073051c4d981d5154206440ed895f0c4a18ec531803901d201244558680810307540ed895f03ae27e4305860100ee02042008a96828f182c1db8146832307540ed895f0c160edc26f84dd15422a540a3c63524d9045e05f81d503ae039c4fc859f039621e440f85ef11ba489c92792a1017e07540eb80e713f205542cf88ad01c207540ed895f03ae27e44809233154a1a6c34e8a9b15060c141a4839b07a1039e0ed81d7017e05444ab81471472137c0ea80e7023e1d7c08b85c7115a03840e583ad0c021d244748ce10e7a1da42ce88790aa226a447292ad11d2072c0eb859d0e6a21e41a5854b143e1a7c519414783aa075c073811f022e076c05f815112ae23e42e388ad01c2182c1db81d924da18940d287490e4e239c92b814713521e0c31a841b141d051e186923681cf076c0eb80bf02a2255c47c80e103aa182c1db80e7147249b4336866b14320344055826718d9039e08b81d7017e054447c88ad01c2181c2fc83b303aa0e940ec80e7028e26a41318153144604a40818cdf0e9a06420a3c1db03ae05444ab8a190156137c153876511ee056c2e388ad039615440a38879103a1fec45592c904f61a048d286290206353a073c117017e076c0eb815112ae137c3b288f90b8e22b40e58671146202b40a380e71352098c0a98a23146a040c2a2848281cf) (q (ReplayFast.packedGroup 6 0x842244c489082218641f7811310fe28ee1e08a071fd201c451c87810a2214643248a3b193e3fac7f683b90a0a0bb434e4a3ba086334482285050772340434e487f88220f0428d81f11fd228ec4fa849b245a159c2c484fd10fe3fb251dc611106e460c8e6921509fa19242b38fed146248b251cc3c11a3a28d251bc003146b20ec42e8700946718647d24a3180a20cfc9054a218a560e6a244c3ef0226122423883c107aa137c413882d00e2460c307899507ee265c28c849b14421924517cf95145303f47c04a21a45a2884511cf710b123e12510c0fd1f3227e47cb49578a36255c4ca4a079efe276607e8f928227281c4ec81128cab0f54413887d0caa232250fcad107c5276624489d8943b18647f449d98982276250cc4711a09285e110828f142b271c0694a0f841a08441888250940f362c08949b3800e08645a789b30085044e0898ee08fbf106411188c88c57183c8bf92a7105a221c8d7862b07a9199e3ef8666904b21548e3816f8f5a05660ac810e8227187c089808f104a3cfc089808f08e2209479086191ebe0f042088b9b104e20bc416887d0fca183c7748db30446281a047c00708da11ac0a284e701f221841d5816f011d044e08988251dc927ee2e8860e904b12242388825245a126c30f8edf1a3624f630c8ee6904b11c423385670c3e209476f86191dce2e6c41591cd09fa14644fc8eea904b187c76f83c10c323b9c7748eed127a2e6a089c61f0c323b6c0898edf0bf611ac23685d7028a001c412825f013e05bc047859f0b1d2096005882504263b9c10d8b7f1db9255e8f284fc904b0f040f087dd0fc646bc43e882d254e3b9c774841117361efe329862e8227186430f846d08d605140898824828b001c4fd8115813602641b0814482270764235846d0bae1864003861109ce03c43df860d013e1dc42bf85af01fe045409d811318a21aa437986d70eae09c41de48259db6175c1e0800b000e283c3df843b013e2094032825f0c1a084c2be81e1235e3ba44ab8eec942720e44fa4a0f8016001c07984e300c105d6005846702ea03324fdc00708da05bc04c48d1900e23424d3c0eb000e11b44fd89a6941b088c3c1c77f0f05282e32587bc9413146c1e08768936311c44d84a0795b2195632a862e940303ac0058007140128162098996940715d403a91d094030ed4195c32b00c505060a0805e8ccb199441449ff851e034a4fdc5b1013118ae315866693f318644fbc74d199a03924fac51b07f127ce260846b0912276630c828f0a0a49b433b49b384be035404d49b188160f9a399c51b0e6526a614782589343167c1de48dd8a3610444ca88dd106211c45c6499f89820b824ccc77b1b0521de1eb92bf13291ad620891af233221dc0f08b9b0cbe18ba33cc411043619e435986b4932b146c1fb4727a3061c9a0a2d27d012a0512047d27d011e05162d8846c828305040a2856300c5263e34c8724930b154c28749838e2e1b424bcc5f10bf614d24b7c097013616ec93e4969877a49c4303853492bf086c10c8dc492b7165430684ab08d52566309919c92af192495349558c964a624a2c47717550d76002802706b9250e916846b0baa16b42c744b7896e1652496c09715f6027a46dc1d703b6025a1aec35d06b6236c496493d8c924a62496c3ab06ba0d6c07c809692431e5c3f14909846e082a481c233077924066c184131b1d07960f286690fbf221c3ef48f9877e366a47bc705132d23d6308881291e7471427c48e9a54a0f62473c075077e1d24472c781107620bc22548e193320b0246fc41309bd2376236846b0ace126c27e91e507e51ee632587b8850b0bac142821091b7027c276809691ab002c24b82890a0a084412e88d386f60ef22cac4890b2923161bd837d19d5230e9168c3b142923061be821091731d3439148ad804a083a455c235041d229e2ed81c290f7042408389b087130e240e44879842621c6169820a90cf104c5f048638e7e1b42428cc57107f0a2420a481587b2152c8ed48138e9a1b42405c57508c51fa60f1821318fa0afa2dec5310b7a225a3eac4b919611f4e14482628f9f0efc3dcc0750f011ed63de87e504322d3c35992168f57146427947a58afa11b23c1c7e303c51dc62d585b308d91dae23b845c8ed31d2442e88948ecb0c9441f474980ea000a319c42d0c6618343a3c5d90ce51d162b3846c8cdb19b47714737895a122423547338ace479a398c8390e4f474c380c3f90dbf126c59346dd9a1e0f5a362d2bf07ed1b0e30986c18026475235bc219169e07fc359c25f0d651a8e36c839a83db0efc40981ed06611a7e8f184f88d3b0ee42cf8d350735173e2e782be8d37009c21884068d2714c4341c031080d1a0639f87128cf310448f888d307ad19b63258ee88cbb120c3de465b8a362cc2227c44f08a64742328c2d30a220ee231fc3bf0c9611dc954463d84ea47c231dc63b0c9a19247ac463b9eba192c7b646378ae6193419846299ea619247a746278f7a0b642f6d1ff0bd746ac2f4c789040517467b286491ec1173e16986d28b9b0b4c1dc45bd8ce21b5a2cfc27116b916761978577238d1656247860c8b27163c01c4571865e15dc6b04569972248b22aec3311026152e2b3854588e211b229ec4710816137a282c26b0502096217dc07305f513ce1e288d489bf0efc5c544dd80ea) (ReplayFast.packedGroup 6 0x33367868a1f20bd31f604781a7188718648434c1597aa023c1e0876f034e1ad410d8bdd9f62323c46a4bd5811e069c5e9c6191fb1069e1e081a697a3188430f904a97870b64513d1ff100e289a5d7c61f21652e9e192822095d306845744b8b80e23a1a5c4c62121a103562418aac811f03540478b758c423e8a5a3c61f225d2bee30f8f76811f2d1c0478afb01aa2adc03680d50c3e3f047f184111677120426f4ab79efa03f47c8408f811e035457d8b3b16ea39e407e8ab71d0d2a865508a84970f17940e24b7b89362eba5bcc6190c3e3aba57dcafb01aa2dde30f8fc096eb187c7564b738c32187c8964b718c32422a59dc6191d8d2c767728a1f1f652bee1e08afb168e2a84556800300da01ac3f78a49163a3b6450f8f88963b023c59d8b1c96cb12041308088968f03545a24ab38efe2aca5a2c6191fc12ade5508ab7150a395c50f8ea295f72bec30c8b4495f72a843f7808f1492077457d4b4581aa023c7634b3b8c4218440d7833f00a2162490283630e512c9e036800295f7288c73149998782266206ac61901a907ae00581ea9447002c57d40d58c4203520a2c5cd1f8d03560a28b2701aa2cec511446f84420a3c260846e9677298c1e086110c3e400c85980fd209601b43b991ef148a2a1c8bd91a90a22146485b8a27216a0b4c9154a6394c62ce616c8b378fde20145134a2381aa288c30f909f20062cac0358a450a321f4c85a4a2381aa288c035861f1657427c50f8f1a964f0354047861f1d1d292e240806d09bd051631080d51f4e03545938fa5082205142408b9b105e3dcc525806d09052c9e06a8621164d2ca615a926c964f023c7304b258a964a2a0f5c28904b207ac1064b1f8c42186474b4b1b81fa3e22548ce5d01fa397a52bc74d051227aa511c51b148927662408b9a81ab18644ec861f14460352514c06d0efd288e04783c10efe01b47368aa11cc919567da8a1f1dcd03563f1808f0782002c0038655150a3f0c7368fe900da1204130876f09be07845a787990816084c6ee80d5010d19563f1808f14521f8c047800b0caa39947e28a231f5919561e0860f011e2adc2088b1d0caa2a5476e46558016287c7238ee909020a2454886549453002c7da8e6d1fd2288e13081e104262dfa4ecc61f0c32295c236856708d6126c0478a9313b2288c72f8f8b1aaa3e52511c08f078203f45148a231eee39743078481163d295e238808f0016276452b8e5f1f163e541308b9b082220b44648a8504262dfc7c44a5788e203f458d8b1f011e2c7419f858914ae30ec24c4b1f905a298c5cd8f76963b0f04542860f163a19247748a1f1f6d2c767768a1f1f752c6e0478b1b0a3629140358a431cc92c6e7bb8e5d08222c1e03584de93b30f047f489d91f263dfc531860f0c922a8c7f64afb8512125c12c820d056209ca047c61f011d1f160b387c510092a862088839105a2a8257cc52105ba296237bc6f702512bde13a849b00d12bce16c8ac495d314840874add8122033a562c3c10bdb17b43de4ac3864a46aa560c58924592afe8e58a4883cb01c43c041138e5a0792047c62107de023c0894ab98822137a0d4c5050c321884005800711aa0a240ec81db0c0e06a450740d581aa018a55bc41100e21ccc26f883b018711c40618996956b186431090ce95671f8c4028ab2955b104441d882f1543265c3c78b9a811f18840478aa11f452a9632492c095432a8430c808f1fc2325c46a8f91153e3eca550c08f15412a8e2c4922d0c2228c62c48a309543186407e86211f463f047be8fe1192e3f8c46a8fb31492086c35a87e6953f2a5c542408f8c42023a54dc37115331d341a04a1f8016287a54bc3c122f92a562608221051e48b438f867a950f19243c0463d8efe2a122b6c21b03c5023e30f808f1f3a18f404783c101fa3f1451d861919021cdc28288d524da3eb410d8a870ada3f1c528c51905b62944100456da4da27dc3a6849b0cea09d414691f10d3a15b43f74a879f92192490b827504ba2e8c5348674950b086c3f187ef1507078435991f09503080c13a80508c7b023c31e86231eee023c31e86230782298c3078fc50c7a188c04786491f9209bc0d780fe8c7b187c31e4a79861e1b4a534cd110681294639887ee9493086c52448d5801623541448a3d84220c44106463d94a2023c1e08f771f3a3f1453187ef0c1e19247e480ff1902189451e80510c7a3eb2531c51b1072474c36f89f4947b1cdc282926d0016257446a8289147a12f41d080510eb627aa50bc00b0982285c91647278ffe1c9c4024a5596761ffa529c9f5021e02dc1014a51811e28ee30c861f1f852866075805e8e670f0468e448981d6025a0a2c995106e473428d86df12ae159c50c846c811f188451d873309120fbc08986191f4a1044235849b132e20d4917918308da159c52691e900e20f0490a873708d6126c051808f028a3e9c7d480d501e2192405d926d1f5609d4527c74d0ce928ee3998619091211ac24d83ef02260f0452780710ee6460c4cb84111475293e244846b08da0f0424d86190e66281c20889971076000c00088391062159c8f3860f0a32288c07e8f951f2e1ad451e821b1f11288e7c0864914451cce244846b09361ccc2364a4d9ee6292e07e8f8694930b641004a45878228da521c411148333fc4ca4a3d80162354144887f85ca)))) (q (q (ReplayFast.packedGroup 6 0xefc3ea8c3f0c7a31da821c32505852a8e55181dd17b92a8e1e68fa1208607ac00583bf0c323f6431e8aa31dc648f6263828f103604840694aa39a6a3be2094c26d16b90176107805d025123560058d150fa907ae31081eb011e235455190baa46b0b6458241eb91aa2a8c5c48aa311aa18840f583bf246a48e63258626a46f0b6440152338832137a595c27505a633aa0f5cb2b03d62a8c9198101246e3cc469acd9f1a6948de55191070c9611dc6c7923283d748cc0f588d51546345441f5235801634543ea90c496572a8c46a8b2b0c424292595caa311aa48cc0f58ab50c4a2caa919caa3011e43cc551808f11aa07ac85d523188ee192c58e522b88ee2c72914c0751289489e00587d5244b12e4000922ca44331ec3ea41a9811e06a47d744c58c962eaa259c4c509661832906c52d098a10228f2c64b128928062ac8a0091ab235455187e716892c76416884911af235c1ea48d595463ecc8f288d5241a2a8c58e520d95463f8c905c64b08ee363a46acaa311a947968f28aa3011e002c87e90f31a561f528f2c61903ba2a8c46a8b2b9a9e2caa46ac1dd011e358c46a51e38b5e16323e2c7c505850d161a28062a3a307140654aa38c422a8c50e91d11f4d2d862968b60a3a347442238aa3079a1f9c511ca231f6d47862c4846c9507086c54151df8d6607828e8d1d115463f6a8e8d1d11546002c65287d4a3ab1f9c8a951d19546023c7e851c580da39528d2c25f04ea46fa8d1c7ef040146261df848100d647828c0c78900d145f60058cb0a2f30f346ab50bd98ea320a843c0eb0131421625b85830afa256a821ca231f6118f6038863c9e1b01c426f4e8b877e478214ac4c7052a2c04067805b08091fd62ba87f4954718845514e8582ce39e608482c29bf31f0c0b34da18aea0e9a551cda1077e2a8c325862708ee111c080800b1b1e37e45c68e791a6a3c1a5c6c80b09bb1374420840b171939e61e68a229bf30f345118d9f1db936861df8aa30c96189c22383cd011e288c7d74d9f8016088414784c702e6034a6cdc6191f9d363e0058d8580e62eaa3b2c76504b112de91684b708d910be293842f080d35860d0924323b52a8e3108aa28ad326442b44cb1897626446584d57801612e43ea846b0c02182c0eb81db1102126257bccb115ee10525f9c51d09e5288e00388d517e6288a6aad22d172211aa6a8c15b09f9353e00588d509720edc344895c9a6b002c263822110360a3c069837f1aad33be30c91429883186485e45eb85b217aa0d4c8d51446182c0d44aa398822a8c7d08c8f0fce23547d84aa39546023c0058ce19f3e337e63b87d49547040455180fe957f1af41ea825f0c5a07823f3c21b05b229243f387ed235e46a40f086458c8a0b0a551c3bf15462afc2c48c8300022a1c6574c8380161f5255fc7871547023c64383bf154623547ea8faf0c922afa620cbd3178b18646204b9188ce2f6c5c88bc498ff09843cd4c7d9a02344436b4c41811e002c7e78c9f0fa915a65e684bb17b615a45e24b7780ea15d432591a2901701d44054931926233ba5aac07509461ccc5aa45098a36142222bc45709f92cae6bb88d521f92c6e16c8afb8efe2cda579c67b0d330ad4620408f8c3e023a32ac33b04b9023e310808e834f1a6447a408f811e19540d390ae8a130f04307883923a627d427e84570f01069e0478655034e18845d741a78c3e338428481a7011e1954310900301fa412a284c61f0a36337c3258af3011e19541e0860f107222343108b2a811f19540478d348943097c19288ec893b2c6c7ba408f8c3e195463e8b7715f6023c7df8f8b00ea15d432583c10c1e270c8dc833123a61274250847b112a144c284924f190631fc40f4afb81fa2bea63ecc7d0caa34d630f8fc49a43052c07f4d0f88aa13f2682c32514d533fe8de8a4899f329541614cef8a3622520f8c14b03e131f663e8ce10c9607741e087bd23fe292430f8655190223547d64ce18c3e337e32a808f1f7d3336087815d0585235646a8a2298fb195451d4c438c42431260ac6210c32414a5eec6211f412f5684280fd206d2c1e7458df90f163c4a54fc4111329239e3108fa68cab19547f18655153e2c1c2088bd511ce28ba472c3c1000623925eac4110a36255c525845b16612c1e32a8a1c953f023c7ed4a4b878246244ca46b59f1e03f47bd46558caa1ad40d3c075034d290e1e08cf88d6b188430c86b51486104432a808f149639a235ac6190d69287e36c88f48d6b1ad40478fd68d6b290c35a86548d731ae48d346b58822023c7d08c8f0d6a19247ef850511aa3ec454f8a850cda20e411083f7179e0cec288869d1fb91ad604783c10c1e4a9c54b86b51dc6086c50f8fb09487023c7ec46558c421952519c6491fbd195632a8a3314852b160378ab89487023c7d0864b078239840378780946719545198a4319a2290c63e806f0c323a22521c08f1d0a310c24082610822232410d8b07199928ce5198cd117aa01bc30c8e6c946703f40478fd71ef639a430c848114863f6232ac6551466023c7d08a4d16ea192c32d4a339466195632a8ac519a2023c7c74ac58c323e4a32acc150caa33440478fd719a2104407e808f1ef62b144ca883915092b16668808f17b919560478bd30c96195456282d90c32281a32ac08f17a61864039865499a30f04325847719f1) (q (ReplayFast.packedGroup 6 0x1a340a584b908bb002c62041999b1e06640d4800f077e2f5422e856b0366192493b853d1fbd06ce28e82db23821ef430791b30e5e1e043d991ff23a622cc1648b63167a13f435f85c701621c1c0d9445d9b1e2f5416d845d0a7a1ad222ec19903520efc325847708ba18fc3de860f236613d48ff882d11660f5435e840b04021b64109821b0c86281a5eac1a9001e185c3468df917aa14f47d84bd58352003c30b868d1b1e2f5408086b1131548ae27e87070d7d2c961df8b2509bd37e66c78bd50ad714740cc800b077e192c22e8df90ad6183c915807324b9262e005883f13160a925eacd8f0d62127469a8bd50d6a002c3ea84b9074a17e43ad839497ab002c1df864b1bf2183c915807317a949763de88070f660b74612872f021e0b240d9525981fa3e62475c8eb1fb91bde28886f69b1f495492b92550c9611dc6c78bc51dd5495e29e8fdca4ab06a48ecc00f0fb137e62b9845d88ee192c22e48478aee0cbc420c071034237e48f7445d8016476424d845d1082211c8cc91cd07aa2ec427e51d980161014204840b0a224762089c2c502251a7e59e851d0d3d2bee0388afaa4532d8c59e80b10005337e7cb80fd1f052bc636c8af0931b1ebc08741998332263466f4d6d9896300c727498da2f20662234c30120cd0e9e2fe85f509d2163c234422f81fa26320ccc199074e35b4925822f2451263663a883e845f001c00581a9031e11dc117883f1a9e2f145f28c9f131a48ca914c4770c96266c0059228a4a701bc7405229a4523eea927c51d11e63092925cfb1191e20fa0c7cadb031d491617a89eb0d92185a26ec07300de393a116c4770c96002c26e822c9adb0e9c00383cd1f3620fc14483b70c02182c1d681d703b609642488d6ca47f312441f52398d16489a475c00b19561f523a5c74b036a0f7c4754bd59e0603f478b43a797aa45e41d352278dc61aaa331c4b90faa102430b89430bf2181c3314d5784ea485a1d3cbd50332002c913923f0d6a192c23b83a701fa48e49148f98874f489c91f819917aa1ad423b864b03f206a41df92390016001c1d385731aad48fe5ea819900162d1491c8a33077e06a491c800f1fbe0cbc8e087d91fb948e600788b0a45315cc1d3522797aa489c3259206a44f481c324899b1fbd488600783009b4309bc0fb4d41a3fe17a25eaccdf17a931064a1840897ab06645ea8fa10c9611dc526800b1b412f561df92391f4127ce32585ec91ab1b8c367422d88ee202a0ccc53d033227cc11644158c964882116cbd50c9611dc6c78bc5188106660cc822d082a14f600584b9244e101429e846a882b06a40058007245223546a0864b0202002c07f814b045e105291ec511103548a60d483bf240e192c6bb8c03178a2ce475f87671ea9481e0d492289a83002c8ae864b08ee2eac0398bc51ebd0bfe35582ff0d4d2f2e35586a70e72143a46ad15d1aee35f487e422d80162354862864b08ee2eac0398bc51e41063e5e58d41045a063c10781f505520e0c90383bca453001c1df8ce6a443002c91450bd898e47e2117c22f16fd235e23b807511ad1a5e34b82009afb2f2411781f51afa07ca77fc2d91549367e0058c770faa3e826c2c00b054a0a241698ac304b9339e8e58ce699bf002c66f4d578f7a47fc7dd8ce71f0906661e681991aae23520ccc1990c92192c8b1899b2189353e601826f11b5310678780fd1df5280606382c2882b002c83090fd1b3e11dc6c28f308333310450086250352003c005819908021a24152828912ba185c4f5841504ba130c364838719ea0cfc3ad4d35801617ae5688287082906660d4800f077e185c5e285eb21fa066479845eb83520efc34585ea978b2f1469a45eb8f7a47fc0038a5b0bd603f48474ce785b21cbc5f382008bd7001c2f58a5b207d2806620800b077e4314828847701fa4a9c307919910922ef41ea8e0508161014203849b03a24a3c0378f211d2a28041da4c8385b62cda620c9f300160f343ea8d571a29288e3de91ff14b527ce00789f30c92192c8b188b12189017602e82631446225c2f28ce693e7052c07f800b077e4a9c3de919913e62f1468e8f5493df192c23b807513dd22ae39688aa94b7470416d83250e5e09743c6c2c504ea1e340fa49f388ee01d41ea8a5b03a122ae16286ac8c7b097c12a430d861a14da0f5c2d9232906a604788ab1fa2023c4558d9b079a188404781eb115631047e58f9f01fa3e3400583bf035218f477089f3128f13041478947019d310604781eb11563f3407e87f51f1907ae04781eb11563de25c6d02f01fa41ea551c6211881288e44b805d0192098a455c8ab144603f47ca8a23115603f40f5800b171a1ad45e28aa31db12e3651188ab01fa42f2511c1eb115628bc0f588ab0016288c35a8d351dae2a8e03991e4944707ac6388c8291cf188480648ab954601d4223800b1156239c5a28a1d03ba0f341df8b8d178a288c7744bc5801648f25c6c1eb143a07741e683bf171a288e31e8a22971b34d477f4b458c9611dc5c648e7801647947f148ab9546002c473864b08ee36845ba42e385c622aa551caa3178a2d1455183cd1aae18940058d4f244118ae1df848104c218aa02ec2ef0a6201743494b45954648fc5a292438016490625c922d080a102423585670816144423891d989fa47641ea523f95460f346ab917d0016) (ReplayFast.packedGroup 6 0x22dc10989950d7a102c61ac6d90c852f7e117876d1fa92ac616c8bde945f0b1415e869691e7146447991b485230bac148821090cb15cc5584761a21a1204752433d82020cf2386c75f0ec21c323b6c86502ca06a400783bf0eda28bc32487d919be1464307883923a613f42b385730d6a30d4916476d90ca0efc08092550eda481c19ec00b1b3e0a94144825d041a0ce419e476da4aa21941df876ca40f146c7dc8fb705ba192430792152356474c457922a8edb1db431351df8f6647fc9144d85881626523b6c64d05b2146c513883b10ba27d438484fd09361db47ee4c9b90ba1c22432c22f02ca2194444cf8d01fa3de2432c22f10ca3ebc4448add8c923f42558cab111c522261df8d8490cb08bc16c8fd10f7719241df85ec8e13147427e87090e064b1416141f18a3213e20b2c1f10f7621940b28fba90cb05940d4886502ca06a4007886d166e0b6c3ec8ff290cb3eac6578c031ce51eee3dd81651f7605941df88891fbe01d43bf886493670f3c1f8845e911305940058865152e21b47768e73051e130412c8add08d521960078b37150a219240ac82f10ba2052432c2db101b3fb41808ff28faf0b6443247bb82ca08bc7ea46ed829634741a5d1791ea505960b281f18296367a0b2c165240e0cbc2bb814b0352003c00583bf03e219347d887d91f72146427e885d0e663b741478221142e13045d18c9b068107c63dd91df1f7105969038577065e475c0d481650c9226ca0b2c6ed240e07c40b242cba59206d20b2c32f0aee0efc3c08331236646ac0f2806d0a061f0c8d491cd119a0b5416b82c123f61c4444485170696059416581b50fae2032376d2070aee0cbc8eb86ed0c9206a44d9c00f134f1f647f746eda40e15dc19791d7029606a41df8781066246cc30792150f7a07943e7806d09fe46a44668797105a45ec3f288ab05821c4434582c50e5a3f7477586a915063fac37680ff195639c44d389b31bc12c9e1df8b26934f002c07589a70b2a12fc0df80cc9367104c5db84711365477e34591df0661482e34586e30d49481e0a58d9f045e06a400783bf065e3f447d786492382480e3ec8fd29b3f002c24b828904ba367c10851df89fe46cc455d1a9119a0b044558710a2fb40cc4208f50a2f30a1c5d1917887d70fac5808d01067929ee16e8a7aa2f305a41f58d9f86f60d026a8c3a506811d1e23387470b1d350616e851d045934d62bb9148995b1934654cd5f07c63d22607d17b235e2a0a22ec45d0efd2ee6199825a96c7084c90c47438aea1d0a15bc2b701f12bee2ba885d10962ee43a14acd89e21112475c25f0ecb1d9412d48758c9a1ef2436c3bf145108be0cc822f1fc517a62f48fb290cb06a41df800710ca47ba2f4cc97107d171e2f491b488e711cc8da832504b6097412f827503c2480c60744738ffe1ff48bd91af23be303a22ec51d08b908be11783bf11d62b3428e8473170a2ce422ec7b123a61172239c8eb045e11cc566851d05b60efc0d98b3923a613f42e387030e121afc96191b48b8f23ac239822f159a0efc0d98b390efe14748e984fd08b6066427c85030f622d8c2e3857b10ea21b2566c2db077e2b346548afb178a490c7714ca983520efc005847515f62f1400792771dd92b360d483bf001e49dc3368acd24861ad2566c2db0c9a2afe8e08d410f79296e038832f246d23ae117925511d606a41df8acd0c4e193492b48eb83520efc007800b19be49dc7f988eb08eb193423a4473845e11cc92a8a5b157e147416c81a9001e2cdc8e984fd24ee3eac2b98d9e957f49542398fa894b70efc5268fa905b6296c7d0917d15f63b6a52dca4d03520efc007800b08ea193493b8faa8a7b22bc8d79199157d08be00781a9077e08bc5e292771f7614f47d8864d14b63b725c2c51d05ba47bc94587af2352043c0ae8c24959b288c7f9498b85ba14742ce422fa4aa08bc0a581a9107e0a2424b83a504ba288c1a0422f845e262a52dc0731aa1288e00792768cdb49647c24473a2f211cc0cc8fda88e711cc336925503320efc5118b3923a63fbc28e84fd08b61dfa336ca2308e649540cc8a2f03323fbc16d83bf178a2bec3364a2383323edc652883e90cb46a45c289be88e72194903847290cb2b340cc8fb6903b11e47534473a4aa2b3423944758c1e474c69a4473833206a41df83ef000e11cc7ee8a231f6111ce1df81a924161ef48ff860f23a6212400380750aea202c44a89c3066211d423985c90a023edc52d852510ca32b4654881ca4171ef48ff800719be296c24e4acda4aa2b34080898a9947002c0038ca29a6b22542ba80751a692b360cc83bf145e2b347ed456b8d1615aa742d0c50c9a43526fcc07500e23d52566c0751599363e3e091a91d092b362ba8acc9aa315cc566c00b00064a2c4258acc9a6b14440d184088b6f16dc2874c41874a18041d685938682164a02ec00b01fa01725eac5752205199e33381e0943347fc3f28a8291af192c417884b11ad263616c82dd221115ae37192270d4e16d428744158016001c50c4199833215ac20a8199077e192c9058ee51a6a189c7d94415833210542b5c53d1fad10560cc8415156d11766a88b62845b01c40d0898d23dd06660cc814b1b1e06a400783bf045a15ac16d8aa50c2e2f54346845d09762bec7764bd58d1a3f7a2b5c199045a06a400786172496))) (q (ReplayFast.packedGroup 6 0x57a107c2d90ffe1acc8bd8a4902bf3adc4e48e2682bb12e420441598032353a08fd0cb0b9e428a063c0c7077e0d2c498876d1fba031c1df834b0eda057428d814b15ea45e44d082d30f12047c0388f6f07e6372208fc3bf25162c942bb84131c89031e51283bf069624c40ae811f0c321a2c063841310ee13fc905922706be083c0ac8c8f1dc62164423923b0e9d05660ae861906960efc512811f018e104c43b84ff24161a2c913835f041e24c40ac870f1e3d056630c815d06960efc512811f018e104c43b84ff0d16489c162851b07de0f34559815902bd1d3e498870f1eb9083e580802b15a20a4411b8902818f1b8c34586191262146c60080c71c6a48ec0068a411b8201c4116899905a613fc368820f0e9e08cc8e740c7908e16740638dc0915b1d341ca411f82ba08e408f470f80e2292a1f9c41307e647ea0aec15d077e0d2c336876d1f7119b61df815a82b31b8c34586190f661f9440381e302b2084c16981170c861b4c27785550879057e41d899482bb1a2c30c80df077e0d2c0ad89311f61056e28d82d902ba19b40af815b19f1057616c851b23de4a2c0ae923687e72154429918323320fcc331c78f07a905660ac82c289af18746be434b89ae147416e859d077e08b4387834b00660f240a581010bd6186493b87690cc63d7226bc4d70e1e0d2c01983c9077e17ac30c9277115a36944238ff29b4b3d6c23a8f6e915b00cc1df8eeb108e369457b45eb806617aa3c4c23911590d2e387814b077e1e2428e82dd045a16741a5876922923d2452dc02b14810d2e1e5826706951e2638784d702020efc30c878902960f2c93b915b22f215dc197917c8e1f135c52d870e954b1eb442a84fc94b70f2430c83bf24ee296c28e82dd0b3a08b42e78f391962440c2ba8ba714f5296e30c83c924ee0efc52d91170aee0cbc4208f37005a32c423a910094b718641e4927702ca296c5529189228b0f241df923724aa01d40388ec321963d6c00c91a0954b0efc5528219228a45ac03a89bea28b0efc197923700ea3f72552caa51c8a45ac34d85110ed12a9616c832f0b3a48dc28880750d3638ca52dc2d90c320f2493b83bf19622684288869b14b62a948a29189865e3fca8a2c3bf246e49540388c671e4e300c72d4aa58d660b0c192832f04b63dbc12f87fd80e21fca359c2190ffe1ff48bd91af03fa1acc5a74a5b9c8a296c6e449a18b3a08b47b7470f89ae0efc387851d05ba16742e782dd02020bdc29c851d123a099c87d470f89ae43e438788d1877e1e268a3874910962ddc8ab470f8796099c16c83bf22b62a948ab45cf88ba1fbc4028571967a1e2461244d78ae21a3c26b86e30c3201d41df85ce8ddb0efc03a91948ae3491c2b845cf940613fc91382c52402173c3b4457189ae01d42ba870f0dc61a2c30c83bf0ae213fc91382c50ed21dfc2e7c511100a173a2b8c6190ae2476c376885c8e1f0efc30c868b0aea01d450184ff244e0b1491a90fb065e193446844d78e1e268426b41f5848200540fa49a18c320f2491d44d78e1e2bd43128cef0e1e2bd46af84d721721e34878923b10b300240068d7c8f1b0b6491d80092486495443683250fde201412e878d057d135e3878af51abe1a3c1df923b001a135c42c92591e9201c468e876f23de217441791af2352268427f9227058a1fa24d0c6e31abe48ec006885924b23d2434783d709f245142058511231204b432186d31d6a0ae417589a0a4b32c041438291161d135e3878af5077e43c416c84d71e9208b4656c511165f1b8c1cd44d78e1e2bd46af81010dc61a3c3a6839b051e088433d86d112f2135c12c833b165e190a57ac3cb04cd1c3e30c870f144a4524500c3c90fb1218e57a88528e1f186492b868b060e28022b8c6e30d160cbc2bb8da30ae2215c42e82c5243e201c0d882c30e5a0b4c431870e94031a2c0a5827b065e15dc6af9259140213fc468861707c60f446568d618342242a500c32f1b46358442e8f49100e280292cc6e30d160cbc08090f105b216741618511100a1b4c36791d30eae368c17884ff061e489a92bc3cb0fb149561df806d246d3586197857700e23582923c3c906012346345922724160b1439682c111a21c42658c02d196106c634581b091e70b6c47940c39072030a3cec4390f390aee15d80cea487353c75a522ba4763f72914c00f04cd486641b883b23522f8e8ff8be288a714642294d9fa45a1c6c3394ca389da34a25efd23b1f5129560af84fc94832b4414381691602096419d82371619289e28c82db08b3289c51a44558a36115422c845b1525115637f8455251528be1338fd891e7289c41d416582ca06a45114825848a0c8a3ebc3bf0ed905763d7815d021d1db628d82dd170a19b40af815b14aa3092336c51b104a13f20b7c16f10a90cf61108ee082cb05943b6833d0cd9114e47984f910aa21748bd8807145e302a09cd24702710cf63b6833d1f562f7c28d87d71f76114c080876d0352003c7f6830119451f5e3b6833d1f562f7c28d81a9000e0efc16c87d719ce2cdc41c91d313ea13f424d84590ace48b47ef433d8eda367c7dd81a9001e1f6419e445388222cc45258a4112ae11c4229856708da3f7a6cfcbdf0a361db416c92071b3e3fb2903c4110436089a6cfc76d0352003c30b868b1fe62f7c16c851b03522cdc51384731072) (q (ReplayFast.packedGroup 6 0x13f48e38855064a1eb412d810f1b9e0e4c2e7c19f02f506ce0d9853c8ad30f2c1808fd283670efc0268fcf05b215a41e58ee10602099c7ea8fd30366477c64d45698796008471383010c5238aa29ec165018d0e1e25b857f12b5016640a8d93117a1ecc40384d5021a0afc1828058818f0f2c008404d864e01341df80c708222a7c41d87d7070e255c2ba8d1d1dc605bc7ee4387809a146c063841112ae2a7c41b87af2352333416c8575064e3ec2063c327009a031c1df89311fb10c9e02688dd064e0efc026876d0a36031c1c38a3907963da423ac93d0fb10e1e0b78fea864f013446e804d018e19b47da4281879246820afc67b023f34e433a410b85020ef2026c15f0216013408f8033018e040415cc289054a083418882f5070e27aa148d1e30e4907a615c8688809b047c01980c714ae0594080814b018e047c1df83270e8e0c94026803308ea07a468e88d71fe107a65a28f6c809b00cc1e4920d050e2c04148801104aa071415881e915ce01345074327823e0efc193853d018e00cc0808289054a08343a989ea8a7b052c8bc853d00e2211c5c2916a8a7b3d6c4c58f5c864f047c01980c714ae0efc19388471fbd0fae4a489ea864f047c428814b22f1047e1df811f00ea0c9c29e83eb1a3a2e144258b7722250fae08f832707d614f61df85cf0e92212c5bb8fee864f0efc08f8747065e0c94063832707d634744258b770a7a44521f5c7890fea3cd2193c3bf0e8e0c9403a825d034f09d40f5411f834e0efc08f8071170a0fac880411f9f62069c1e480c702ca0efc2e791651eb600b40088327064a097412d827504be07ac8df806d023e0064761432785b233fc8a241a7877e0c9c42383c9018e0fac881868f0c2e069c192853d8d1e052c3a6872b0e4a16bc2c685f5098627da0d3c3bf108e069c88143eb877e01c458d4327864e0c941108ee2864f0f24193868f0c2e05941f5853d1e5e0b6492a82c31caa1ffc4ac917b1732370229ec3c9029604040b2802d241a0044458828f04ba2e8c12c833b132647421f5c0c71fb10c9e7ef83bf064e3cbc77f8f58864f3ec416c923d0b39042e1df83270ad20c9c085815f077e451c28e82dd045a32a2193c10b02be0efc1938075170a2342193d0f10b9e451a085c0c7077e0fac68e88471096042c1938b7706124562193c15f077e0fac4239149018e042c184c289115a1d3433a84e502732e84936410b877e0fac038877322f61eb40d0815f018e14f43a38a03064e14043768fcf1f5e0b6491a810b173226fc18481388ddb0fac1df80c702be01c429e8d1d10962ddc3b9917b22a6292487b453d963643c21f5c3eb02be0efc29e85699a0a1d1a29ec16f1e910fae0af853d07d615a41df8747064a01d412e82750fea07ac87b4569a17243c4310878c87d714f40af83bf0ad20fac3a3832f1ea515a66af9149217243c4197862124aa300c75a453d82be0efc2b486ed00ea14f43c4c3bf174e1d1e2ba80750ed2467c6c791ee8ddb1f9c878456982be031c1df914321ea01d416c9237064a097413a86ec8a7b3cb410d89be87d72e9c1df8075246e3eba0afc15f0a7a0fac1df856900e22e141df8cab10b115a6658878887d714f41df83eb00e22e147e943eb8a7a057c08083eb1dc114f60af8747077e14f42b483cb10b21f643108c7690b300cc57b4569879614f42b487d90c4248fa29ec5690a7a01c43c4cc3f107d1d567cf80151bad1d3e1378b9c8e8f0efc0af87470e9e211c1e58f9f11623f523a7c16f079634b478e474782be05bc063814b0e8e01c40368e530512125c39b850504ba49b433a8d1115311d1e0af853d877e1dbc8f791af235212ee144825d04b20c9412f820f858621e40f0416f80560a1c568887f24b1057e107815f0e8e05bc65884bb00e201b478c86211ad905be08082f7018e05940ee816f097601c40368c4b1e663cdc727851d05ba167479c90850a7a25646dd824b0832088c569855515a914f616e851d0b3a25c479c44bb877e2e147dc416f897648b42b3853d1f72147416e8a7b02de13f229ec4bb245a159c5e68471018e0efc3a78fb90a3a0b7453d84fd064a2154429853d04b51d3e5c2910e8e8f057c10783bf21f2147416e822d1e5a18a611084c1064a48b42b38a7a82bf083c0638165077e173c0af83bf0b9e0b64658862916361d94038806d1e4e09bc72d4629877e173c16c80c702ca18a458d876500e2097c1f98f688c530b64314806d163518a61e5802d179a00443b2809304be3b3c1f9c21b1ab1057e1df82d916361d94038806d1ea23aec0af826f2181083e10780c70e8e052c1f9420f841e495c3148621214118a616c92570c22083c1df8b1b0eca01c40368629152a3c741378e528c531d940a58629065e16748fe851104ea09745d18c7d068118a6861826f1d79083e1078629018e1d1e25c870f8e9a11ac322c0e50cf613ac66346298c523eba0d3c74d00e247bc8d4861110820b0c2b382d3034e1c8a314c0c702ca0efc16c8629163601c47a68a4904361fb46ac91a90c8918a658d806d02bd083e107814b018e0fce25c922d08d616b43a3858f09d61d5466b420f818e0efc10790fb108e3cb41a5c28f0982096433b846b056a2ffa107c0c702ca0efc16c8b1b0bda01c4036862902bf0b641e5820f05860c9412d825d04be09d46ac91bf0432) (ReplayFast.packedGroup 6 0x2c644ba80ad14ed0c2e0ed81d5098e0c2a40ccd271a5615d4672477783b6075c40c419183b607543bb819095a717e40ea81d70c0205f40bd833f0b152a1e1e283c31aed08261d983b7041129961d983ad076e0e946098c591aee0f0c3cd4a1187820f0c6af479f875a0edc3cf405980b206ce0b28c9683170efc0ed81d503b201c40d08f0d0efe1f8c0f08be5007e00f44a5405994ca0f2c1e6860b0c0234a412f847103aa075c02c81b3007205f412981db03aa062c00280130196195c0e58c7683170f340088a11031506ce02c825f08e200040d981cb877e076c0ec84df0ede102c8d78ad700cd06ce1e6860b0c0234a463b4059879a182c3008d29075a0edc02c82728127312c3cd8c2680b329940e5846700020f2c1e6860b0c0234a412f84710126004454383ef006600c40d98bf117d2016460241b387960044018803307de0efc5699191169e06cc6954ad39a0632d402c8d1495670efc0ed81d503b2137c3b791af169e07846258cb9007a00fc0d0894a950f2a1c000825f17ca2acc1df87f29567237c6864a87879600440008567150e2ff45f8802f17d2301454dc51b0f112a1e0008a9b0b12137c00083bf082635ac5438d7295370004559828915352ace46f8d2295370eb41d2825d153619ea532c3cd12ef182c3008490839707540eb803902fa094c1e6860b0c0234a412f8471079648b424d89770126072c25c8a111565072e23881d503ae05f41e58011245a12e40e548c9989632e46728d2b1a8234da0e5c0390766182c1db83a5142249b412888c9005e19d410581cb14ca22e417a4a65875a354245cc68f117128461d683a504ce0d024bbc3cd0c16180469483ad076e09ca464c3b70766091c30583cd0c0e10f40ea81d714e225dc56888c914ca2844571815119c525de68b89771a5d2b46111821f1a052ace6048d1b17f9258662c89610f363012552c47109bd2a661e6860703b6182c0ec800b02ca018402f8d8d0482066421d4a71a41230242098d669497159c19280389223474c424800b1221039e32680e6948300c45e341f58c3a07d20a1c55f028528e61058211004a0942518c025006610fa0e1c3850256070a501c029025521ae0118124903f207c83c8d352281207e40f91510af241ea40fc5750ae6420a2bdc81f10d615ea482c9050021066e1b0808d140617f40cd4a03811a1b2a0b1c57502c527de10682f0847709a411d81f293d70ce412e49a18ece468a469c30f11a526661e2877e931739e43c442e9915e45ec8c1851905b62c2c5e7429385260ba24adcbc5002108ce14182330415042e146810a927b24f44aac9550aea15dc8954955a26615e4891493da0ee41bc2b9906c9263240c82c90510ae6413a481d2490af215dc86248d1974219d245ec01d1af122ee45d910b20c215e487e48bb917615dc2b9905e91772f54834487f90fe09ea456c0310fa922a628e8aa5021d21fe2c785ad08d521e6159808d04e521de0658b87019d21661a18303102d1d46261875090a3026427380c110c1205620b87ea8fcf16ac2a985d50c191f5e037847908c5159637885650256049c1c282f28e1715cc326870a8ecb498c1f4855317ad1c264aa889a8dc32bac1ea46bd891a0fa2336c39302f500d601a88dd077e2c6c02c82d902020f343b2826f0d7a11641478221098248b423589c70b5a328c068462994622b0202cc059006a0b643b2825f07e63e7a02cc2d9097248b4235856708e219b459b403594c60b6401a876504de0efc58d86e100b218a422c405980b21b861e680350d7b12e416c8765166e48b4235826f23a6159c2d684fd0b8b126428884e908051166770806b1ccd016601a81dd07962a8c901403585b200d428d8458806b016401a800505b20c9c1df85c5209a1d9458d846f1e3a01ac2f68e91012642fc8f08649218517163ea84b9245a000458d4059806a0b643b2825f147e0b1c29e83bf0bda0c9c22387d70a3a01645e185030a02217445b84fd0e121afc35e85c50dc215ec43588ba8faf1f5c2b4c5691f9d1f5e0029240806b07e45318034874f138c1d3478d87821dfa3a4c3c30e911e261e2928a8edb0f043f54747879648ea0c7c025031d0d76016835c8847189421141b18c3206c2171c02305c51bb630c920a876b00841da46b3802e22a21f1ca8d07c5173e00980eb0042018a0d9d22d08d6159c23886b2806b173c0d98037006a0594063802d097248b42b382d9079601341df8edb0bda1bb45608747096e1d4e86d864921ad1d1e28e91df19251bb660a905524ee192482c44b786023ea21c3c3870b0a12da01ac04d0202059482680c7006a13041478221245a11ac33b8ba304b205dc15a827301220342336c82d23a60f5433684fc8d670efc94584df0cdb144420584028b9f06cc16c853d84321acc161832504ba096c13a825f14e207f20d9c53d03663ebc0138dd283670b6429e804d02ca0efc0d9866d004e00b46f68e0717de36e425c922d08d6159c2c286850806144427e928b238e215403583250f5a36bc12d810f012a173a342c42d0d0919b60d983cb02ca0efc700918d1e3a0b641e58aa324ee1f6486190c123be326c2f641b38a7a06cc0138ddd009a19b4288851d097248b4235840308e216b42058429085a137c00086850c66161406f868b1bf519b616c804d02ca12e4916846b0ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c4d1808519aa32f43058601198a124423b8ade807b203c03c868f08ba0e640ed81d515ce0ecc1db82f9082600f45918d1f1a62091c68482190885203e00689048887104c3478b23010a0ecc1d683b7074a25a46a3851b088500f61cc845d05f2076c0ea8ae7010a181c2fc83b3076e093c01e85350886146c4eb444383b607644b6803b138100f604286070bf200f401f853503b607540ec894b010a0ecc1d2895302120bc44a6443d8c160edc147874d24da19d217cc0790d1e053404286070bf20be429a89b485f3076c0ea8ae7010a0ecc1d282f0829b181c3058443164610f203cc45d03b6075457380850c0e17e429d80790fde20140a682f90bef0b6416e8d3685f32e9c161414d83b60754573808519b632e42e381db03aa2b9c407407983b60754573839910720be447d83f907ee126c066800b101e0f041d981db03aa075c1db81d912ce17dc01d803d13762704123877f1102000403c814d0d8e308a47dc80f0a420b6469b480f810a336c16d8cb885f320e40ed81d515ce0ecc1d2808505f2203c0ed81d912fe274401d83f6901f02145158ad5199115c60428cb30a4233f222ec39903b60754573808507660e946918cc105e215c401c8325067e33b44078d6f184a20146b183c508b9203e0428cc11a460b64347880f11f6462a407c0851982348c16c81db03ae01d40368d5f185a0f2c0508301135e203a47dcd2307660edc900890d1a7d15c60428cc103b607545738d2307320b641d983a505e20edc00085710fde480469f88fb1ade1a3c486cb23049e359c10f890d0efd23ee1cc85710fde474c2b38085198232ec6b1457191f600040428cc103b607545738d2305b22e646b383011ade15c4402877f078a358a47dc3cb001e2b4c47d4399810a2fa40ea81db15ce2fc41d983a505e20b641858bfd051e0974068832509360e640428be90a2214841dc8c10920b076c0ea874091f717e430083cb0b19231e32481e4917f08640f1486f800a498a41ec1db03ae004c04c4835906a2b4469748358432087c68b40ad83b607540564831815602bc55748198c0e182c1f7843d10dd203e30383b30c160edc221824f241d1dd653b8d268dfb22fc3ff46f78782128c04046c783aa075c0be46718782231a1ccc2c30eea1ffa102c7890efe159c4029043007104ce28887888177159c01c4085840a0fbc30385f903aa076404280fd0176021407e81d503ae05ec19f81d503ae021407e813302fa159c0bd8325004600a40068005143608141f785f90c1618041db858b06021b1c30f8621135e49b437b83990cee11ac12988db09310e660ed81d7075a0edc1cc867101321bf237bc3b70c1649b41028cd70cea126c13a8997106e20ec8d491ff0dee34ac68a8c050e3308640ff46f783aa076437b91e68d8f00343ec4133810a286c34580fd040a0fbc09980df15a504ce07e86070766076c30583b703b2184c30f86210c3210ec0994227a47626220a8c61f078e1f62042c085078e2782042c989040a0fbc30385f903aa076441e80850177203c4dc4085931208143638151000a00340178029004648ec4c483ef0c160edc9368227076e182c936862107de26bc303843b0782076c0eb83ad13f21d3433a849b04ea265c4188835107646bc91791ff1032026423682730cae096c38c8085017623ec5f78c0915062fc247dc0d71a3a308a40cc1d70c1618041db8499073224b41298038844f26242fc860b099603920a8c60b0c0e08141f786c70876262441e83b303b607541db81d9024a0bbc0a886130c4204ce1248067135e00440ed81d900ce04cc03b801e82a326243a381d503b2262441e8125024e1b34177860b0c0e08141f786c708761a342fc81d70c02163493b87230012465c11389af120a249c47d892902a202fa363c989107a07540ec8a89024a0bbc0ea81d9131220f4544812505a61b8c30c868d040a0fbc30385f90c16180406f92770b1a002401c8325044e10f4321821305861ffc8bd820118f5089e2fc86010b1a00e419281d903aa049c288812505a6262434682050d8e089c40c91c6951318644c4800d24ed20f6102808f1445081664b820502ca03f400789e1190108161028c86901f181c2fc83b303aa0e940ec853305e600bc0934205992e07540ec8031101e049409382d30a222bac16983c9002220f44c48a8905a6181c30583250586471c4589277100a1864416820500ee004c222813319022f9420c8c9e840b159c0ed83ad0c1618041db81d9003e09cc24c825908da0814033840b15ee0f5460d8479191d2bde67485751a8520f60ea81d710792bae1e481d503ae278441ec17b107a05f2571cae7187d2b5e212885a951300e42b380010f11278630f9277131317e462046c78046181c1d981d5075a0764435812705a60bbc36385110a6234ac6b189891a8e089c00a8d1505a2481c5e586191b11089e0ed81d900be0184109840b044d26260ed81d9002e017c03084371311273e00385f903aa075c300803902f61632350c3bf0786350a025c6070c16012c21e408583b6075c60c8c63010a1a824dac1d503b22a244e789b502122782544cad7167e04145444ad7820e040c5554ad58a3614846c849af935e29c469f4a778946312a4d7ca711a96105c5fb49898766076c1db81d90426093c4c4822692eb041c08489ae815b) (ReplayFast.packedGroup 6 0x1a540ed81d503b22ba4290826507f60b7c4b382a113ce102c3ba803b1802009403041a7864e062c34a8cfd19da33c467d8c470a42192c2544067864e28440c580850bf21a5430581a70072019c38e803d0996195c3bf87ef0cf60a2413a83971191019e033861f0095019e033804a87bb321c193c32700960eb41d280390a920d02193c04b0bf2180419385490b2109262fb8694844f089c1244327931217e40428607031614dc02583c70c160edc25c8403084a11ac93683dd1b3e185a113c2270d29094641a8c0917de086c5f842498d2a07540ec884c844f089c08481071359089e34a81d503b227040818a66817f1a540ea81d9017e1a540ea81d912e9084601e865684132da41f341cba30a27d20d9c57308c5062e025861f00960f1c11341619086043a0a3c04b0c46019e1e3861680b313fc6c1404b8316012c0a380670002119c0b0804b1902016423886070c16110c46d8445000a137c2028a7082c3180430584990095019e0c580671902012c23881d503ae05f4916816502c2126c6b18d1b1b11051e0a381b31901051e0a38c9703aa075c033817b064a05f42b3804b0c16180424c869514f6062c1e5804b1902016403b844311b60c0410441478316019c02581d503ae05840be8467028e102c02581d503ae019c0be8001042105861178c80828f062c201922d0a22159c00080698f12325a033c1cb193e32040258471028e48cc5f282510816320434a8c7502c20efc0ed81d900ce09245ed80e3093614441938069165608b2193c18b02c2264461f42518096051c108caa51901072e0c583cb04ce26220b0c04b190201643058601093201dc22188db190e20645f24147831600040a381550cad051e0b080010316012c640805900ee110c46d8787028d0586000818b0096320402c806d00e2072c22188db02c22f84916881915150586640818b0396012c02c81608413320460888191add072e0c589a30cad062e4bb804a82c313043a040bf94fe040c4e640ab8d2a47bc3e181608097012c640407f83b6075c04c404b809601fc8f0869508da11ac01e8567093602ac62c8327188d02ae34a83bf18ea02768c0884080ff012c04e80ab00fe308c678803d188e117441e8cfb017e01cc00284c5028d01fe05583b3075a0edc1d2807f15a502ae04e818b015611e4678820915a5062e000806f042233c2055c04b007a0274025818b015631d20d3c5f90c021632055c077077e07540eb81af067e097c0bd89cf0f3605946028a990155062e0ea81d7188e0cfc0bd816518b1027604e8c8f164e212c6528b77192d05860d0816114960642055cd1514ca072c602409d887a1a541df804b03b6075c01e809d110202aa04ec04b007a10f434a83bf013a02ae6178c19108215d4619409d809600f421e845d0012062c04e842304ce317a04ec45d001200140ed81d7013a20f434a83bf009602141d983b7074a21042b380390156094c17a89f724761864128418b83b6075c04e883d04be00f41df83b3075a0edc1d284db00e21dbc8d781a718f201c434a86a1180211dc0c546a1810a2d3c55984771a4d136e0428c571892318c5f0807508ee2aca21ec325007217e4300814b0b19069e6068d19169e34ca0c8c1a11841012e34a81d503ae069c0c8804b064a00e40bd800102ca097411782751ac61e343f78289072e34aa025c43d034e064402582110002159c64b8ad308d61a543c4851b129d10f60d381910096084400083bf0d2a05e40b2825d246e0a24695421183aa075c236817d041305946bb404b8322069c1d981d503ae0eb41db83a500960004037817d00ff1ddc0b28c128097012c2238191077e01fc23b8803121a064434a82d3186e02ac16c8d3280ff111c48683bf09b601fc1698c1b0157076c0eb809d087a110c04c8253000a0822025c19100960b4c03fc3bf1005012e0ed81d503220efc23c84db15ce111c48686950bf2075c30588030096040c4b189fd00fe29cc1298ceb14fa132c4188c3e8097076c0ea8ae703ae07644d289b712a201fc4e2825319d6272c10582110156012c0128c5310ce276a26dc695246e34ec32687790ae634aa0c8c1a70d2a136c3508d430322347c47d890d064a48da486c5f90c02162c01c48fb83aa075c000806f02fa1ddc614419185120642452c64d1765064626d8d4303b607545738c4f00e6356c32681a70bf218040c88ceb05a62b4c2c58d47007215cc1928911231506460ed81d515ce313c26d8d431ab617e430584cb1a8e17e430085730b16064226dc46d0ace11ac25c86951a8e126c45241a78d2a17e40ed81d5075a18041d283410072159c2c8846b04ba126c13a81a719d2356c19784db189e2b9c9438d1e834f0e941d683410bf2180401c859104ba000414483bf04ea11ac24d89a3034e1a54625806919c9069e0d38694914b2a4c69f480f8c3e037a22ec1db03ae1172221c013088620f23a0c1db03aa033400288da8d2b0214638445d8132110e02c88da887b075c0ed88808733102c112409397e234ac1e2809286170f2413342f980d62cea124c3b303b60edc0ec824f0492009c00a8060829b076c0ec8017086e018201ec1db03aa00f40108740807b0c2c01e407980de192c452403d80f210f404281db03aa2b9c01e8cb9101e01e4347814d08ba0e641d983b7164634c465e8695048e)) (q (ReplayFast.packedGroup 6 0x128c45243e7a3e60fe21f0c4e309de03921eec0090c2d042e39b857d01590006000810a877b00043b243b78002230a1d9c00111a50eb600088ac874b0004342438780020e1a19bc00109ad0c9e000883e858300045c8425180023552127c001096509260009084844f00042ca4211800218ca102c0010d39076e00087d483b3000428641d78002329a0eac0012421069e00091ce831700046a24179800247d20bac001169905760008d3c82af0004587414d80022c320a4c00118c9051e0008c5c8213000421040f780022fea023c001008d03a60008336817f00043e440bb80021e9a056c0010c1902ae00083bc81430004042846b245a0f6c3f3840280fb0004042807d24390216243846a80fb1f9c91640698c9a15cc0744067812203ea02cc5190951012e07b86cb12e500f60db87a9024e0c4c0a440398c96118a000cc970d2a00e400082d9007a31ea000c04b03ae076c02c80a1150e00043bf8805192e1a5410282c30a360c9405d8068807b00f402581d703b60164050801b012e075416982bd00ce01a4643856719d6094c0bf40398096075c0ed80590142006c04b8a8700021dfc4028c97076609bc628869503aa076458282c110f600e202cc0010d2a02b402c8c970a36019c01cc3250072159c3c4406787de17e401e80850c0e14d434a851b00020f043bf880500fa0cfc03380ab191d01f6000869503aa00e454e85671315016634a80ad00020f043bf88050fde0164238803d0096076c0ea81d7017e0c9401c817b0ace001c047817500fa096c12f879f12c22ac456d8d2a817f012c34a80ad00020f043bf880502a202fc6128d90817f1a5456a8001148902b602c860b0c02125464b803d03aa075c034856702fa002c00083c50efe201491684b903aa075c01e80690ace05fc19280010d2a0b0c91b82d3054a348a049c4a3251d016602c80ad00d2159c04940ad83b6075402c8ae700021a541e080930ace01f458d8d2a812700f408486c680fb1a5428d80010f110166000869500b2316403e803d03aa075c2b3817f08da0cfc62b857318d9016601e81d503ae016404980690ace05fc19f8c97015715cc6574093807a00041e180031076111c56980070096023c25183e080b300f4000869500b20cfc8f080391aee159c03ec7890a3601a202cc03d0002012c1e3869503aa075c02c80690ace05fc2368325150e1dfc4028c25020a360202cc03d0002012c34a81d503ae0f04001885d00fa159c0be846d000e023c6bb805907d901f603e846b0936000437f86950a36325a03ec6951aee146c033400183aa075c01e800102fa024c3bb800b08da241403e4093828e02ac01e81d503ae00040be800702fe0c9402583c703b6024c04b807d13e2062c0478259015a0a2416186170d160922049c0850bf200f40ea81d70002181c055853502fe0c94025869503b607641298093091a062c4f8851b015a0b0c4ee8967017e029c60c40ad8d2a146c393409383aa075c01e800102fe094c04980ab010a17e41d9860b076e0e94265926d015a25741784093815600f40ea81d7000205f4003817f00960f1c04285f90766076c30583a5028e024c04b80a10996094c056830105e902b604285f90c0e02ac29a8c3f12ca02fc0564093828e012c0ea81d7007a00040be800b029a11c4055869500fa27c40c5922d0936055c12c825f0f3e2f2404982d914262cda0abc00100fa00f40ea81d7031605fc192808504ea0a240ab82490f0a47f4613415780960f1c180414783aa075c01e800102fa0426005890481570fbc034803d0ace00e464b9225191e15cc19f8cae80d301a4055804b078e1a546b1851d1ade041630f87d88157144434a80ab020a041c0848147009602142fc83b303aa18041d282f1151e15242c541098a2204220a3c04b16ce00cc0ec81db0d660f1c04283b3076e0e941448ceb141e188c92240ab8a2202ac084c15d007a012c0eb81db03b21acc28880850766075430583b7074a0014005803302fa05ec1788147049e089c128862303e649b4129808507660e9401982f1000a076402581db0d660edc0a3824f044e0944311810907fa19da0a3c61b084a0426201846707d102ae01e80ab00162b4a055c04b0a92012c2888b3303b2076c359808507660edc1d2890d01560a241528a0f05ea057c3648146815700f4288804b078e1a5404283b303aa0edc1d281d905e2093c1138251003a00440bc89bd0212274a034c15701564894034418b8096075c0ed80a118b201ac61940ab82ae012c0eb81db01421a5404283b3075a0edc1d28969185a02ac4ee800113e22a341788b5082af019c2a4804a81571e246b1407f900a3092033c5f90c02162c01c8325191e1a540ed81d5192e019c3c482d900e62b8c63d4067a38e325a01ec5f9075a18041d2859300ce062c01e832719da15c41e0804b03ae076c0508211146e33d201ec03d00fe02ac1ee86950782148416e822c8157062c655407f8d2a012c0eb81db00ce0284108818b064e314c63383c10a42000c51a8c5880cf0c9c0258a1100ce006c03f8471007a069c0558c570f72318a055c1a7064e28440c58d1d109602ac6c08d6f1b3a128c325928e81571a541938a11034e01c43b987ad0efe20140558d1d109620ec2fc860b0996062c30380850a760f9c6af8d6b0c96118c0ab8c2487cf) (q (ReplayFast.packedGroup 6 0x26de3268780936b15641da408f8c3e023a3f3c1a10fcd26be31090b48e87192c3a149ad8b22096a4d2c06b23dd2676325899c9347192c23e85fe933b0f0c50c87bc823701d408d42918c960a424c8c64b0e91262600581da85230f0c0f241a98c220a42047c00b0352023c7de89891f8e076c7df83c3041a3eb44c885311eee0b644ce4991932206a40478fbd0016076c7df8007001e211c76f80730812126c4d184231f91268e0d4808f1f7a002c1068fad13123f1c0ed8fbf07860ee4169899d93e63f124c8c1a91f8126264c481a9011e3ef400581db1f7e0f0c1068fad13170b6c55f49898352023c7de800b03b63efc4bfc64b1f8925de1e18a0a92eb0dfc06547498e922bea148cb610e9a0a440d249738ae620224adc3b1075209cc34ac69504b504b623b88e307aa13fc205812c8d9b100c36686729297149c20148d5869a11021a3c417043e21f41a3465f8b622d22041c65f0105234612e859f02e91e7e5f684270c0e1e7c202460785462d621c6c38d0c0d06ae1e581aa849b14fc126419180e20642384c3c30e1115ae30c856a8b2b12e42ca420780e6081a41ec07310791f2613687c88b1b19342c6403d81fa00f2423c02d12b5056e1e0815a8ed30f0c3b4476b878a211a102c50504090d461e091b2831b0d440c6416380ea058a1bcc64b0ed5042e2c1810a836b0de40da44f1929613c243dc61310f51f5634588d48f0f18643c3444381fa110a21ec00f087909f613e88d08d7b006c35e423b802a08ea0c7c015031d0a5630c9238805700ac14a434d898e0d32278c5ad0fa910be013842e87a30f8c1e8444f8d1a2f2a214c3c3089d08462148210856f1b4c2ef86d080b713c402d82b692d3002c00381cc9153002c00380d3019a22a44b48cc291b7002c4ff45e18dae1b444bc88db0bc2155c05648a9801622a4669420d801605361528289173a083451e814d04b925b61e2864908fa47aa2fcc2d10d55174e272867a836b174c0da424d8b3217e20c6c24d0b5206324b4c4ed07d1119e233896921f2146c88449698a3a1484879496785b640fa2edc3c51332183a0e3c9671e6105de2ed837f02ee071a4a6c02101a513162c1922c896712cc4a684c492cf3c1c779804d1e551b867b98f7f1eee1b846e645a39bc23f1c7f586e11f51141e2d18506927f23dc70e821b1c1d04b6376893f025925965c184aa8fd7000412e42eb877e1faa172c2eb05ca02aa4b1c0130501030e1df84111486030c30745ff80ea17fa4b0c28f04b2019c067469d8bea1a724a9c02101d621da363c3a904e21b1a4a8c2b5022d253e39c8494902b0f0440a41cd884a07324a6c21904463ed24a5c5f30bf635c2490cfc71fca3e0c0268f96921b172c3af4285801a0a12460c00d06f623022c3c5870e552416006800f079214e42f0812491f7246449282bd123d1d7e3af927a8d3b12f466b437586ea1a7247bcdff2162087c84f426584ca20e425544b39bba12cc6e848598822379a228cf1b043236f21b6c75f06da114442c48db8bea180c29a48d980de46e2469c06f0235232624380ac87b70b8435e91dd09c60f6a461c3c5254d072e1e281ca89570f0430740858956021245ec099133a026a2cac4030b2a11aa456c01d15ad22a627184f1019910ce931812d09d607620e6c61b080e1014219861b0f3d058e0e781cd02c5108e32684229103084c45e487b811e0042261c029110907be26181ee90cf16cc056484d8c9a128c21148438c322d8a22ec41108b920fe11582e5041520f623b8206906b10445e7483185be08d240cc7cd16f61ea2401c0730f191f9e16e88a88e6b067c288812e8a0f1cd446c850687670d4c1d947d58bae138405647c984d2344405547b985560ec41d181568f4f0f143b9479f8bba0ef22a1c61b002e1a6c5a5854323f2154c2d985dd086602b23c3c6e30d1648e42da86a68ef715d48ed8075078a1dea1edc1d907b6160c236439989fe0e623c2c481176d02be05781fe8ef30b6c5cc46458e9a19123bbcc2b0eeb000412c4765882e23dc56c474b9242010a3a0c1af234a0142393caef257e2eda37fc06500be13c421d46c784b6096419c83330d8d1b8620c82230dc1198e41c882d0cc6265a365c58918c11b263248e38840f128c10346c784fa02aa362c6490c550fae14483eb05491ace23c91b88d43104436289d8815f02bc02142ad855a35fa2fbc38d0bed1a762e980b70e951a561a0837d04b10e2e1c5875a81030f04040468580ea01b4734414d86f6053232ec3590155195e1e585d90b1518ce006800f0bca1774093460d86aa182e19d80aa886b10d442d4607838e10741c8460180e6270a2fcc4f50b82148a2fbc5e7038916562d984e90159019e27680668b27004c3c58361013116461a9837d015516362b991b88ae32b04028858918e514ee20080ab0672062a299c46b017e11b2286c3c1230a2f3a26dc1bd036e032412e8ba30681135e8c391b2898b3e6c10f8fa48967086c6e944b18bc214ca254cfbd1f9a3de40268f8c88cf405480e8519202d11768c28996889b0f0c90a91830cba11344cb41ef896202b20e1c1c3038d06360f7818c873b0d540c041e7873a079c0c64443805206dc093403d805200f221ec08f0c2d08d61019213021d08c61188235015510ce270843307d1108e2b989c28843074486843fd80e6) (ReplayFast.packedGroup 6 0x1f625c83a700fa11ac27d848b010904268098de7043e4092042c4b9010a01f408480ad0806149c22243a783c612e420183a7245a11ac2d6849883d316cc28740a18972028491640a58c7207a2050c0a1079a12e423585ad014a337428743bf897216141c383a512950e2632481498cca0f52052c389097211ac2d6847103b60eb412880a1079a0efc0f18cb1014a17d42ea85d90b0a1264201867b0716102c13a814907aa20bc2208efb1a3a3fea220c3d5104e45ec4168027077e110478689fa888341846fa821905b207f20a4cf211e1a4142052c1e3097211ac5df83890b5a11c40ed802704a202841df858f074a100c0529107175a384c0a48ea3070e14142ab8247871618643218247072f0c5c354438b8c3a05620a4cc7f0f36429412f861d029102961c483ad079602941c5830112cd0e2e1d681e3014241043dd903c814b12e41c4846b074a078c2d680a10b1e0efc65880a50ba2189a052c38b0f6212e4201851101420efc16c810f0efe12e420181db004e11ac1d683cd196202cc0528397093203d430184eb12fa1b3429b439783b6009c1d684b904a232c439b83870a0a149c07c82f712f90e2e25c846b075a26246588805055b0b64161832505590e2625c846b0b5a11c40ed8027075a094405083bf03c626246588441071638dc8828397100a13ec2c78f5f08e20b64161832504b6097412f83890f3605ec04a8ec689f7176434e4397814232c47af84b908d611c41df882d07aa102c20185d5072e11160f184b9042213ac0eb43978a4e089c3b38ec6871712e40508251075a076c013846b08e211041df81e3071638ec71c8e130c9211148e58396888b09d433b84eb165209621c5c0a1097209440ed846b08e216b41e68419182e209c414917b10fa487c1ff8bad1e1a418422286770ce61cfc27d838b1d4513ee65883ad0b0a0e2425c8251220e078c885864908d6159c4c48713064a05ec04a825a888b13ac5ff85050931110680b8deb2076106460b882722f621f41ffc3af148e282a1c5cc17104e1e543d7821f1f650b062f985d5088a100a108c1e3097219dc339886f0715028625c846b014212e41088403250a13a4811922d00fa04242ec8cd6842302844ff84b9075a408c042807d0422335c2ef861f0779075e0eb8cd6814312e4050922c842301f408485df0d39028627d81e3097216b410885850142021403e8109015a335c201852703af0e2c3ad867707462ffa050c4b909f6075c0138e1b0582439c0f191330422159c050898907960ffc0cf8441064a19b412d44418c920b6416187ff100245ec90f8b990e2644b439f867b060209d459e913087ff12e40eb80271c360b0487385850202262465882ad064a0b6416187ff0f5a45ec0878b990a2244b41d28402855b096c12e828d039219b2108c4b909f6075c01385ad0582159c08081e31962250c453858f080617d42ec86730d3a01f4108863920de3cfc24c913321ce386c0d08bbf022242bc10c88ff14da29bc37d8840814312e4235912f00fa12e40428cd713fe48b405085d902122d1c93141e38972076c91685830ace11ac0188ac11962078c1ff8403074a191415643ff8972076c916857d0b0600c42358a13015a32c42938ac10ace0ab21ddc06b00e2397a156c5491eee3f0476f8f8b0fce3f1a0f1c4b903b648b42be8583006211ac50980ad08e21654013803307960ab41dd84030a4e155c13381dd079a335c25987150d520b140f186e10b461f743f1917b105a31141ea8dd308323ed21ddc1dd08e2102c1d2856107aa335c259882f0e2a1f941dd81e2855b0f3425c81db245a15f423580310b06284c24c80ad004e00cc56089ff19620f2c46a83ff074a15841cd8cd70e36185c41882ad088219da418ca2b0cee09d4458883116ea3dcc28e8fa891ab0f3425c81db245a15f423580310b06284c24c8027158227fc1e58403143623541338a2b97fe2ca41d5896e943712e40ed922d0afa160c018846b142602b4293851100662b0465883cb0cee09d4418c8b11ee647dc7d488311f35284e30184eb09d2039429b84029423086447b4a0b843e18ba2cac4b919ba0f2c018922d08d6160c2ca853704ce19124ffc00503b521be25c85d9245901f625c84250c3601f44378b5680fb12e403e4229845208ac05549fd884a0d322c9c0eb0b25044e14a81130dd927de23b866893e7362c0aa84c10b5a1f344e081bf0b1d26b628c888c8517014c2b1844484ff43bc2b990e6808f09fc1458047135921de03a80731c9503be0558175004203bc43b49f1974602aa4f4c16b0fdd1c163828b0893cf01d44f0c64d0c11277603984a30ed90bae251807305d5276e0478613002a15324ebc64b11c611dc4f449498a221ea22f1c9490bc610224e8c5191469273e28d810e92b3023c4ac49cd89ea117a4e5c7e30fde1ada4e2c3d50f1e281232ec013018d0df61be865c938300a4069436386c6481207ac4ed01e9155617084af0ee103462aa853480cf05546c584c104420a3c4e3825900ce0342118c2311a491ebe20c8bd8856b09645d182b516521cdc13942358782270411a810f14b21ebc05a91ee93830f044e0883b07f202dc0599194938347fc24180b1040526f6804905110823c820eac08f03a91dc604791dd0d7a0b843b8855b137712fc05645c785b6171a4dcc4bd0159)))) (q (q (ReplayFast.packedGroup 6 0x3344846457da0fa15f483f460780de3a222e8d06f20a2174413345df8266262a2e8c1331f1e41ec846864b08ee0b6c953891b0a1a183c8cc84930426086442483d51bea024c20585cf1e1d165618585951f2e3e247c785d120e2412c10d82db0bb315fc83945d19f1e168c2df821b0ac217163258f948b7f04cc16d868d2126192c23b921523664a9c8e088af239a466419283d51116102c288851d0d063ff22d1c3c9069649da2cad08f0616163e82890611f1e422c2be908c8aff192c286457d85b6192c2b2c21b0a19158616d850c8a9b08642864125824a3134095452d858a13ac6c140dd8a320372229c51915dd0ef600b8427004e101c303852d07790e6600e862324320074311845307322f3a293c031039914561e48d2c8a1b04cc3e844eb89fe0a52239c21908e51386099872e8973460c8bd83f713be08021f9c8eb07e512be3108158885718641834199879206646cc44059662192c82a43af826626da1a5c405209e41441d78ded17a2023c309834b1cfe004c361854d1fea00d4824434b880a413c257904d0c320d2c7828c1517a2104417c9054875f3054202904f095e413482a861917a241441d784810d42357452185190936192482b870f20b10ebe0998bd1080a413c257904d182a104482a86131cfe198c3f7860f0c921cdc82c8505029e0ebc33b825d149e19d424d83710a8a35721d7c27505120ebc8244405a0aa30545e884af19a241320f7c027015a07bc2158404895f12bc099905517a211dc32584b91e0a01cc60a860f03a220b424d8bbd1bda009c52f44b9826641545e88cb1209e11dc325897b069912be03e904e895b04cc687860e89332b243c444698abe156c030445189c2219a222d1bd04010cae195806088830b6c16c903887ff19342b988d88247048c1c886ce85db0bb405541bb837603321f3c5570dca15921edcb290ce90f4e0999216833b06740c1427f84fe43921e2c3e704010f0e78a84a32111070e1f883d6824f070c09343c189fe1dea1dfc0730ded0eb60998780874f276c0c7412f8a6204ba1d2c01b11790e4e25689b8854f0d641534389895e26ea1c3c7711109064629983e882670644099435f8c4605621aec9c724590cb601680ce8653156c287421186d21cf41af88ca832308440c8430d804e005c4f242c189d210ea0d5cd1103550ab60ab825917460e8c13942518036031a123c007011e498a108c3c50141078e30f801b07b5073e24588c883230f041e28fcc82670f0c1e28fd68213201c61240dd89e62c5c28640db878e275205cc3910bc101f61d6807c810b29ec7dc407d814212e4916846b0b5a27fc4c480c7004e0c9c03e8cb1017213ec222808501b62d241c9825a81b711ac23883c5079634b476e8fb71ba63ed47cd8c7f0fbe398c12f8505125902e60f1807d097248b405c846b074a100c2d68bbf13fe26240638027064e0f3451282110a6e0f4c27586870aae091c24c40858142021401a807c8173028404284b9245a159c2358471064e01f41e68cb1079617542c2840308160f5426f882b239a13f428e8035038e01c42344085897248b423585ad00fa0f3404285c500fa27fc4c480c7004e021425c922d0ace11ac2d68471079a028465883cb09fa1e244299199017201ac0368db51dde305c2c28efd074a0c041868402817301f44ff8989018e009c25c922d08d616b423883cd079636b460b8e7b060212642758210810b27fc4c480c7004e12e4042838719ba48b42c281e308d62efc28283270172102c20185570a4e091c22240b980fa27fc4c480c7004e12e4042922d08d611c41938dcd1eea0f54413882d22f621f464183ff1f060efc7bf408583c612e42358bbf0e6e48b42b385ad08e227fc4c480c7004e01f41e680a10b1e250c2ec82c1080619ec339840b051a19f431a808509fe1aa41ae834104b63e047c2825f0711021643191da80fb021405083c503c626244ff84b91962031c193846b245a21fc4a1802708e2159c45385f50b7e1764201807d0cf619cc17082750cfa331c5df86350716036c06e80b92056231c81340dd9e8e3cac7a184510ef902e603880b881b741dc82d8df120e6412c3248b10817304243c4838b04ea0f1428a851d02660c9412d8b1304be000417e80b920ee43bc3fe90b68173036c0d080b881b7416c839904b0432192433340b9878a0ca419680030f4e064442e91c9039e368c05c85a501b603743af88210ec62b2a099c841246e416a084cdf11c420684084851d1c3e1b54169832f0f89042661e8abb0df62af2042c0a1078a262425c8cb104a248b423585670b0a15fc04281090266126427484030a2213f442e91cd100e0e9c4d282ad1e550e9e1568e9c83b70e9c49f4133821212e4916857f08d616140428499097248b42bf846b0b0a02140848e7719623bd40358567014213a409984028213078c05084b9245a076c2c2857f08d602142b3802704a20f142b0902b204e19242828109074a100c28888088213404c0848bff088115864c484b9070e337439b81e3245a16142358cb10afa335c22283910a4e100c2b0873719ae1d5c2358bbf0a0a2e5434586a914f202aa2bec0a109720e1c916857f08d61614042856704a20e941df84030a22155c27e857d04261864321457d9f5a21548bd8c451f8d11066ab8676874f23dc508822321d1) (q (ReplayFast.packedGroup 6 0x13f427f8567050e038c1f18f10850f104452184490f21038e346861904ce00345be80e3058a1aac35686ef0e76129c46080aa82d3192c1f182a11e250166337809300763e3c825905700b2171482c40598a324154325847700b21c9c7828ded02d20a1c19d8681866a08c2337c56d1f19190623c88d88c4f01cc76c423984722e4c21891f90c3219bc32045eb88f22eaa2f1c0330c1e48c47ca43eb88222392049c03b1f1e024c837908b07d6189c83d43eb8066423432585eb0d01038e35086cd23521f943f440a580660fac5bf82a50512038c05285e30ce92086325880980e60eb2376c0730c11024e01d8f8f0dda15b4837907b212219342558849211a11dc1f1809282af00bc1b282890526055c5bf47bd880a201239fc9ab0ce51bb601d8f8f061641bc376907a8127024c787470b900612aa376d08d0dda128c1f18f0e8ddb296c787807303a11a067878073128915b6193803b80763e220ccd17b23061d3410081ff05a609d41dc8b7b0cf500ee0cc83c7020a00ea1e2c3250d010de68c18672851728b47cc41999f1600ec7c883c50dda3e3c7c3870b0c9a15cc14588c30d4246bc8e681990ada28b4288821b0c9a1a2c28682d30dae1cfc15e84d6833341f40cc909285171934339860f22f621241458f9314923dc2145c57302ca225c349849b09c60de492d828b14820b4c100821b21251c2e7c7909704362024800870b0f7a426a404cf8f05b21654286470b8d26102c384909a8ddb0f147c8803b1f1e3e64326860f0d06474c90f8637145a13fc28886ed0faa1cb439f870a900301cc42647fda39a2da445547f3a39a1b3a3edd1990d391f4620287ee878b0f147c547bd99a23e3222bc25915e6293a1e2c3c50076115c7c78f93133a3e523ddc673181e1a721e2c03b08ae3e3c371868f078a3e52099c13310e91176099845c8f6b04cc3f9478382661e0a3d6c13314191e9e09989bc89af04cc26b479f82662c1204ec13301391e6e0998a288f0304cc4d0476782661d9a3bfc13310811df60998b1a83d704cc0f54455826611522f6c1330bd91dce0998d688ee304cc91b476f8266339a116c1330459079609981e48e5f04cc63f471b8266463a38ac1331a391c3e0998a5c8df704cc4df40c58266031237bc1330ee51b86099876e8dab04cc8cf46cf826647ba366c1330f791a8609991b28d3b04cc9534683826645fa307c1330c1d19ce0999214800704cc001463f82661e6a31ec1330fb5168e09991aa8ac304cc8e04543848a017a22bcf8f2096115c829905508ee192c2d18a432099115e0998f8f20aa192c8bf860f110e20b4325812c878b044c12f825904ea0f148bd820305a6204a1e2c64b104e2264096411388ee192c08984ff13ae23a439682c50361050e16984b880773e2401d8f968093146c516403b8c7e01247c38f91026609ec7c7861f0076150c0a183c50c9a46cc8e68457002e03747c643c58266420c84b82db0a320ba410d83c510aa343c90a45438c3e3e3c30381431bee15846fe41439f1e0b6c2ca854c807700ec7cc85430a32050a2a1c1330c9a25ca0a1c1430ce637ca0a1c2191f1a14640a18a2c8077150c7cc8dcf0ae6086401d801b0c7a2b5a01dc03b000a2ccc28884fd0287215407ad17b18a900ee212854315ae07342938b97028600b416d82f701ea26044e9803b1681115e22b8df28ce718f45a545618c9a1582336c2131869199e01688848ccb14643c4463f8a920122303c017004e1e7a1f8c1330f6901267c580491f2d0666099864d0c1e21248d991cd118646642b9847706f20f541f88a2c80933e240248f911f1e06643038f988c7b13fc31b46079f1a1716099864d0b89115e28c8a2c833304cc7c380491f223e3c3038f990c9a15cc46188752366183c8d7919923fe473442487d70332115c10d8dcf03c2009c12f85d108160f54238847702d62c1a2e8c5d1080d181e7cc81331f1e19348d991cd0bb2373c43a91ff0c9a230c8d786b68bb31a6c2e8c5111459171628c8972889b10442268a428b7f11dc04945958c9a192c84d4561843615820ccc1330c1e424c16d854d1bee009c0cc92310026181a2c7c4130e1115fe192863c88af086462a440582661dfa024cf8f08ae0b4c024840520e2412c82d821b0bb115f63259072880b012422b8f8f080a415c833909504360b4c2bf9098880b15f402484571f1e10141698f890d1a163c10d857f1f29163e84985bf0c96174483e44058b4610122bed08f0092163a22dc4791589012622b8f8f08b6012483a905b20e6192c09991b3239a485445782d30d1a10ac83585190cc901267c7857d20ae426409984770c96419c169868d0c321cbc286863f058a077c27f80490d5915f67c78f95026611dc32582d30d1a1864215857d20ba01648d58ba71e0d15f6099868d08ee192c31f84ff23821cbc19282c504b61ab412f804888b741bc830845706163e3c828813305a6186483d908d0c9611dc953850d242a183c8cc8213043245ec42483d51bea080c049840b04ea3c3c32085cf04b22e8c5cf827288af115c7cb41ed83da10a4745845b159d115e2ca84571f1110168259053209a146420244578afa17147c743f988ae0fe22e2c68d1f1a17142e8c1330a3248548d988af239a1742332c9412381174616d8ac3111515f68378f8f0ba241442be908b0c4f) (ReplayFast.packedGroup 6 0x56c04e8145076e1a8c124900e876f02741d2c029128d09263478b230b29007e06a815b028a092400f8e752006379403684be803f02740148249028a0f2c00f801102ca3e72124c09d0042251a104d0ab009a401206ac09d07960354180859481ab05146588e910ada430204ec0d5013a0514124801b091a0b84236849b0ace47a48f3851104120e94793420980e21c541044249813a051441886c3028a0fec7d440d5813a092406a410b879648ec1dc88f50aae042c236848f076d0c367048379201909260ad814507961a8c57a82491e363c9c7918ef102ca10441bc86631b72223c59b821f05a618c450f923a8493056c0a280710f1a1c5451a85110492173485a424982ca17348078379097e382a0a7c2d3166d03560a28831013a120c4cc86a3166e28d4169851115ea0ee485a80d521b102760a781450a5e1234236856705c2126c0a5859f04923c74038809d13320fd2124c24903aa0c342f2452f828a20c4429885b0ece1df41fac3fb166e0b4c03e900521820ee4288852f0a561e240e78744829f05143d781450eaa216c03889990fde01340b281450bc601f442683cb200a430455183790e6e14143a6814f1c020fd433a4755828a1d543d7c07d21551d560a2883110a6051442d86e10f2601340b283cb0bc61d54008882900fa38043d7884090b701f478e47558dc20fec3c987551099214e03e8e908eab01f478e87550f5f2a8c10f87ae909b0f2c03e8841a4764302418c06d00e23932414c02700464012255c4ab0e03474c41c85190e011fce2ca90b48fd3104c33147a58ace1e9a3cec3012261160e4e4879d01fd051654a8144897f104c46f83898f1e1db2113c38908d648b42c18226871312fc1c482270f491e7e91d8f688e0b14441024145828a3b9457a81450ca30bec7f04387860240fa177c3011e01051654a814503c6051417783cb0d460e1c3828edf152e1942382c6251f8e28ec91d438782b605945508723070e1ccc57a87051bb90e1e76b83791b65030600d848d05c20a8c23680c1070d1c160b28aad0cba008c7bf42098eda21742058208828b2a540a246a387f6274428c82db1906201c16191d314a9191616d879e8b2b362c2608644828b0bbc38281450b2a2bd43518e5705f63b1a351c7e91cb2086c5288e5b1432056c4488a351c9214443f98da9082e1a8c31847f38796005c011887b24751fa603883cb050e178c5bc923b1d9d16560368af5050e1fa40a885948fd301b42418af5146a14442028b3705a6274414383b91fd517362e68b368f57320c3c8c83923a607c2393c73313a1051638283cb028a3944036828707f63d041808f44828b1c1417781451cca1d9c542912d0ca32a142f1913700e21c9a0a2c705028a3ab4382814505de01c420284830bc62cdc51a86511d65051638282ef028a178c5129130828b01c4241876713a228d42888145166d07c60f88b17179d1c8e2098663139502be10c8a05082602ba382c2ef15ea2a847f08aa10e461b0c3824727890619ba382caa10e461c142ca472380da01c472c4705850e120c4e88fea8d87120c202866f946a194459b463984361e02177c07d05dd179630185fb0036123493e886087870a1c4cc89cb1b89049e0138529027a049a1d2c2051a020ee2177ca9515ea0bbc1d289710a920f0c2f28d9b04362a1417d8a19105a3d3c6df8891182e10643df83f08bcb023c3618d9b05f6013477b45338036123429986bc874b25c46cd85e5050d030606083a4817f006c24682e108da186c05f83e88c4f0b642f646018fe6476a2f2c06d00e2394a2f1c07107f503be07781750ca91656763916f0adb01b41fdc40519050f0e88e82fb1e750bbe57a82ee86f3008c32e42ef80fa0bbc17d8a951e950bee038828685df01f48a54287880a2a12142c6a10c7a46a4554415780de3a0a024c379140900ee01d8151009100ee142803b1f1e055c1f185950c1e3b644018f8c82af00ec14280a5050a012401d8f8f0ada0bbc1438157051216541e1800517460974192834106f60e0410586750c72216c27f82fb1ff2493c83d42879f1e420484e908f0c9a15cc14343c385120a9451e8afd05e90bee33991830786128c17d888c87873bbc2848f0e85f70fec28c8ffa85df0f8c01d428b9072212417d42858a920122131c5190541017613182ef005e017444b812f0bca33da13ec2dd0b4505be65f84aa82d3038c51640938a3a28b202cc70515b1012601d8f8f01260164024816920ee0c9c83587d31fee146c1f183fd1e1105a60248059012600ec7c7828b20d61f4c7fb851b02de05a2024c059012600ec7c783c304fa0f8c1448263009201cc24b825d1e260d04668828506023c42024c6cf239a061484d80491ffd112628d83fc84fb0f0c1f7805900761a3c0b7874d05120e5413e8a4f09ca132c2ee85d707721c8c0d2835905c90f0e7c68f8f078600ec02c816f0c4e16542f143c380b200ec7c7828b02de3c2c039907f0c961822145c3c904ce00cc52b40e3a39a1a8202cc03b012619bc02c80e320ea3e3c839864b0c1e20e44d683e31e1105a61508f0881c73e3c071803b02d242742b9864d07c60a1e7c78f15078618020b4c519054205a432683e31e2d05a628c860f23a60a2a071c03b1f1e038c84c8cd1212a296c4108f1481c714640b485190c1e20e48e989ad0f56))) (q (ReplayFast.packedGroup 6 0xba47f543e59dc6023c007807124760b2a1dbd22900710e961808f5a86c71d342e98a4e85df47fc40385c685db39940c48fbc85d31bdc8bd8c5512ee086c7f442cb8dee45ec7ec821b18aa3f72145c1a115f108d6000865501550396325874d0d1e15d437187d50da2144416984fd171e471c42b849b064a221c072825b0e4a19f412f8b80828b446475581891c3104b62388b6c81eb009c3a44039803e00e40968df901ea120c7aa89771ec103d60a28039003e04b407a8df90dee0a848bd8511046a1d341dc82d3040609d422b423581ea32b415041638516183a0a2c039003e04b407a8df909061bdc8bd81451fca31544bb821b22d905166fc86f722f61b3c8d484830d1a212c59185c722e244c432585be81eb37e40a2915d043603d48b081990ded03d60a2915d1bf2086c07a86f6828b37e436786f7235245ec2e391610412210c0cc412d8072007c0968ee300ea1bdc0a281630cc2192c11a8f6682c701d436787c302c626643f787e3090621742ba86651ed231a410d91c323e21e0c0f082d505ae0a6416482bd1412225440b81670a2e0b2a0a2cee300ea120c42e8145195a22520a2cee300ea15d433281851ed5050e13580aa825b00e40388a970e661bdc41d884b0286051425189ad13ba15d409687430816117c238842909fe0f3c12481990436086489a867f1c7909265429176828b01c437b801f028a066410d8fd8846b086c0cc4145952e1bd40a28a8522c9051603886f705d235ec0a24143803e00e403886cf0f861ccc425883b0dee18940a182a1094626b44ee857502c604b428b85130e86102c22f84710852135427f83cf0b42089c11a8d5310e606643578219083d08d689d82278c360f92104c40b0eda19c424d851101ca18d41cd414380e21bdc346861904121b8c3a6839b0da214440a14209952e20143f785c71fb9051654b88b5100a1fbc03885190cca15bc0a2412d8aea2d5201cc01f007237e40968f4b0616061e1438f5e825b007c01c8651030e0c2c8a6864b0e2a05ac417889f0fde201434685c7229e04b4591911a830f0c2c8a040398072007c0c38209044e08d40c48075078508d603a82871e99089e7a48f591eae086c0c48dc11396286441683f1112208542a48f3c842b10643df8c168413061c00f820906163d3c34687f516463cea104c30b1e91061e01c801f030e085417d8fd90a9201c436787c302c615d417d80031096089c5bb87430c96353424f84a50bfe1e2423d8208844f0f2450e9276842b01c4001884b133220143f7821505f6454c2e38b7722aa054488e4215950a450a0c3c01f0616061a104c77b0a7e49420c4c3c92339061e03889990fde1f8c0c383c70036186c0c4877b09fe2d2c1f684710bfe192c35b8e28831320143f7923b0b8e451a0c3c0710006212c4cc88050fde061c2ba85c70f1214440c48b77165e44820c4cb2f22ad061e0388999100a1fbc88c859f009a40b434685050b8e451c3a686e30da20b9c17640398a9200e203cc3c704cd00e600f80791f82035c01c8eab1d62192c2ed403980723cf44d18f428073000c4258039030e268c7e2418787921d9c3f1912716a6086c13391248073446488f857508fa00e20bfc5750d9e000c26f91cd1096102c27e822708bd051616d8c55236a302c35f821506d901e60a28e6b003e035c001884b0dc21e64202889d0dea3f5c23c8e8b09be151c7f1864b00f209845b284632446133c2e18c9513ee06240c38c6e828b007c06b800310960514104817f16ee39bc001884b0d9e4734202847909be117c256840b044f126c288840282ff035c0bf8e688413007c06b85751cd215d40bfc3c9080a1f8c7ed8b53043628ba0a2c01f01ae000c4258fcb1f9a2ddc7e840d780ea01c48e240a18042019a00fc0a1003e3e8a064c0d7082e087c6c386e0814302840648145003e3e42064c58923c22b04064809c8143051400f80a102163c3a050c01f028a082408580a10a9241ba050c3cb014241ec3918aa11bea05fc0808ab706f105fe7fd82d9046a14840bf4209813a051400f8e871e1e01ac1e583fb050e423c180908a82ff423c5b8923a803f042c00f40c9867e01440d780c9012a05fa0f1c51b05b208d2085c58915820cfc679805081ab47843658095035d007e00f8f8701aa078c00f810b1f160d8c1e58301044d042e085801f19623e32085c01f01aa082412482ef0b3e1414513907502160b4c68082050156144417382351fed0bbe1e58035074a0bbc1b143a59542099c7fe42ef82ca0de43918a25091d09261e58f0902ca1c8c5508db71e2200d4513837905dd035604e852f076e035400f83a5144e092482b43a5803e0354297904b006a0e947fa45718a360b6451a8b370f6647fc41c8a528a5f027400f80d51cfe3c1403583b7144e1e34001866f20ad0ede04e801f01aa01f4826406780ce00a41db448f944e37ea1fac7e515590d8e5508f9281ab2a5406a4227944e3e5a104c07d1f19035604e801f0412392c1dd80d48413027400f80d500d63b6206ac28715ea3e4a060c0fd13a9027602881af06c615c200fc0d5013a007c0a580c081ab027400f814507960354658820902b6400c0b289c900cd035604e801f005205140a580d50d46089c1dbc4c112c2362a113c227079627242c181650fe5035604e8029028a338200fc01f01aa) (q (ReplayFast.packedGroup 6 0x22403c819d1bb9085610a8113050108561408039011201e40ce82151bba092403782428493092475b4281850200e41468089003e0a1c3a0803b02b601b473484c31ef50a0600f803900f2022414082870e8200ec0368fcb0cce39a2140c19d05f6450a10ac01b05023f3a044c2150226022403c8fc2811308540448113803e0f3a044c039042a007c0898039042a01e47e783c9005a00440448e6d051e131c12c808b0659022603c86f500de0bb47bf804d01123fa2176c07905da00e210ac01f1f7e1bd410a828d043619e42088a8514320f0c2818839105a22443668997173618bc2668653090a213c32742158072007c14683d907ba258c10d8dd907e2272c50c882d112208547ed43dd803e3f2a1ecc01f1cd20a341e1c01f150a1d041e143cf850e1d0403a803a831b17fc596877a8283004c07581408227044c126416f8a3205ba089c57500ea06340898788878721b401d42fb805a2214124c02d051e131c5d4824885db00b4147881b098e0d3429480cf009e2b32174c33f00750a3603c801f1fb109e67e6822f1f8109863fc8278849b261c01d4079a45201e44c38038830f115428440798072061c0ce8079003e00ec30d83c72476098403a8405100a1fbc1264261a2c211cc716424d8b8e3f920c3c079003e00ec0c3912303f701d40c2912e830f007c03c81fb1fae007c01d8075007201e420287ef100a171c001882f1076101444e87e30dea0a3c12c825f0e3607841648213030e3f8c23b88e313ee137c2078506830f192c225818722e1085e343827283f70c2c10b801f007607ec03a80791c4a090e20289ca842f00e485e80791f9907ee0fd801f007600e410b83c9005a0044016828f098e0a3210bc24300da09820fdc03900f2007c85e914081cb2c9c366407980f203920cec3c70f41039600f803b033a01d42ba80e509061dec3b4866512ee14440898b2f2275044e03a8483105e212c41d85750cc226cc22540e5833a007c01d80750072088419287710d1a1864133842b07ba044c88f864b01ca1584890411380720a3c12c825f003e00ec2ba80750f6a1fd4714828f17460964110903102263ae4249827308f224ac343871f0ce9067600f8fbf042e007c01d803903f61a3430c828f04420964192825f033a01b447682c51cd2141404386ef0d4e1aac38b84ff0cf6126c36e84131bb106760ce8dd883f7007c01d82170072056c346861904ce0f741478221064a0cec0fd806d1cd2044c4a941fb84b2097c4cc87e3100a0784161824d03f601dc7ed849309022452126d1b5049a002473481131ef509361808fdc842f007c01d8039042e0932146c2591746264c067424d849a0c2c130c6251c463ad414782210432141412c8325010e097c4768b4f058a1f743f08cef22f646a434686ef18aa0b0c353914705a6260a126c07700da090c0168ba5098e0a3c124c41b019d090e711828f0c0a1ed210bd0bd1f95070e1218950833b26644e5418d959e120c21489c310ba20bc0e184f68227167c01480eb12de09ac043813b0a85021e2cf860b11a100e600f80390076021c10b8112810f007c01c803b042e021c039818c810f007c01c803b010e085c047800f080a1fbc0ce828724763faa10bd229010d07ae028827503d5082610d82d90a19079e13a8a74810f1524043419d85b62a0205ecee1031236ca043c087017a007c01c803b02271d0477340bd817a021c08980871dbd061e205921a8227007c01c803b035e097c774811312ee0bbc77540bd810e007c7714087803e00e401d8087030e3efc0398077017a3f146ea864b0cc20bb20c3c01f007200ec0c3818d0e8220847f4418d8e823f620c3c187003e00e401d81af04be05ac3f788050b8e06347f181131fc9063618580d91fa2044c7e94187803e3f5c00f80390076021c02881af031a0b142cf86250dea32446468bd30d1a06740c384ff0d561bbc000419d8fde20142e38fdd051a08143c389850529063612f801f147e0b4c16d8fdd0d1e1b8c4094187905a474c1ec83d709f2476c2e0859b0a8213542bd40d9894601cc0f6800313ba0a8442583cf1399022637087990006227c325847d04c219a40c68088810f007c0438e6900e6007c01c803b035e1d0412f8e6d080a1ed438d87e30fde20146d582c503c2171c1098e7124360a543c384390a1d02f60d7825f0f69021e00f80390076061c00f8039007602f403580030ece212c3f78805010e128c15089dd00a21d042e382751f86328464e8fe103d611e420681ed049a117a043c7670fde01ac001808705d201443a082751fd607ac101868f1efe0b4c2de40bd803e00e401d806b0dee4724185808709460cfc0288275017a067c5ca819c810f01ac37087990ece1fbc001882f1f7a32146448051035e11e413a825f0112021c1ec81ff04061c6c1a485a501b2085c16b81e6830f1d047ec81af04be01ac3b387e30fde20140f085c70d1a10ac1098fdd1f96082490d40c1878e030201cc3b70072007c1f2818700ea023c0078249050e3d7c3b485190f3d0926047800f05f6128c03a84050906212c41d808f001e1d0c4d6923b0491061e00f8039076e0f9403a8403030e01d40478165050e3d347a080750ef613fc5af83c28807007c01c83b708060f9217dc2fb02d620143f785c7247645ba201c2fb011e003c91d80750006) (ReplayFast.packedGroup 6 0x3f6a072c0e5028b00e45ee40e580720514013808f079200e436d80e517a600e43158e6881cb03947374145811e00dc1f7860f0f3605120d4c039249500ae01581c70c0d00ae01c80270792448c11781c700561edc862402b805643f41e4811322c6013c6fc83e50fb24582015c027031e00ac8628df90351071e01c81c721fa07bc621811303f7458c324915e83df00e402781e51ea9071e01c81c7074e43120e3c02b1bf2009c0d4c2a516fe0a241698213080a0f720bbc293015500e601c812f8c3e181a07ac64d0c9603d203cc0790226433a01cc04f0071049e2d685b1210d03d6883916d00f245ca02ec80717c500e602e803901ea009c11783c90fea1d24326812713361b6c769412780ea049a07ac02713360db43a4405d807207ec1e487cf0c9a192c4589172807304bc01c802702ee017407a81a38c963fc20bbc9e71fcd05864c68967202d04be01c8955064e0db407a807522663cfc873864d07ca44c409790230346225a097c07505b20ef202ec64d0e9100e601c814b004e0f2402e8161038e48ec0d48325085e009c5b081ef0e7222e40bb8165009a08c409782d3058620144248b771f4d08c62ba80750fe240320e3c16100ba009c4c890b282ff0cec0bf4161846201740b08113007210bc013804d16c207bc2fe81c70a6227bc7db41c7879248ec4fc81c7203508c60b0805d0072044c7958575085e052c01383c924762d840f7808f03521ce419288b902ee1dfc8098897025e126c87582d311421d0a0e3c49b0c9627bc2888aa682c300e40a58027079248ec11881a880bb00e403a802700ba1a6c8fc85110a62126c11c849f038e3c848689009214a192c23b81a105b2058423041c7893e052c1db9107038e1c5446b405d807210bc0a5802707920a448678079214a017491d8b61035207bc19287390f4a22e2148c039085e052c01383c9022648ec5b081a903de0c9439c88b90ace08c424f8f310efe405c29889ef220d08c6462817f85121a0201cc30b052200e415c87f502ca01d401383c90db63a64093c47902fd00e6148803905721fd40898fb6807300e414882b902960b8c14982310756059409386f3004e1cec344875103de0a2419a8257094e0d6c2d586a88573009c4bf8748852300e47e08075004e0a448f290d0852301d41e48113045e009c8f2910705c60a4c11883ab0d121b6c4ae82a505122dfc19a8ec909360b4c10984a708f20f742b3884908bd00e6185802707921a3430b82910d1a129402683c90c2e1fd447380390572406a252c075095a12948f2903c894b0b7425244ada3ca45c2252c3c90c2e1294325834b17123d8403c910702d60a245bf821307b91296366807523ca1c547b04291804e0a443a485750c963d0c81387e722750a4679f8291168d127e8738113215d123e22187a906263404179448597d62072241c40b05bd055e03a8156832f065c0c0447b80de0612239c08f02b1115e03785ea85bf1b348ff82df188a19b439f4455803236821b5ce8f00de42b2130c2dd09c22bc4062410f85b2158439f850d0c1e138433987630f6245ec087820306d60a6c130444b88f227b43eb44398c9217b2219cd7503820e1436b43e5865e0f92215c767190510a676286491d81107e324912688070b4c1f5c7bd05850f963de91b487bb1f8c40281e10afe0b0a1ecc64b0edd0f3e19785a287870b6c1e0c50d17ce13821dec1a1065e15e43e2438d85de04ca1b6c64b0c9a44f2181c64518aa0b14440426186860c0c13043618c96193486f434d80de39321a5c64b143a185a141cf2511363c6a118c0ab050608c2196cb5b07a90bee1e4885e845b0b4c11640c980d60322093c5f3024d0bb604788a8825f00c409742118b720842146c5e7071909360028850849318841a5421d80de21da10ac36110f1044e0ee803881f7186c219405387920a7c29886930886014c2b1803c80f300e403c808b809e3c8403983ad0c964342027c3c9108e131c1a6828f005a19dc067825909de013c04580fa80f300e403c90af2176007c08982211e42066641e90d082270cfc01d807507d501e601c90bb0072344c37a811321a60b6c03c8f21094601cc16d86cf0c8a1db40b582a1235222cc3f7851f236a315410e862d06da1aea03cc0790072007c110819d067e381401d8b9900ea1f42089c0790072434432586730c1e06640b5821f1e42067470240898c96092203cc039003e3e84047803901123e8c0b28f9d00f2293408980750aea00e4047800f0cca2f7a089c1131f3d07ae2e390d280f302240478039020203fc1268165030e01e410a81eb00e63c6c1de8b5f00a23c9c27f82750d3d085601c82151e39093608080ff007201e4790821580e607aa089c3c116bd0226047800f0c4a00e40fc80891db612cc0b587ef18aa2f7a044c08f001e00e46e88079149a01d420287ef0ef22f7a03cc101130e03fa01cc089007201e47f04089822600e400f8fd6807300e400f824d051a085404480790072044c2ba808f001e088491d832523ae3faa146c03900f202241468bc50436023c007828f044248ec12c83251fa6097c8da91b103c10a365e28fce850315d4124c331165a46e2121c08f1445085600f807901123f64047800f07e60b6c91540898502044c01c807901120a0410a8243030e272c7bf8405098601bc73642438072))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc461854d0c1e1a841e98793235e0b5c16c82d523a6233445f8b4f145a0b2415e829909ae1c342e5852510d24a84411813503a601020fcc447007237820d6c2db0a7a044c2238039071a378a041cfc7011600f4089808303f2086462a87ef0fda1e5c8e9816b2352302c1638edf1f9231ac516853f0a2214742038409081610b412780450b2e06b409a41f9807a111c01c804f03b7044c710864d101236f2041c03d088e00e40fc81db009e044c62a87ef23fe05ac0998f46807b0c9c041808b079200f401680310c3249dc0fec1fd0462183a0fed1d302d63ce479b80931de500f6193808303fa00f4118c64d1f7500f604584470072183c3a491d3007605ac7dc8fbb1dba28b42e885110a3a10b401e8f7483fb0c2c04141a980e604be24c89c281070c9c09781a903fa3ed4016808283fb013c0418f3300e64794886408388321c240418edc83530c9c0278f2b00e60614875415380ea2662097c44700720c9c6e9408380e6020a07ac16b1dbd020e20287ad00061b843f1888f059220bc3c9822308322b6460b80430c5e020c45181528117022c015c04f1dca00ac2f4807301ea086420287ef18aa05447f2411d85b207f207ac07303f2111c01c83af025d00ae2f4802b009e044c223803901ea08c46e140f5822607e431283c900e605ac3f187ef0352086462a8257117e07f416c82bd070e00c407a864d06961a2c8ba40f5975603d423b83070d1604720fec7ef03fa09d41ee425787921e720d4c07303f2111c01c812f13c2386a07ac62516e6251450e402b8056013c07a8113035208c67b2864d07e106a6089807304620eb207ac4470072376a015c0f500e60c9c01540f5835203d41d641a9888e00e4019828916fe0a9450782d30562095c0abc32507d505160378608825f384c0898e3a823b441c2b0917080d30ccc12a402b809e3cc2013c02b004e0f2401c8f8f023a005409784270c4608941b385b300d104be08e802b00723e3c097801505f6023c11780fd20421dbc8938649048644aa097c11d03ba00e417d808f045e051208ec12f00723e8401c811d004e0f240ab822f0db606a41418fdd248e3f62141c1131cd23f7c3628fda8353009c1e4822f0db606a47ec8e69217a10ac77141a985b6086c734878102d3013c771415780723efa08ec039249501a60ac8068807304bc01c4069892a180c2768344807301a4117802707921edc0d4806902ae047401c8169034719340d14169804e0f2411786db0506009c22b8e6d1ce61a6c288816885070a0c730806f08f216347d542838d9a47fc307816b23a607e4524828300de11e458e42839c8e39cc72e8a2d00a6144424741a9823a06a4118c64d1fcd06a6404804f1dc9055e034802b00760f24117885e821f043c404411d80d208bc01383c90f6e00e40348113045e009c1e486db023a01bc730411d82260eb4087c64b1f4d01a608e81570072043c00a836d004e01a40d483c9046201cc0378627052108c61e48fc91246004404782930c4e08c481341a983ba06a489980fd0c9a189c811410f823a043c14182cb05c63f02165c02707921b6c9108fc2850704741b6810f023a0a0c16582e385c601cc037804f1ca10b8e7e1869b23f2144424d88a51f910b2e4698eac8507055c087811d00720f2420e89591f823f0c35091cd0d3610c42ec8511227e0b7c815410f823a055c01c810f06da3f04165836b05060d6c0c242838c1e20b4339917b0d42473401383c9083a1b6c17190b7200615cc31b85d105b2080448884ff0816138410980730d160a0c162841506e61aaa1b5c60f1f820e9c1b5816b112e014c24d8f471ca201bc21143a7879210741b5c67322f60b8c859410f8072055c08e8fc107920db4339860f22f6043c1d6835b80de3992087c41d05c6400c68390b50a3a05ac08742e394923dda165c0270792023c36d82cb0c961b341718a1906d50b8e0c282cb804e0f2404786db1cde01bc1d6864d050e42da15ccac914590a46728829f1ced0476148811c85273ac41ec8e76852300e40ab80270792023c3db8113011e009c1e486db1d1e06bc19f825f175e1844325847d0e1e20cc46c41a9804e0f243db90ae82af00e4015803b20de01a47418157035241dc839823188fa16320d4c3c90352005491d907505b608c211cc17504b908c62be83c0835307745e84069804e0f2423986da807306a4193803900d1071e731806f114a3eea034c027079208bc36d8fb3023a013c26e8e6300d23eea0d4c3271f5901a6326857308f2112c5d880688073013c01c832701cb192c7db4039811e009c1e483270db600e426e91e51f5900e601383c9011e1b6c737845721d500ae09780e5140200ac01c8fdc8057013c0d480390056071c1188027079208bc36d80e501ae3e8400a82db005619144cc82c50fde1a5a118c11304721a6c288823105b63f7211cc027079208bc36d82391d8601b41654239804e0f2411786db009e0b6c06b83e502263d74762863922cd08c62ce8fde838f03941e487d9035200e40159129038e42b4118899b083e44aa118c0390352039489482db079249dc1e7912a838f0b6c089912b065e16748da85110ffe1a6c8bd91c322490516872818f2159039601c81a901ca05140898027011e0f2436d86190852013c31d8767038e07be50e864922cd071e3f1821b16a6) (q (ReplayFast.packedGroup 6 0x8dc07c8d6502e21aa4321888301310d6e144825d029a00145ce83d1041a3b1c2828737012a2ca407c817106b62572054c09d00b20c2c144825d06720c945ce825f029a00bc24b83d1041a0f2c47680e3058a474c0548301046609cc05580950dde159c6b28b690d5102a6054834c86b713c404c434d869a376a054c06b0796183c41c87970e021fa4054835b14761f621a6c3cb069a0c0430787011bc10d3630787011bc205446ea80c31bb90d2e1e5809d061601ac1a5830101c60d343f483650e020d9c324912f049a3b221b3d133049a3b321b2c3650c923b44126913a86cb44fc1268ed4869b0d3438086c91c750d3672286491c850d2e04e830b00d60f2c07188390f2e0d2c3f480a9069a0d6c3808ec7049a44b21a6c1510fb20d3489c435b9d9e093489b434b9bb620e41e5809d0e020d2c71f8e410fb20d363248a1c869705340178289013a37840a882b512ba126c4cb89f510b1088e5b580588153088c20b80430152265a1a2c76515b2088c20b80a90e950b7e32682df1e050cc635091a90d3a46bc25d43278fd2038a185c78d01c50c1e209883b105e271213cc8df0a962a6a128c2c704a1020620988df0f1e02020b6c0751bf23be40268f3c80b305b476c816d00b20534017830682db02741988059029a00bc006809d0616373c7c88f8b173a038c12f883902da114c7c98301124101660a6809d064e016401d802f1dae3b945048ee280b30c9c76c814d064e02740178ed71b663b9428d8b9d04f2097c03680591c8e02fc7734327813a0c9c198c30b00750c9e0a6809d064e00bc6e78f711f22146c5ce80e304be1e3402c83bb017e3e4a193c09d06172a5c07143079dae3b940268ede85f7128c399884b0ef615d427f845f1362277215fcf0f00da395a04ec09d057d0bd603e802685c729a412e42df805e053216ac5730c9a01cc0b589c3119e126c1448395078a0972165c3d1012a2e7204ec327013a3b8213cc99901c5089e012814c813b0274107c16b01c71f8c40284ba813b0c9c7e5820f064e027412680e3044e04d613c81651f79038e04e8327041e093407183cb1f1a1b1c7e68fbd1bae1cdc28283d105122e7409a814d01f2097412f8f79000a0b2c0b2809485970c942b3865f14f602647e9847106021f7c7e74095812a11b2071cfd500e2052c7e684a91f7a00bc0b28715080a1b5442e88050f82038a126c3cb091a0b8416387cb04a20b2c236824d02e229aa165c3cb091a0b8416387cb04a211b412685d71b29025604a817c841f083c1938e6684670ec417a8232841f01ac1448b9d04ba097c20283250fc6201410742c988321e5c416804300f6305a071c32f0aee47ec16180e302cd0b1e0478532813b083404e82bf864e3e7a152c06b171502761938549054a3ef404e817f1dc2375c7c68071080a1c547e887e3105e2bd47e78c1715b2196436642a59f7a0afc0bf8e670b3e0a940a5813509510afe0bf8fcb1dc2375c23c872f1fa105fe144817f04b90a965b5803a826b00bc2828289026a283a14cc41120890a4e3ed8c16832f022c89140e98b0203a40cb42918d7e22bc339428395c22a4a140c51b0c1e13cc41c828082db0fd456c40ed82da03b2140c4ff1b0a091a135c06f11bd095e2d68098849f03ac009805e84631b9c0554227804a197210dd17b0b8d08262d8858a83fb139c20d41f980e60d320f8c4b90ffe215429682be83b709ac12c41c7964e27420d6c075011e001c140417791e626b209ac36502ed02260478007011104ce37c87fc823b479c173894881cf15cc0738b2d0661035609e852b0885027606a809c81c70b4c39a40a590ba07c2049c3791c19020e30791d30a361b7c0e540418826198c307403d882e19c201cc04f1e5500ce2238039007a00cc0898093014a01043268e4513fa272c0b58f6e808302940498033022600f4045804100e6020c002802d15ae3dbc27f80e318d5020e0378969110a39c2020c00310ba212c0208005172e2b5c23884ff010501062128b3316ae144424d8040814b00cc089844700720b6c052864d0a7a378a052c0330126044c01e808b1012029410c8c55075a1fbc03791d3023a0014016803115ae13fc6458c6b1e0504764b48b33110a14445168e72814b022c0198809007a024c30d8425088e00e41d6806f014a00b40188db50a3a0b7a052c969110a27f46d440938066044c049864d1fe6193416d853d0226111c01c8e410436013c6e589e918a9024e0198093014a00b401883ad00e63da41048f00814b024c019803d07920eb403a806f1fd6159416c8cdf0022006c73840938066202416d84470072013c4af850c810713e4230851109364872019c093006200b4019808b010607f2049c03d0126073400d8b3316ae126c288808301160c9c0e340938126020c052811d0c9a013c79c411d8116183c8e98fbb145a144440d8edc814b01cc0018093010604cc7dd4093814a020e2a4803c808313e423084ff08e2089a01ec08b07de00f4041802d0062024c08e81f90432044c0208f6f208e01cc37d411d888e00e416d853d0226378c32683ad00e636ca049c083006200b401e808b088e00e40498e1f1e8a40a410c816b0239024e0168113088e00e40ed821918aa1fbc8e9816b1686024c7a34083807a044c04583ef010606b40fc8ff3008307b428082190c9a) (ReplayFast.packedGroup 6 0x75e23c83fe83a701cc0378e58839f183411c41a58dee45ec1814199851e09643478b23030b293c1b18b2881bb192c06e4177800219ea0b8c2a5057d054e00083db04b105060368660808f011c12c4139843238ca096c067142e4632093c0010eee043e12e8269067202aa074c3a901d10426010814081c30f3424240bf933e02fa06cc555058d02c6010824e80670774019402b83ba00aa053c013024d029601290a4813b111c013402587c6009204cc1d3259501e676d80791f3e01f40878fa0812b15cc001812f10ba212c002812d08c5024e530843280f3009404990a5012a1a3400f90c5094601cc03c8b23084242ba04ad0a5012a42bc0cc8095215e435404c925721a60b6c21c90d081332ad40a98b88812b0f1c30f8095218a200c3f788050fb207aa04ac61f24ae434c16d8b3710720264205899709360b8404a40998c3e1af404ac7671d29024e04980251f35024e0498095013201cc2518549013a47a406c90b4813b111c2ba803b00a209d407090b503a2437204cc093012a111c07184a30211025604a81770139025606c8151088e02c2049c093003e3e82049c09302724334865851905b60bbc42e88b709fa1afc38187070b45024e04c8fa10d1610f41f780250796495c2b8830102e2141439b80a500e209240bf8185012a1d4c0498411006e1fa410f824b087e03e43f781ff014e25aa0c2c68b0c1e17b439882d30a221b5c3698d11046105fe1998b1282e302940358e8f163e3a6c74c81538c92030a052c0030bb620bc04a8753173610441c4409982a2187c09c90cb05b60bbc59b80a50036026209cca271f5104268f3851107720b4c0b58b3681c7159c2ba82e9034901063248040818f008c06340b1a16e2004856409d9002438204cc7671d25025685b86492165024e0b8830d0c92024c80840818a42120c13240598e660c1a01ed22d08d613ec24381d6804b00f402c814d005e3bc40128db900b200f47908059010200f478f809d141200ec28d828916d6097479483250ae628b454d8a7b10aa07e4793918301322c247914081807a0164790803d00b2020478d814d005e3bc404e80b111ba3c8a040c14d007a0164790809d00b20a2412e8325007a3c940178ef102123c9c04081531e510206184861b0e8d00f604e8059010200f40cc809d00b2020401e8139012a1f4c0a6800d004a073c071830102fd038e071900682ff104c28d83bf218e05c432d40e39002404204ac09d00b20a24040803d02720534017802504ba073c192841305d6432c07190068103020404e8059007a0534144802f004a097419280952012381420980e321a605fc04c8e9505f243420bfc7a720a2159c2a28f0c81c7148437e8c24812b0534012802f173a0f4410683cb0162379404a8301201d025620987270a32114c3388ff5106e01ac8e68e7509fa159c04a40b18512097419283cb021212da040c09d00b200f409c80e3029a0f441448497005e0094518825d02fe0d0404081850162404480580c30c9240320c2d0d5219e030c32490d081630a240bf814d004a2e7424b83d1041a02c403588dd1c0e3a5c4808505012a13fc17280ab1aca082c37383968163000c13c883b153e381a040c25d064a0fbc29c81852012402c8078de50a3210440588080830b0fbc0c290d321b2382c9268279082202c655580b1164106160848c251c0a1fa4402417f87420e8c6808a38807b016409c80e3013a42bc85b8801215a053401e802f2162400c1e5828904ba0c9408483012169042608489d0807b42dc0a6800b005e00948018dff0a361dac20b803d2096255c035856705963a3a09cc13904ce00340a6413996d604e4071809d00b200ec0c2871510760664184817e830b01c48568185216506660cc90c482ff03648638835219504e6071809d00b22dac0a6802f051205fc184813901be0ad4124895d00e2126c107828b03f6434a107d003097e37920fdc04d051626ba09cc28904ba1c743908675187604e20f7d26d12b9038e11380e282e30d8486686492191038e071854902e2093404e8059218a3a14385417181c61524126809d00b20534144802f04ba0c940b881cf03de006c03984a305f60b5440a803b21c2026486d41ef82a2432a0e7ce0d1c0611246f241718a320a8486690c9200e192413e41538c92020a071c549013a01640a9806b1d36038c8d48e990c920d420a9c09d0f1a2014071c289092e2e7412e8273064a1ee443882c2816b000c05240b382a6183a02cc22700b1026614484970a0a097419c8098814b20ec05240a9886a073a04cc2e5121202aa02cc0a90132016404e8b6b0662193416f81871ec902a6054805916d60cc404c863b0132027405983271e8e19247a140b39b9619246e340a9813202747728ee302a23bac38080e28133083c04e8223013202a47eb8289173a097c0a6802f001a0f4407188390f1a02cc0a887d9060202d41a28bd2816b37a470c865b1c5d02ce1f7853901663f72054cb9d04be0534017800d01c620e43c680a9068a05c405a81fa82e31f6418081ee816b0a241e883ef0a7202cc8b5864922d102ce28c8cb7016a02cc53f40a99c6a1924718409980b20f2c04e83ef0696053410683d10512125c5ce8005005e097412f832506720c2c035834d068a02a41ad8619060208cc476827301560b1439b80950dde))) (q (ReplayFast.packedGroup 6 0x3f241288e73014201f407d83cb00f23bb47ea806b144e3fcc14383011fd9028605080fb0471028607d80670142088414784c1174605541a081bd06b908e615a82391fb503ee133802501f60f2c45841578802055a133c0fb0a9208f4010810b1f5a08f476e8f8900fa08f41e58faf0e662ab41338fb4847b002400f40fb84d209ac07d8015802a08f207dc0fb04d6002413c426984d609a45e087ea853341943258f8e84d309ac19a829304d21dd207dc26b080203ec0abc293031503ee13580fb04562e741448b6b041609bc12e82d301ae055a149c3350c1503ee1f1826b001203ec13cce110c963852135c241030b044c0c28fa08497008c17381248483009411fc0e51f6108ee79a864b1e5d068e4778103120d049e0c28113001201e4223828f00a2049a0c2c1a3030a00240898079009e3e7a0c2c0090346044c32590d10346044c00480790c96111c4d4828f04422e8c0288325067600ec2ba91d721ba1d3452781850cf61a1c24d82730e0a479a11cc64d1fe108de004821f809e01e2108c1131f09081e25e8585245907d63b38ee483e719247f141cf804201e20aac4c1129900861478221152a019c260815513e6008450a412d825a005c03341c78c06138c19541bb856204220d9c68b101d06ae79b806b1d51054e74e806b1e5504a610b8676824f046c01d40c98ae6436a053c27b014e04a42c540c786ae1222023c6730a1a460c8bd82130406173c13a840b0d710026257800880831044598845d148623e42e4853f099a11fc291402d8bbe1014738806b1dd50026016807d005a06cc020800903560f34016804705963f32023c0090c420b24136823b002a08f411a8009002a08f4016862105921f24136804703ea090416283cb0c2e0004348817704ba190c24d832508162382023c1b30012005411e802d0c420b243e4826d0356031c09380010cf6126c22e864904f239cc7f981c71fcd00260d9802d001201067e88fef144e3f8a004c1ab0366011c00480411faa0a847e94041805a03245138fe70082376a064cff300823782023c1ab036600b40dd868d0c52011c0a980c91fa611641fd40c9805a289c7388de11fd6032477541bb8376399c6eb8fcf1faa12043248292837700b412a86491fe6289c7f340c7805a3f8401a8fe11efe059406341ab836606ac0168fbd1f8e289c7e041ab828e00b20a9c2991fc9053e197824a828f00f4346814704da09a407b848b090e00743108235059a2ed418f86ab0a1607641c984c4807b051c13680f70916121c00e803d047e053a01ec0f70422051c136848b090e188401e84bd072607640d583770d520b340a941b3805a05a63109256829f1f240a740a9890e0764054414f82ee12f41c981d9086903ee31081ce80bb05d4069404782aa1304110828f06e219ea016c4af005a01740d980471cd203ec7df860900d605a202ec4af005a3f2c0238fdb1cd201747df81bb046e053c00a8dd883773f6c00482b4829f0a94023405d805a01747e54047895e00b47ec8e69008e009c6ec81b30c1e0eb40a7821f003a3efa0d9cfdb13360ad20a7c3c90c421dbc1d68f7b0d0a00c435a8010808f00b47ec8e691fb618847e5805d09263efc240841113b2290c41382b5029e0be400a823d008e3b8a0a7cfcb1fb23efc2088621087e37644938347245501761e3802d0c421f647eb83991fb900b62578621029e0f2402e802d1cde3f147f1806f08f2000c42581a524ee3fc20d2c64d036500b60a7805d08f618841e492770c9639947358e730c121c2430780730816474c723802d0ba101760a7805d1cde01bc0d285151fdd017600e847b0c961884366805d0a2a39c20a7c1bb03e639bc7e28fd100de116c7f48405029e0fec7f741f38376192c0f9823908fa08e403782070c960a7c2ed826b1bb60054152c20904c90a7e11c82071f8225b40048fc88473081c3258e65057e1f3c00a82091cbd081e163847d058e01bc32582070bb62ae47f04207858e01bc32585db1f8106ee31083c703763f447f18399134d06ee32581bb03e7234c73341bb847211f4325801d078e1884103876f0d9a0a9400140fb803a22b42128527172e142c2d380fb0a6e114490e412981d6008426481ba80131a343108617001208fc0f981290469053e310814e839f00540e7414f8fb2053c30a80090c421b8c11f82cf0da21f243bb4209847e08241134047808e07ce13487b903e5073e11d823d008f011c13681ce808f011c0fb4239878e18843ec8238847b08f45da42398c9600741e3862105aa0e643b7818d02c639f4746829f04710b5631083c31d950a96342806f05490b2e09a80351ef2031e00a80c6859308ec00a825904b630742c881f6858f39946688e6c854b397454882a4857f39bc6d5858f1cc90ad63258a32854b464c72342a18c92177a050c0a108dd0a660b883fa851718440ac42799f3219247ca42658d9a0eb4593806f1f1d095630780c30fd23772127c0eb00420a5c06581b912dd09366188c3907d9092e2bb87fc849305945c642399cb60e6472b421f843e0b2211bc7db0f0908ce039806f1cb508c676686491d91089e000810e84470b64222420f84d207cc1558254841309b45dc40d781ae08747c741fd871e060c0bd8759041107ee4e081fd09a1043e087825883f300043ab81770d3219d20f5c2992069) (q (ReplayFast.packedGroup 6 0xadc29a80d11369024e18f83210161011e0748f8303e60bdc1e48539008e03bc7e94047803e0f1c1e483cb229e458489882d90c12011c0398f6280a3007c0f983c900a214e417b8093019e03a47c180a7229e0b6402340a787920f2c077915b228e0b642b980a7123d03be28d82d9123903a600f85de819f014404981f305ee0f2429c80cf123a007c1e483cb01d203bc0848519075a40b40398ef682130f1c1e483cb205e408c77d903700e6128c0e8903c81df007c1e483cb0a4214748a088091e9503a600f83c7079603a40778f6322c21bb489840ef803e0f1c1e483cb0a3644847a886ed228d03a61e483cb20663c04823903f100240e2067c3c907960b6c22082d902c240cc7808801208d024e0338093019e031c4a940cf8126019c1cf80ee8127019c075800d012606e414b80ca8127019c075800d0126031c067409380ce03ac0068013038e019c049800f078e0f2c1d5859301d21242049c067012606ec0554093878e0f2c009878b091216ec0c98109049e02ac8f684b5092101460068175012605b403c80eb019606e402881f305e203ac0078013047505b6049817503e600340078013022605b407580cb03720bc411dc24104761414055416d82ea050c089809302ea18541e48013017205b411f81db015509060fe819504ad07f630a83cb03f908fe00786150796064c0bd817d06aa027c2d681fd8b16195c2ea86d682db18541e480b90226024c0ba800f07960ce40fe409382ea05b4033809282db003430a83c901d6254c065820b0bee1782049c175079600ec00f816d0c2a024c1e483cb04f61ac40a1825d17460d041c086d10dae155c29a85dd047e198440f423f922e242c48f893b12660b641ba4175818e019c11f817f0001031e009817504e2031c12d423f84ea08fc1388000847f0f2c01d816d04b61a541a9823e82db0f1c1e5807102d908fe3e88079079600ec1e5827b047e301c0ef423f803e0f1c1e5860912a908ee0c9839d0911050e12e8ba304b20dec0a141df9232243c0ef8912846308c411cc313062202c2118c37b00261e8c0558355091108ae075800d06a608a42c88975015508a618c83170161082e006820a843b007c3e7420b87060e1406541ff803e20220f9c613031e00920f7c34909b1079e00f86088333007c3394185803e1a720afc01f0c1d057600f855c82af007c004807902ca183c366815707960de450c84750059055e00f800900f21b3450c82850bbe3b8c77382c51dd613ac0f64155803e0fc2061c01f0185050600f8140823f007c142411b803e190208ac01f0c4d03ee00f863c81f3007c33040e5803e046a05fc01f1661019e004811300f1016600f83ac8097002401d40398072438a017c03300f1008e7d981651f59007e00f80250096055c011800515fd008e0a6801f804600bc01b806700b2012c00f802f021602fc03e854921c502fe00f8059017e3cac82d90e700e20164025801f005e000c2028727146a201487685110d1e1d1c3a6839b07720b4c1618325131d02fe2a4804a80b300bc025801f0216008c01b806700fa3e247d780591db9012e00f802f009602fa03fc289092e0b8c060401f805e01fc03e8add005e01f403f8009003e3f5205ac0670e6e1414246801b01f2045203fc02f004601fc4e587e9016a0024017801f04d23f2205ac02f004600dc033807f016a1cdc282848d0036218407c846d0136197c12f81e704b902d60178023006e019c03f89cb080a02d407286490012007c766870102a23b52072c649005e002400f806b1dd902d603f802f004600dc03389cb080a02d4737806b1dd102d60178023006e019c03f87370a0a123400d82e101f2026c0c8849b04be1d9450e407f801200bc011803700ce01e2017c239023e00bc051807f16d60a243a780d704ba2e8c192833b0452055203fc0fb047d00be11c811f01ca03ec011802f21fe08ec14789a9009e014413790f105323a8403686e123321e148728623003a066488080b521f900be11c811f01ca2dac1f182890e9e035c12e814d01820c94017874d080a3be403f8f5a81cb08e408f80e508022dac1f182890e9e087424b825d046a0c9411581558806082a072c0fb01c9047e12080fb847200240c2402381f6008c11c40c1804a2e74144825d02ba047c1ca40a18e9e0092011c023014203ec05fcfb70c923eea050c0fb0097009401ac401173a0a2401a825d0bea12f40ae81ee806b00945ce828904ba05740af8d110f9220fc3ad40238096008c01a81550c9201f41e58fd11cde289c13c83011fdd00d601a826702aa19241e5804b02ca1b047c0404b83e6055201ac1550c9200d47f1402384d608c400480a102aa192413380fb002e02fc30d8191169610dc243848b09fe012c1288287004603045b7846912b6084c156839304ea48b40ff85670fde474c20291db02e10a1e0aa86491f01094659c8ee90ece39ba118c28704f2002405081550c9201e41188f8105b20fcc7f4423181420554324826701f63f14011825104610a1e00480a100fa0554324826700f209e41438f81004609ac1288e6e850f298c8ea4279814205543248fe9001201e454287671dd109ae0aa82698c923f12133c1550c92377a0aac0fb1fce01f407d8fd50012028407d80790796298c5138155154220320aac009014203ec6f18f850046) (ReplayFast.packedGroup 6 0x144006813b06260c8409f806323761b4a006c04703e63ecc1e581f3008e016c7d883c71dba01841e4800d21c62004877400d879607cc023805b1f623b740008061001a0f24009805508160194188805f01de018a02ac2eb1f5d014602381f300b63b740008061001a0f1c1e483cb0026015c028813b04fe017c032840b011a021c1eb882b239a01547d88c6b1b2643ec28c9116811b007c87990fd09460cb423b9106810f13d47d78fbb07fa3ec202fc00107420c7c0b0809a80ab004c00081090c2a014417386d3056e04ec02d807900aa0e84030800d001e05841918179058a065402f84a10301014602d800107420184023800d0c2a0f2400980630212014404382b70a6a03442ac816100c9021e1e383c912f226140098001008e018402d806302121854309830f0d5501460098001008e018402d805500c60424006800f078e185430986d306220144187831300ca05f40ca83290d55018e0f983c905ee14e4233891d079207cc23385391eea0ea41d0800d078e1854309808700c60c5c18c88ef00ca040c48381c90be20ca439e8aec810f00341e383c9063e0c84377808680c70f2423385391eea0f1c30a861301621a9c2da850f0be6157c0e481a280b700041d880610c2a184c4d482210456024c17f40578002018402381f30792015c07580a70a72016a02bc04700c2000403c806300aa015c1d883a10c2a184c009808d00be077c18f81a7054e1a9a02fc00d078e18543098013062e0c6c02f806501e6025c04f8195069e0ca43524097878e185430983cb177e12442d986a4811b23c417e83b107420034007803704a6023448b80bb07660c6c02f890f123e24dc10a829b06de15440be8277162a1fec0e48d97020204da046c00d078e18541e4861305fe1bbc18f80878de21bfa031c6150c260c8418c831d05fe077a02bc1f3001e18541e4801304b6060c0c0808d00ae04ec18981190172016e233893480af003430a861300be0c7c18b82fe80ab00041d483a100c2011c0f9800d001e0f2c01d827b11760d04110825d00ae04ec478812500aa0c3c48c40579dba3dd40e08d6080ab011c03083cb03e622ec13d800107520e841a0892506860f1c17e801300ee00dc098805711fa01547d98fad1f763ec44328fb680af0b141d4869507420d041e581f3117609ec006819b00be0c4447d40018a0a07cc023806300c20f2c45d827b0076004c03b8037000209c45d1813d04b60df403c835706a624e404b88fd1232077c2d4805b00ae24a4478854f060a07ba000c0ab001a000412e8143015a0e0448581770cea13943fb81f3001e0f241e58edd099606842ee8da71ee9018e0bf8505000227ac055406180c2167c282823480c30184009806300c204ec0438311062a0c3c006801300ca0f1c30980b10ab6113a058c6150c261aaa043c13b07620e84006800f0792004c095886b096224142fd8557019d018e30a82e70212204a030c59f00c2141411a83210632021a030c59f00c208d4006801301e21ee402f4061808e07cc7ba80631dba18541e483cb00260e8405880610076068406385110a7204243a6822d0da1031e1e4820508ce241a030c063074202c41d8800d001e0f1c00981af067e05ec10a819500be0184194831f034d02c630a81c10722072419f858680c7011c0f983c900c60e841148093047203347ba80a70a72119c48e808701620ed447782450206466c48389870389021e1e38613027e113a031c0c703b6021a023c04700c603ac066c2210a0a0a4c118813b0126033451080fa81d70a3c07591a709b6134209ec3a9018e2e8a07dc0b1076a0f1c30a83c90e9a0f8456386d0819b03ac0f9800d001e02c41da80cd235a04ac04d820b05e5033600681bf0c660332031c06301f6007c2ef801f0c1e05ac77540fb803e0f2c33986cd100e086c7ee40ad974609741bf80aa81370034007813b062204aa031c063073e0e84168809b00c60e841cf81f91125026e031889300ce185430986e305fd018e02380130136018c05680fb027a27c207dc09b04b2097c07d416d803e259207dc2c501f601e209ec2e70276042441240ad813609640318047001a0f1c30a83c9002609c405582e702760424369852b02c21bfa031c067001a0f1c30a861300260eac1d880f1015a070c1588063236e0b441948d48815b03c41d883ab015a003430a8613002611a437285f8815b004c078809707620eac03383c70c2a184c16885b7069e1ab204dc047001a0f1c1e48013015a03c415482ab055e017c031809b027a045c16040ad815a011c0f980ab04e2004c5898357013e0d4c1ac800d001e0f1c30a861302da1ab41f381e882db02ac589835906a61a9a0b0c3b1078e18543098317034e1a9c2da8984815b011c30a801302120b9c369852b00ce003c09d824b056e184c05681fd0b5e048e2d58aec815b011c09d8275001a004c056812300bd02b600786150c26004c07980ad032a0604129809f0b6616e457641238426007c1e940518c2a048a023c01300a2011c084800d01de0c3c189831100ca058430a86130ab61aaa0b0c01301de0c4c006831100be03cc032830f078e0f2421d83c70ad503be0778109801a0f1c1e4831f06421bac37486fe81df0ec41d0800d0c2a0f2436982b712f214d42ac80cf8aa6069c0bc40a78c2a0f2404982390da6)))) (q (q (ReplayFast.packedGroup 6 0x146073800b000e073400480d900a23e7a06cc01f002602fe28d816c80a3014427f8b4b0026002c00381cd05b214f46eb40518016001c0e6801f01b201447e980bf036618dc7e54051803e014400940e78026040407f8007011e102c12383e901ce121c10381d881cf091c27f80d90016001c0e68fcb003e004c12384ff01b2023c00383e908e2002c0e682d9024e3f54635885710ba211440381a5058601cc192833c81b3004c0ca801e817f00247cf81131fa9029600f8187002502360058007066e0092044c1ff1db902060098149003d017608a8012803f00ac1068013131a007c02e8fb307e63f8202ec20d1f6600247d1401f803e002c003805d1f8207347e6405d82c6007e090801f00263e8c16c800f07e63f8404780810fb23f9200fc01307de040407f820d0012007c873802b08ce02fc004820d220a001c104402b811e476200fc20d0a92023c00787d902b200f475181931f61004e009802b01fa3e4402e80131f8204cc0048013001e08bc7e68fa3192a32647f181131fce0cbc0468fe5003e0c047f0405d8056004c07e8f91002602247e6805d01b2004c0a08e6a80bb039c052802b01fa002401d8013218a01d403c800b024e08844d4893106aa0d041d081bd00ba126c06340a581ce004c106802b01fa41840c680a48267004c090c20d1f65039e01580fd03ba00ec07280131fad022604480e70056004c07e81d5196205c402c40e78012004c01580fd0076025e0728fd681130834065802b0026083407e9061031a022a009c09701ce0d7c009813702660834853401382660834009809701ce07547d88089005603f404b80e700260754239803a81cf04dc099802b000e004c04b820d01fa023c00580e7004e3ec40a7816f1d0237bc832847d02423b7431f813f04be22ec5ae877682df025c10680e70266068a0a7c097002600ac03c81219036131c09082ec826f004c03e81dd0266025c106808f000e3ec409b814e8267004c03e8097005604cc009802b000e025c2938fd9001205ec10f4133801203f40b7803a812f00ac009809700fa0594004821f022603f401d893d02ca04cc03a8fbe82670594005812f1f7d039e03e8012812f08340b280130056025c84f80fd20b643ac04781591d3a268c065c07d1f61025e106801301230594005807d00723ec2009c20d01ce0684004809100f2004c11083250042039c0b2808f001e025c856857523ae1f6485a40978012024403c80130042039c047800f000e1eac04b80750fb2432a04bc0090026024404780070f5601e411083250042039c0078097219648ec06540978012004c048807904420c9401080e7024e032a048c0e70166044c00980e702ca02447df8a2702ca023c05880b91f8e3f2490f8577065e026c09980968123044c047817301b23f7c2bb832f23ae024405c417382e60504734409181223f720b9c113144e0504739808f028202e40488e7081cf004c0b980090056039c0e7805f02e6003c66f817b0602281a073c00901cd05ce106849c829f00ac073c0fd0075032e004808f000e240c8eb81370d9e433404890ca8027222409a80eb01963b842aa80131ccd032e0b78fca81231a2c0a7402b81ce00ac0dd809101964084117902c8197024401581bb0016032c03a81ad203e065c2ba812e82c705941178fcc81970244065822f0491032e0158f76812300ac7bb81bb02ca40dc07c8075035100ae07f81bb1ef605d40058007029a00ac0048209203100ae047800b000e00ac4d48221051e0d540b988db01960a8c26482b304e602440ec83ec805700ac047800702c63b5a0bac02b0c4a05d476b800b000e26a4110828f130e0ce40b988db01960a8c26482b324da19d40a8875a805700ac073c009041a3dd2034c26d00d100ae015821f200900ae1068f75037608447bd800b000e06fc047802b0172039c8e682b8837f08347ba815101d240ca0ddc1bf1f0601f47bc815f0376023c00387911ef906fe0479256837706b47bb41b9804a003c69641ad9a4206a60b28ab682671a2c09941a789fe06520d1c16f1f61022603a85750111038e76e826321da128c03984470846031c07190ee8343068401080eb1db906860598fb0807300cc22381dd07de00e409f80e304fd066e4b68fb0832b146c05d419380de03e20c6c35f00263a8a020c07524a5007e00f804082ff007c469417b803e1eea0a2c01f028900b600f802c829f007c0a74179803e09520bbc01f0899025600f809482eb007c3854081803e0202059c01f0165058e00f816282df007c0d64161803e0a420a4c01f0501050e00f816e8267007c099413f803e06a2073c01f01cd04be00f812e827b007c130413b803e09f209bc01f031904ae00f85da824b007c47c4119803e1172084c01f0291040e00f81ca81f7007c3eb40f3803e135a078c01f0bd903be00f877281d7007c0f240d1803e202a067c01f1485033600f84e0818f007c4e140c5803e031205dc01f09e502e600f86a08163007c34140ad803e2042053c01f08c1027e00f84648137007c3884097803e1c4a049c01f0b45023600f8560810f200476e408380021b02031c01f0d65018600f808280bf007c2554049803e012202dc01f04c9015e00f87da80ab007c3664051803e2fca009c06d00b100364e480018c2605640008061008e18541e4801300b6) (q (ReplayFast.packedGroup 6 0x1ac07c405181f20096001802502a203a47e9402580a2057c0128fcb02d63b82012c025001a375c001800500123e7a028c0210006002403c805514320bbc2b440259f7a3f34012805100423f2a028c051016221142b980fb1ccd0146001805102be044c75e87671ea600840bf914880a3000c00480512186049c11e90b880a3000c0048e9103ae0362020c3a51ead00a61808e58803b0a3c00e8028807b00146e680631eed00e60748002806b085c33a4029851e00a415d8676806300b40af402b8006001408a8dd500263dda013c17b0005009622c8058803b136c0fd4015800605546ec80271f9606647ec80151ef60b6428d8bd30dc612e200ac00302aa37640af806100263efc734811f0ece055c16280d50ad5002e7bf80611bb900160aa800380b2000c005814d01420f8c24b8025000a035c57f82268007002c7d880311f66010400a801d000601bc0398edd001a018c74e8177130e08844d48ea51f760ccc2e28ea9003f070c139400380823ecc018800b1f62000c24d84a31dba261c1478fbb0f9a15cc54d8f748007007400180170a9201947dd4003802a010400e8fb30062002c7d880030846031c4258fbb0ace029c3468987067e1cac01e80e3003e038200ec00b1f6202240208fb30062002c7d8801d130e08841478fbb064a3dd42b9851b050602b200ec015008200c40058987002300a40db8221051e26a4023833903f62c0c3e68505042a264c26480ab007221ec0088d650b161854091401580b2007431080410062002c7d8806f00e63b740ac828f0056005474e8ea70b1e36c200ec4af00163ec401a806f1d4e3ecc018801d0c42002c7d8815101ba3aa201acfb3008218840058fb1000600d442584ff125e089423884e9034a307c0288fba80cb3ecc018800b1f620f1c01f80868083002c7d8805900ea0104257803a806b002c7d88623003a18042b385731f7606bc19f826d006900c67d7804f00623b7201ac24d006900c600581ff1f61002e00580311f65001e0038a0280c7001c0ce4061800e036a02ec0070179013600384c2808f001c5ca400d800e003201fc007231900460038010807b001c0c14039800e05f201ac0070301002e0058031804a00c4085803480630094310828904ba030403f871d01bd002e03e800b007a3eba005c03103ba11c423580f70936002c01c804d007e1d8408c8046809b00c430e815908e203dc01c81dd001611b42b3846b0936011c8f483cb009a0c04754404d879612041809112808f3a7c24090f6807f12bc018403d806200f401c862307961f640a3403d807e008401e403f806212bc00383cb0062191c76e8e6300d6079a01ec03102d200c4257805f0356237c70b4039806218840ee800b21c60f2c02f87d921d900c60108edd00b201ac03e83cb1cc600c40af8faf06021c047dc403180ee008403c80311f5a3ebc0618fb4806300c40ee80250036054402f8ea88037008400d4031804201f40ee80251d3e006e246801b0c3e0642015c069021d008e0338eec803f000414640198012011a009c0070105003e051807880173eb40278079001609bc76e825f00fa3ec401380e11ba618fc731400b80f23b74005807d1f6201cc001884b0026003c0d78e6308f206947dd40138aea046c731400f9f6201cc7408063133622ea005c0070312374c00383c900f2006400880311eea013403e8fb1001611dc7db400b9dba01cc269884500f248cc0d2838b20c606bc88840078056017400f8165041a001c7d8803d011e024406f8cb1213e0a2c0324007803e004c08080ff007a0594106805d0056008c047800f0016001c223809d048609fc09f812f1dba01bc01c8e9d213e044422a826f177603b4107402b807e083401e805d003e023c03082430056445c03e804f02b23ec4119809480c300fc106803d00ba00ac04090a8807f007c009808f000e147416e8085018a00fc03080cd01761b64192868d058a13fc354825b06d20fb2042c20d007a017400f81650122427c02e820d003e004c16e851d02ca023c00380c5007e058403080cd017202ec36c868d058a473427f86a903ee13f41b4870707da43ba040c03301950186009801f0a3a023c05d84ff027900fe09d8012807b0834042808100ba00fc007803d116243ea01ec6f5007e017404781591d3e007c0b290e300c2003c696803d0335021602e803f03ba00947d7408180ba00fc01290a080c3017401f800b029a43da01fc08500c2020401f408581020094047818f003e004c081851b02be474c27e85c30176166441c89950a8e133c0b281b9010a2c245fa8bf924a1021600f80130a36057c8e984fd017246a43d8802302ca44dc04282dd19990216011801f02ca41c4012800715fe14ec199818a80c302947d8801300c2007a028c33f02b21a344a78728804748a40118051011a3eea011c0b700a2004c011808d0202023c0078007010a3ec409681910152081c07f4085803e004c007808f00a21f6428d808d07fa15cc76e8221064a021205bc08d0016001c01181cd00a23eba032c15300b1008e046802300a301440af803f003e059409a807d1f7e05ac0278ede807f004c16c80e7040608040af821304ea004c00f851b05b20594005800710721ec41fb89f5139e0434205849b033e02dc098803f01a601946de40e7a2f6066206cc1cf2171) (ReplayFast.packedGroup 5 0xbc012807d0066007a017c00300ce000402f802f1e8e15cc79e402f80b201cc00f400d801a01f4012805f005b00047e3400d8006019c000800d004a050c8948f45100244fa006c00d003f00047df400d8006002401740078096000a000c0070006007c0898001001a057c016816b006a009402782f51b52075c6e540358006057c41c84470012009c10e812b030e05140f680e9007613fc08f82c5006a0884147832501260b4c40c8e7b052a39f201ac1d3052a08ca016c001001a000c016806f1cd500b6004808b00a10036000802d03fe3b940068dda805b007c001815f022605ac0168025009e0172016c4470006002410e8187007600b400980111b6500b66e6800d1dad000600f8003006a010c17a802500aa009c0168001002601147eb82ef0082078c7bd4045800604547be80250006057c331840d081e0454013811302ba289c39880f1023e140c28b84f505ae0af4162804500920c0482340498162487c079809b0ebe1cb40d88cd8808b0094206840f03d6333c48680f2805b000c17a8025004e057c02281150092079c0168e6d00d6055c77e402d8006057c512802c809307d47354045808a3d540328ebe808b000c013815f01d2047c16280451eae055c7ad8ef9034e0a52022c7671cd1010e6ec807d004a05e46ed805f144a378201ac01f004237644d4825f030a46bc0f08213004e00847ec800d000626a41108355051e044c0048129006a13241c0866b022e1d6a00fc003001201e402789a9044200841478025064a0d540218e03001a3a4c0228035003e261c3a6803b0ada432a022c00900f2431c077805b02322cd4803401f8006002403c800d135208841aa828f025200d42648381003d010e001800900f226a41108355009e009414780431c0a003474a847900de033c867812909361082021c0030012049c03c8221064a013c0128021043a012c0218e0d0ae6278c0088de48087000c0048079009e00940068043008a11e40378ab90192046a022c1771d2d010e001800900f200341108021043a012c19c89a906aa0a3c09480350992007e00f875a800f00140038025046e000a003c0030012104c0348007039e01e4862828f1352012424d8677008611dc86840438cfa097c004810921a1001e02481990826000c034807700ae0f542d084cd0432460c3ca917b07ee02bc02280430e320804288853f0b9204c4083829d05a6001c04c807b03cd001e62d8007199501de209812480d3000c0aa8003001201e4010841300ee08740258069006e02fc001800900f200840088f7280ef000c004807900423e82034c003001201e41108021067e012c10e8fa080cb))) (q (ReplayFast.packedGroup 4 0x3600b83c7007e000c00280eb0045001e00680050296001c03e8021004a05c407c400d805a006c003c097000b00bc0008fc100060034002802500321b8c30c800705b2146c0f84007805e003400c868b0c32037c003862500260004013801102be03d400a4027805e00047bb40198026009c01780011f8500160098001005e057c02782f500fa00146de816b1c31004600680030026044c0298025036e00241808047135200440e1801904e500be1e381050019004e00681510006002403c800d000242bc825821f0042261c4d48221051e009485690b7064a0ccc19c857313c6400c58187cd0566126c08e80aa801b00ec01c8033004a0034009802f02be061c4018f00805f3e0c0018a6303c63d6a009c00d008200e400980310005004e009800302aa3782006c0410066009401c803b001a0084031800302260884192801d007a088c0178138807b000401e402f85b203e428d802f05850076031801c808300cc012803b00720034001800900f2415c0108063130e088486590e1064a15cc4f1900f003b013400e40338006002410f807d007200cc7ee403b80723f9201ac00300fa289c012402f8ffe20148c191d307f10036006802d80023f02006c00d005a000c16d82ef009e0a3c41d88b7004a1464572400d801a00b4001800900f2) (q (ReplayFast.packedGroup 3 0xc004800b039d003600080030012002c6858d07000e057c8e9884900aa1f1c0078005024e01d42ba80d1013e22543ae90b7099a16842e4853f065e17bc04980f302ce0f7c16c81b4801700040058011001a3efa008c01100fa0092008c00700060154002800b0002050400983cb00be286401580108027001c00280b30016007a008ceb306023aba005c007000600140a583c7001600440108035016a05ec095807100da00a472d4011801a0014008832f0006044c075809305b23dec00e8ee28023000c0898fdf001b0394002400b80060034002800705ea00940bd8577065e475c0ad803700c20f1c00583011f05) (ReplayFast.packedGroup 1 0x1400380b3000600240058001001e054407490ca8003003c00580010006002400690ac801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39884 : (runProg 6 (evenMask 217) (s39884,get4 s39884 0) p39884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h50 h51 h57 h69 h74 h85 h89 h105 h115 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s39884 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3557,Z7306,(R u1 Z14 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5066,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z5998,Z1809,Z1809⟩,⟨(R u112 Z2480 112),Z6797,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z262,Z3767,Z7459,Z262⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5230,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1943,(R (R Z6194 u10 10) u74 74),Z1943,Z1943⟩,⟨(R Z2862 u55 55),Z6933,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z512,Z4211,Z7610,Z512⟩,⟨(R u32 Z1420 32),Z5417,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2138,Z6348,Z2138,Z2138⟩,⟨Z3115,Z7066,Z3115,Z3115⟩⟩,⟨⟨(R Z669 u69 69),Z4844,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1602 96),Z5749,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2331,Z6622,Z2331,Z2331⟩,⟨Z3326,(R (R (R Z7183 u10 10) u74 74) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,Z7354,(R u65 Z115 65)⟩,⟨Z1001,Z5122,Z1001,Z1001⟩,⟨Z1845,Z6040,Z1845,Z1845⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6847,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z299,Z3823,Z7492,Z299⟩,⟨(R u32 Z1215 32),Z5264,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1988,(R (R Z6211 u10 10) u74 74),Z1988,Z1988⟩,⟨(R u122 Z2989 122),Z6963,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z551,Z4507,Z7739,Z551⟩,⟨(R u96 Z1458 96),Z5545,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨Z3150,(R Z7088 u105 105),Z3150,Z3150⟩⟩,⟨⟨Z735,Z4910,Z735,Z735⟩,⟨(R u96 Z1644 96),Z5809,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R Z6686 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3392,(R (R Z7207 u10 10) u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3661,(R Z7382 u105 105),(R (R Z162 u2 2) u3 3)⟩,⟨Z1031,Z5148,Z1031,Z1031⟩,⟨Z1868,(R (R Z6104 u10 10) u74 74),Z1868,Z1868⟩,⟨(R Z2677 u115 115),Z6873,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z333,Z3862,Z7537,Z333⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5304,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u119 Z2019 119),Z6258,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3026,(R Z7011 u118 118),Z3026,Z3026⟩⟩,⟨⟨(R Z612 u74 74),Z4720,(R Z7769 u105 105),(R Z612 u74 74)⟩,⟨(R Z1515 u89 89),Z5667,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2247 48),Z6536,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3223,Z7131,Z3223,Z3223⟩⟩,⟨⟨Z771,Z4946,Z771,Z771⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5864,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2402 48),Z6740,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,(R (R (R Z7250 u10 10) u74 74) u105 105),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z189,Z3710,(R Z7416 u105 105),Z189⟩,⟨Z1114,Z5196,Z1114,Z1114⟩,⟨Z1894,Z6148,Z1894,Z1894⟩,⟨Z2754,(R (R Z6903 u10 10) u74 74),Z2754,Z2754⟩⟩,⟨⟨Z372,Z3880,Z7566,Z372⟩,⟨Z1385,Z5376,Z1385,Z1385⟩,⟨(R u112 Z2058 112),Z6292,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3078 u58 58),(R (R Z7044 u10 10) u74 74),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z639 u9 9),Z4774,(R Z7801 u105 105),(R Z639 u9 9)⟩,⟨(R u96 Z1559 96),Z5706,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z6572,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7153 u105 105) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5015,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1753,Z5958,Z1753,Z1753⟩,⟨(R u112 Z2434 112),(R (R Z6762 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3493,(R (R (R Z7272 u10 10) u74 74) u105 105),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R Z7313 u105 105),(R u65 Z23 65)⟩,⟨(R Z983 u81 81),Z5070,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1817 u115 115),Z6006,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2484 112),(R Z6801 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3774,Z7466,(R Z272 u2 2)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5248,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1954,(R (R Z6199 u10 10) u74 74),Z1954,Z1954⟩,⟨(R Z2892 u118 118),Z6940,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z531,Z4235,(R Z7616 u105 105),Z531⟩,⟨(R u32 Z1430 32),Z5480,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2162 u10 10) u58 58),Z6362,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨Z3125,Z7072,Z3125,Z3125⟩⟩,⟨⟨Z680,Z4861,Z680,Z680⟩,⟨(R u96 Z1606 96),Z5760,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2341,(R Z6630 u105 105),Z2341,Z2341⟩,⟨Z3333,(R (R Z7189 u10 10) u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,Z7360,(R u65 Z125 65)⟩,⟨Z1016,Z5133,Z1016,Z1016⟩,⟨Z1850,Z6062,Z1850,Z1850⟩,⟨Z2646,(R Z6851 u118 118),Z2646,Z2646⟩⟩,⟨⟨Z304,Z3830,Z7499,Z304⟩,⟨(R u96 Z1229 96),Z5269,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2002 u55 55),(R (R Z6225 u10 10) u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u122 Z2995 122),Z6969,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z561,Z4572,Z7746,Z561⟩,⟨Z1476,Z5586,Z1476,Z1476⟩,⟨Z2224,Z6420,Z2224,Z2224⟩,⟨(R Z3156 u117 117),Z7094,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z739,Z4916,Z739,Z739⟩,⟨(R u96 Z1648 96),Z5815,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z6713,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R (R Z7213 u10 10) u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z174,Z3668,Z7398,Z174⟩,⟨Z1037,Z5167,Z1037,Z1037⟩,⟨Z1873,Z6114,Z1873,Z1873⟩,⟨(R u49 Z2686 49),Z6885,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z346,Z3868,(R Z7541 u118 118),Z346⟩,⟨(R u25 Z1312 25),Z5309,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u119 Z2023 119),(R Z6266 u105 105),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3038,(R (R Z7017 u105 105) u118 118),Z3038,Z3038⟩⟩,⟨⟨(R Z617 u74 74),Z4732,Z7775,(R Z617 u74 74)⟩,⟨(R u32 Z1531 32),Z5678,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),(R Z6544 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3235 u55 55),Z7137,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z775,Z4969,Z775,Z775⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5868,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2406 48),Z6746,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3451,(R (R Z7256 u10 10) u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z193,Z3724,Z7422,Z193⟩,⟨(R u85 Z1122 85),Z5203,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1919 u69 69),Z6163,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2759 u50 50),(R (R Z6909 u10 10) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z379,Z3885,Z7591,Z379⟩,⟨Z1403,Z5388,Z1403,Z1403⟩,⟨(R u112 Z2067 112),Z6310,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3087,(R (R (R Z7048 u10 10) u74 74) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z645,Z4779,(R Z7810 u118 118),Z645⟩,⟨(R u32 Z1574 32),Z5716,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2305,Z6580,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7161,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z921,Z5046,Z921,Z921⟩,⟨Z1761,Z5966,Z1761,Z1761⟩,⟨(R u48 Z2458 48),Z6771,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,(R (R (R Z7278 u10 10) u74 74) u118 118),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3579,Z7319,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R Z988 u81 81) u115 115),Z5078,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1821,Z6022,Z1821,Z1821⟩,⟨(R u113 Z2508 113),Z6810,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3800,(R Z7473 u105 105),Z289⟩,⟨Z1191,Z5255,Z1191,Z1191⟩,⟨(R Z1971 u118 118),(R (R Z6203 u10 10) u74 74),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u122 Z2976 122),Z6950,(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨Z539,Z4299,Z7622,Z539⟩,⟨(R u96 Z1444 96),Z5505,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6372,Z2189,Z2189⟩,⟨(R Z3130 u57 57),Z7076,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4867,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1627 32),Z5780,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2345,(R Z6646 u105 105),Z2345,Z2345⟩,⟨Z3341,(R (R (R Z7195 u10 10) u74 74) u105 105),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R Z7365 u118 118),(R u65 Z129 65)⟩,⟨Z1021,Z5140,Z1021,Z1021⟩,⟨Z1854,Z6072,Z1854,Z1854⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6858 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z314,Z3854,Z7525,Z314⟩,⟨(R u96 Z1238 96),Z5280,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2009 119),(R (R Z6232 u10 10) u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2999,(R Z6996 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z565,Z4620,(R Z7752 u105 105),Z565⟩,⟨(R Z1490 u21 21),Z5649,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,⟨Z3167,(R Z7100 u105 105),Z3167,Z3167⟩⟩,⟨⟨Z747,Z4924,Z747,Z747⟩,⟨(R u96 Z1652 96),Z5849,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),Z6718,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3428,(R (R Z7219 u10 10) u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z181,Z3680,(R Z7404 u105 105),Z181⟩,⟨Z1041,Z5183,Z1041,Z1041⟩,⟨Z1880,Z6132,Z1880,Z1880⟩,⟨Z2736,Z6891,Z2736,Z2736⟩⟩,⟨⟨(R Z350 u69 69),Z3872,(R (R Z7547 u105 105) u118 118),(R Z350 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5336,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2038 48),Z6270,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3047 u115 115),(R Z7029 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z622,Z4742,(R Z7781 u105 105),Z622⟩,⟨(R u32 Z1535 32),Z5693,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),(R Z6550 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3251 119),Z7143,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4996,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1733 u50 50),Z5872,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z6750 u10 10) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,(R (R (R Z7260 u10 10) u74 74) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3758,Z7447,(R u1 Z205 1)⟩,⟨(R u85 Z1129 85),Z5211,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1924,(R (R Z6170 u10 10) u74 74),Z1924,Z1924⟩,⟨(R u119 Z2833 119),(R (R Z6915 u10 10) u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z391,Z4104,Z7597,Z391⟩,⟨(R Z1407 u89 89),Z5405,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2074 112),Z6318,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z3094 122),Z7054,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z654,Z4797,(R (R Z7825 u105 105) u118 118),Z654⟩,⟨(R u32 Z1578 32),Z5727,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2311,Z6596,Z2311,Z2311⟩,⟨Z3318,(R (R Z7173 u10 10) u74 74),Z3318,Z3318⟩⟩,⟨⟨Z927,Z5056,Z927,Z927⟩,⟨Z1770,Z5978,Z1770,Z1770⟩,⟨(R u112 Z2472 112),Z6783,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3506,(R (R (R Z7286 u10 10) u74 74) u118 118),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3615,Z7326,(R u65 Z67 65)⟩,⟨Z992,Z5104,Z992,Z992⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6840,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R Z295 u69 69),Z3811,(R Z7481 u118 118),(R Z295 u69 69)⟩,⟨(R u32 Z1203 32),Z5260,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1976 u118 118),(R (R (R Z6207 u10 10) u74 74) u105 105),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u122 Z2983 122),(R Z6954 u118 118),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z545,Z4452,Z7733,Z545⟩,⟨(R u96 Z1451 96),Z5524,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,(R Z6382 u118 118),Z2203,Z2203⟩,⟨Z3141,Z7082,Z3141,Z3141⟩⟩,⟨⟨(R Z720 u74 74),Z4900,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1633 32),Z5788,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),Z6668,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3372,(R (R Z7201 u10 10) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3649,Z7375,Z158⟩,⟨Z1025,Z5144,Z1025,Z1025⟩,⟨Z1864,(R Z6084 u118 118),Z1864,Z1864⟩,⟨Z2673,(R (R Z6864 u105 105) u118 118),Z2673,Z2673⟩⟩,⟨⟨(R Z321 u3 3),Z3858,Z7531,(R Z321 u3 3)⟩,⟨(R u96 Z1245 96),Z5298,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2015 119),Z6242,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3018,(R Z7004 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z591 u10 10),Z4704,Z7758,(R Z591 u10 10)⟩,⟨(R u85 Z1506 85),Z5658,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2239 u105 105),Z6444,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u122 Z3190 122),Z7106,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z764,Z4929,Z764,Z764⟩,⟨(R u96 Z1656 96),Z5859,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z6734,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3436,(R (R Z7225 u10 10) u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z3703,Z7410,Z185⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5188,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1887,(R Z6142 u105 105),Z1887,Z1887⟩,⟨Z2744,Z6895,Z2744,Z2744⟩⟩,⟨⟨Z356,Z3876,Z7555,Z356⟩,⟨(R u25 Z1374 25),Z5360,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u48 Z2045 48),Z6285,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3052,(R (R Z7038 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z632,Z4758,(R Z7790 u118 118),Z632⟩,⟨(R u96 Z1549 96),Z5702,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),Z6564,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3256,(R Z7147 u118 118),Z3256,Z3256⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5007,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5922,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z6756 u10 10) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3467,(R (R Z7266 u10 10) u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z249,Z3762,Z7453,Z249⟩,⟨(R (R Z1172 u21 21) u55 55),Z5224,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1931,(R (R Z6180 u10 10) u74 74),Z1931,Z1931⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6925 u105 105),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z404,Z4148,Z7603,Z404⟩,⟨Z1411,Z5413,Z1411,Z1411⟩,⟨(R (R Z2107 u9 9) u57 57),Z6328,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3108,Z7060,Z3108,Z3108⟩⟩,⟨⟨Z663,Z4821,Z663,Z663⟩,⟨(R u32 Z1582 32),Z5744,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2315,(R Z6604 u105 105),Z2315,Z2315⟩,⟨Z3322,(R (R Z7179 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨Z936,Z5062,Z936,Z936⟩,⟨(R (R Z1791 u3 3) u51 51),Z5991,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2476 112),(R Z6788 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3540,Z7298,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3559,Z7310,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5067,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u115 115),Z6000,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2481 112),Z6798,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z263,Z3769,Z7460,Z263⟩,⟨(R u119 Z1181 119),Z5236,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1946,(R (R Z6195 u10 10) u74 74),Z1946,Z1946⟩,⟨(R Z2864 u55 55),Z6936,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z518,Z4212,Z7611,Z518⟩,⟨(R u32 Z1424 32),Z5453,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,Z6350,Z2141,Z2141⟩,⟨Z3119,Z7067,Z3119,Z3119⟩⟩,⟨⟨(R Z670 u69 69),Z4848,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1603 96),Z5752,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,Z6624,Z2335,Z2335⟩,⟨Z3327,(R (R Z7186 u10 10) u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R Z7355 u105 105),(R u65 Z116 65)⟩,⟨Z1005,Z5127,Z1005,Z1005⟩,⟨Z1846,Z6042,Z1846,Z1846⟩,⟨(R u113 Z2558 113),Z6848,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3827,Z7493,Z300⟩,⟨(R u32 Z1218 32),Z5265,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1990,(R (R Z6212 u10 10) u74 74),Z1990,Z1990⟩,⟨(R u122 Z2990 122),(R Z6964 u105 105),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z557,Z4511,(R Z7741 u105 105),Z557⟩,⟨Z1463,Z5558,Z1463,Z1463⟩,⟨Z2212,Z6414,Z2212,Z2212⟩,⟨(R Z3152 u117 117),Z7089,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z736,Z4911,Z736,Z736⟩,⟨(R u96 Z1645 96),Z5812,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z6688 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,(R (R (R Z7208 u10 10) u74 74) u105 105),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3663,Z7386,(R (R Z164 u2 2) u3 3)⟩,⟨Z1034,Z5152,Z1034,Z1034⟩,⟨Z1869,Z6106,Z1869,Z1869⟩,⟨(R Z2678 u115 115),(R Z6876 u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z335,Z3863,Z7538,Z335⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5305,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u119 Z2020 119),Z6260,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3031,Z7014,Z3031,Z3031⟩⟩,⟨⟨(R Z613 u74 74),Z4723,Z7770,(R Z613 u74 74)⟩,⟨(R u32 Z1520 32),Z5668,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),Z6538,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3224,(R Z7132 u118 118),Z3224,Z3224⟩⟩,⟨⟨Z772,Z4948,Z772,Z772⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5865,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2403 48),(R Z6741 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,(R (R Z7251 u10 10) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z190,Z3715,Z7417,Z190⟩,⟨(R Z1116 u21 21),Z5197,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1896,(R Z6150 u118 118),Z1896,Z1896⟩,⟨(R Z2755 u50 50),(R (R Z6904 u10 10) u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z374,Z3881,Z7588,Z374⟩,⟨Z1394,Z5377,Z1394,Z1394⟩,⟨(R u112 Z2061 112),Z6294,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z3080 122),(R (R Z7045 u10 10) u74 74),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R Z640 u9 9),Z4775,(R Z7802 u105 105),(R Z640 u9 9)⟩,⟨(R u96 Z1560 96),Z5707,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),(R Z6574 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7156 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5019,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u112 Z2435 112),(R (R Z6763 u10 10) u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3495,(R (R (R (R Z7273 u10 10) u74 74) u105 105) u118 118),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z7314,(R u65 Z25 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5071,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z6804,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z285,Z3793,(R Z7468 u105 105),Z285⟩,⟨(R u85 Z1188 85),Z5250,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1955,(R (R Z6200 u10 10) u74 74),Z1955,Z1955⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z6941 u118 118),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4236,(R Z7617 u105 105),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5498,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2176 122),Z6363,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3126 u57 57),Z7073,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z693 u10 10),Z4862,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1607 96),Z5775,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2342 u105 105),(R Z6632 u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3335,(R (R Z7192 u10 10) u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7361,(R u65 Z126 65)⟩,⟨Z1017,Z5135,Z1017,Z1017⟩,⟨Z1851,Z6064,Z1851,Z1851⟩,⟨Z2647,Z6854,Z2647,Z2647⟩⟩,⟨⟨Z308,Z3831,Z7522,Z308⟩,⟨(R u96 Z1232 96),Z5271,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,(R (R Z6226 u10 10) u74 74),Z2004,Z2004⟩,⟨(R u122 Z2996 122),Z6993,(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨Z562,Z4604,Z7747,Z562⟩,⟨(R u25 Z1478 25),Z5603,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨Z2225,(R Z6422 u105 105),Z2225,Z2225⟩,⟨(R Z3157 u117 117),Z7097,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z740,Z4920,Z740,Z740⟩,⟨(R u96 Z1649 96),Z5816,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),(R (R Z6714 u10 10) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,(R (R Z7214 u10 10) u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z177,Z3670,Z7401,Z177⟩,⟨Z1038,Z5173,Z1038,Z1038⟩,⟨Z1874,Z6118,Z1874,Z1874⟩,⟨(R u49 Z2687 49),Z6886,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z347 u69 69),Z3869,Z7544,(R Z347 u69 69)⟩,⟨(R (R Z1333 u10 10) u58 58),Z5311,(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨Z2025,(R Z6267 u105 105),Z2025,Z2025⟩,⟨Z3041,(R Z7020 u105 105),Z3041,Z3041⟩⟩,⟨⟨Z618,Z4734,(R Z7776 u105 105),Z618⟩,⟨(R u32 Z1532 32),Z5679,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z6546,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3236 u55 55),(R Z7138 u105 105),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z777,Z4970,Z777,Z777⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5869,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),Z6747,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3452,(R (R Z7257 u10 10) u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3735,Z7444,(R u1 Z195 1)⟩,⟨(R u85 Z1124 85),Z5204,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6164,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u119 Z2821 119),(R (R (R Z6910 u10 10) u74 74) u105 105),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z380,Z3886,(R Z7592 u118 118),Z380⟩,⟨Z1404,Z5389,Z1404,Z1404⟩,⟨(R u112 Z2070 112),Z6312,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3088,(R (R Z7051 u10 10) u74 74),Z3088,Z3088⟩⟩,⟨⟨Z647,Z4789,Z7817,Z647⟩,⟨(R u32 Z1575 32),Z5720,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2306,(R Z6582 u118 118),Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7165 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z922,Z5052,Z922,Z922⟩,⟨Z1762,Z5968,Z1762,Z1762⟩,⟨(R u48 Z2461 48),(R Z6772 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3501,(R (R Z7281 u10 10) u74 74),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3595,Z7322,(R u65 Z62 65)⟩,⟨Z989,Z5083,Z989,Z989⟩,⟨Z1822,Z6024,Z1822,Z1822⟩,⟨(R u113 Z2509 113),(R Z6811 u105 105),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3806,(R Z7474 u118 118),Z292⟩,⟨(R u119 Z1192 119),Z5257,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1973 u118 118),(R (R Z6204 u10 10) u74 74),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u122 Z2978 122),Z6951,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z541,Z4352,(R Z7625 u118 118),Z541⟩,⟨(R u96 Z1445 96),Z5506,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2191,(R Z6373 u105 105),Z2191,Z2191⟩,⟨(R Z3131 u57 57),(R Z7077 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z705,Z4875,Z705,Z705⟩,⟨(R u32 Z1628 32),Z5784,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2346 u105 105),(R Z6648 u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3351,(R (R Z7196 u10 10) u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,Z7368,(R u65 Z130 65)⟩,⟨Z1022,Z5141,Z1022,Z1022⟩,⟨Z1856,(R Z6074 u105 105),Z1856,Z1856⟩,⟨Z2666,Z6861,Z2666,Z2666⟩⟩,⟨⟨Z315,Z3855,(R Z7526 u118 118),Z315⟩,⟨(R u96 Z1241 96),Z5286,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2010,Z6234,Z2010,Z2010⟩,⟨Z3005,Z6999,Z3005,Z3005⟩⟩,⟨⟨Z573,Z4632,(R Z7753 u105 105),Z573⟩,⟨(R u85 Z1500 85),Z5652,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2236 u105 105),(R Z6430 u118 118),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3180 u58 58),Z7101,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z748,Z4926,Z748,Z748⟩,⟨(R u96 Z1653 96),Z5853,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),(R (R Z6731 u10 10) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3430,(R (R (R Z7220 u10 10) u74 74) u105 105),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z182,Z3697,Z7405,Z182⟩,⟨(R u85 Z1070 85),Z5184,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1881,Z6134,Z1881,Z1881⟩,⟨Z2737,Z6892,Z2737,Z2737⟩⟩,⟨⟨(R Z352 u69 69),Z3873,(R Z7550 u105 105),(R Z352 u69 69)⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨(R u48 Z2039 48),Z6272,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3049 u115 115),(R Z7030 u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z626,Z4745,(R Z7782 u118 118),Z626⟩,⟨(R u96 Z1546 96),Z5696,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),(R Z6551 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u119 Z3252 119),Z7144,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4997,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1734 u2 2),Z5883,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2411 48),(R (R Z6751 u10 10) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3462,(R (R Z7263 u10 10) u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3759,(R Z7448 u118 118),(R u1 Z207 1)⟩,⟨(R Z1147 u118 118),Z5213,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1925,(R (R Z6172 u10 10) u74 74),Z1925,Z1925⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z6916 u10 10) u74 74),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z392,Z4123,(R Z7598 u105 105),Z392⟩,⟨(R Z1408 u89 89),Z5407,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2076 112),Z6320,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3103,Z7055,Z3103,Z3103⟩⟩,⟨⟨Z656,Z4803,(R (R Z7826 u105 105) u118 118),Z656⟩,⟨(R u32 Z1579 32),Z5733,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2312,Z6598,Z2312,Z2312⟩,⟨Z3319,(R (R Z7174 u10 10) u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z932 u81 81),Z5058,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1787 u3 3),Z5980,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2473 112),Z6784,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,(R (R Z7292 u10 10) u74 74),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3616,(R Z7327 u118 118),(R u65 Z68 65)⟩,⟨Z993,Z5105,Z993,Z993⟩,⟨Z1837,(R (R Z6034 u10 10) u74 74),Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z6841 u105 105),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3813,(R Z7482 u118 118),(R Z296 u69 69)⟩,⟨(R u32 Z1206 32),Z5261,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,(R (R (R Z6208 u10 10) u74 74) u105 105),Z1977,Z1977⟩,⟨(R u122 Z2984 122),Z6958,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z547,Z4480,(R Z7734 u105 105),Z547⟩,⟨(R u96 Z1452 96),Z5537,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2204,Z6396,Z2204,Z2204⟩,⟨Z3143,Z7085,Z3143,Z3143⟩⟩,⟨⟨Z721,Z4902,Z721,Z721⟩,⟨(R u32 Z1636 32),Z5806,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z6672,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3375,(R (R Z7202 u10 10) u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3651,(R Z7377 u105 105),Z159⟩,⟨Z1027,Z5145,Z1027,Z1027⟩,⟨Z1865,Z6094,Z1865,Z1865⟩,⟨Z2674,(R Z6868 u105 105),Z2674,Z2674⟩⟩,⟨⟨(R Z323 u3 3),Z3859,(R Z7532 u105 105),(R Z323 u3 3)⟩,⟨(R u96 Z1247 96),Z5301,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2016,Z6244,Z2016,Z2016⟩,⟨(R (R Z3021 u51 51) u57 57),Z7007,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z599,Z4708,(R Z7761 u118 118),Z599⟩,⟨(R u85 Z1507 85),Z5660,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2240,Z6446,Z2240,Z2240⟩,⟨(R u122 Z3191 122),Z7128,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z765,Z4931,Z765,Z765⟩,⟨(R u96 Z1657 96),Z5861,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z6735,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3437,(R (R Z7226 u10 10) u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z3704,Z7413,Z186⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5189,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1891,(R Z6143 u105 105),Z1891,Z1891⟩,⟨Z2748,Z6899,Z2748,Z2748⟩⟩,⟨⟨Z359,Z3877,Z7556,Z359⟩,⟨(R u25 Z1375 25),Z5362,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u48 Z2047 48),Z6286,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3074 u58 58),(R (R Z7039 u10 10) u74 74),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z633,Z4763,Z7796,Z633⟩,⟨(R u96 Z1556 96),Z5703,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z6566,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3260,Z7150,Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5012,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z5950,Z1749,Z1749⟩,⟨(R u112 Z2431 112),(R (R (R Z6757 u10 10) u74 74) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3488,(R (R (R Z7267 u10 10) u74 74) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z251,Z3763,(R Z7454 u105 105),Z251⟩,⟨(R Z1173 u55 55),Z5225,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1932,(R (R Z6182 u10 10) u74 74),Z1932,Z1932⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6926,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z405,Z4152,Z7604,Z405⟩,⟨(R Z1412 u89 89),Z5414,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6330 u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3109,(R Z7061 u105 105),Z3109,Z3109⟩⟩,⟨⟨(R Z665 u69 69),Z4839,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1599 96),Z5745,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,Z6605,Z2319,Z2319⟩,⟨Z3323,(R (R Z7180 u10 10) u74 74),Z3323,Z3323⟩⟩,⟨⟨Z941,Z5063,Z941,Z941⟩,⟨Z1796,Z5992,Z1796,Z1796⟩,⟨(R u112 Z2477 112),Z6791,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3542,(R Z7300 u105 105),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3560,Z7311,(R u65 Z19 65)⟩,⟨Z967,Z5068,Z967,Z967⟩,⟨(R Z1814 u115 115),(R Z6002 u105 105),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2482 112),(R Z6799 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z267,Z3771,(R Z7461 u105 105),Z267⟩,⟨(R u85 Z1185 85),Z5242,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1948,(R (R Z6197 u10 10) u74 74),Z1948,Z1948⟩,⟨(R Z2865 u55 55),Z6938,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z519,Z4216,(R Z7612 u105 105),Z519⟩,⟨(R u32 Z1425 32),Z5464,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2158 u10 10),Z6352,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3120,Z7068,Z3120,Z3120⟩⟩,⟨⟨Z671,Z4854,Z671,Z671⟩,⟨(R u96 Z1604 96),Z5757,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2336,Z6626,Z2336,Z2336⟩,⟨Z3328,(R (R Z7187 u10 10) u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,Z7356,(R u65 Z117 65)⟩,⟨Z1008,Z5128,Z1008,Z1008⟩,⟨Z1847,Z6044,Z1847,Z1847⟩,⟨Z2628,(R Z6849 u105 105),Z2628,Z2628⟩⟩,⟨⟨Z302,Z3828,(R Z7494 u105 105),Z302⟩,⟨(R u32 Z1219 32),Z5266,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1992,(R (R (R Z6214 u10 10) u74 74) u118 118),Z1992,Z1992⟩,⟨(R u122 Z2993 122),Z6965,(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨Z559,Z4536,Z7742,Z559⟩,⟨Z1466,Z5561,Z1466,Z1466⟩,⟨Z2214,Z6416,Z2214,Z2214⟩,⟨(R Z3153 u117 117),(R Z7090 u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z737,Z4912,Z737,Z737⟩,⟨(R u96 Z1646 96),Z5813,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z6710,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,(R (R Z7209 u10 10) u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3665,Z7387,(R (R Z165 u2 2) u3 3)⟩,⟨Z1035,Z5160,Z1035,Z1035⟩,⟨Z1870,Z6108,Z1870,Z1870⟩,⟨(R Z2679 u115 115),Z6883,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z336,Z3864,(R Z7539 u105 105),Z336⟩,⟨Z1307,Z5306,Z1307,Z1307⟩,⟨Z2021,Z6262,Z2021,Z2021⟩,⟨Z3032,Z7015,Z3032,Z3032⟩⟩,⟨⟨(R Z614 u74 74),Z4724,(R Z7771 u118 118),(R Z614 u74 74)⟩,⟨(R u32 Z1522 32),Z5669,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),Z6540,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3233 u55 55),Z7135,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z773,Z4957,Z773,Z773⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5866,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2404 48),Z6742,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,(R (R (R Z7252 u10 10) u74 74) u118 118),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z191,Z3716,(R Z7418 u118 118),Z191⟩,⟨(R Z1119 u21 21),Z5198,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1897,(R Z6152 u118 118),Z1897,Z1897⟩,⟨(R Z2756 u50 50),(R (R Z6907 u10 10) u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z377,Z3882,Z7589,Z377⟩,⟨Z1395,Z5381,Z1395,Z1395⟩,⟨(R u112 Z2064 112),Z6298,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z3081 122),(R (R (R Z7046 u10 10) u74 74) u105 105),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R Z641 u9 9),Z4776,Z7806,(R Z641 u9 9)⟩,⟨(R u96 Z1561 96),Z5712,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),(R Z6576 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7157 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5028,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1759,(R (R Z5962 u10 10) u74 74),Z1759,Z1759⟩,⟨(R u112 Z2436 112),Z6765,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3496,(R (R (R Z7276 u10 10) u74 74) u105 105),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R Z7315 u118 118),(R u65 Z27 65)⟩,⟨(R (R Z985 u81 81) u115 115),Z5072,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1819,(R Z6010 u118 118),Z1819,Z1819⟩,⟨(R u112 Z2487 112),Z6805,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z287,Z3794,(R (R Z7469 u105 105) u118 118),Z287⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5252,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1957,(R (R Z6201 u10 10) u74 74),Z1957,Z1957⟩,⟨(R u122 (R u113 Z2924 113) 122),Z6944,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4267,(R Z7618 u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5499,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 Z2179 122),Z6366,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3127 u57 57),Z7074,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4863,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1608 96),Z5776,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2343 u105 105),(R (R Z6634 u105 105) u118 118),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3337,(R (R Z7193 u10 10) u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7362,(R u65 Z127 65)⟩,⟨Z1018,Z5137,Z1018,Z1018⟩,⟨Z1852,Z6066,Z1852,Z1852⟩,⟨Z2648,(R Z6856 u105 105),Z2648,Z2648⟩⟩,⟨⟨Z309,Z3832,Z7523,Z309⟩,⟨(R u96 Z1235 96),Z5272,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2006 119),(R (R Z6227 u10 10) u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u122 Z2997 122),(R Z6994 u105 105),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z563,Z4607,(R Z7748 u105 105),Z563⟩,⟨Z1482,Z5624,Z1482,Z1482⟩,⟨Z2232,(R Z6424 u105 105),Z2232,Z2232⟩,⟨Z3158,Z7098,Z3158,Z3158⟩⟩,⟨⟨Z741,Z4921,Z741,Z741⟩,⟨(R u96 Z1650 96),Z5834,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z6715,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3424,(R (R Z7217 u10 10) u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z179,Z3672,Z7402,Z179⟩,⟨Z1039,Z5178,Z1039,Z1039⟩,⟨Z1875,Z6120,Z1875,Z1875⟩,⟨(R u49 Z2698 49),Z6887,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z348 u69 69),Z3870,Z7545,(R Z348 u69 69)⟩,⟨(R u122 Z1348 122),Z5312,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2032 48),(R Z6268 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3044,(R Z7021 u105 105),Z3044,Z3044⟩⟩,⟨⟨Z620,Z4739,(R (R Z7777 u105 105) u118 118),Z620⟩,⟨(R u32 Z1533 32),Z5681,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z6547,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3248 119),Z7139,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4973,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5870,Z1712,Z1712⟩,⟨(R u48 Z2408 48),(R (R Z6748 u10 10) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3454,(R (R (R Z7258 u10 10) u74 74) u105 105),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3738,Z7445,(R u1 Z199 1)⟩,⟨(R u85 Z1126 85),Z5206,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6166,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u119 Z2822 119),(R (R Z6911 u10 10) u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z382,Z4011,Z7595,Z382⟩,⟨Z1405,Z5395,Z1405,Z1405⟩,⟨(R u112 Z2071 112),Z6314,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z3092 122),(R (R Z7052 u10 10) u74 74),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z650,Z4793,(R (R Z7818 u105 105) u118 118),Z650⟩,⟨(R u32 Z1576 32),Z5723,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2307,(R Z6584 u118 118),Z2307,Z2307⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7166 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z923,Z5053,Z923,Z923⟩,⟨Z1763,Z5970,Z1763,Z1763⟩,⟨(R u48 Z2466 48),Z6779,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3503,(R (R Z7282 u10 10) u74 74),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3613,Z7323,(R u65 Z64 65)⟩,⟨Z990,Z5092,Z990,Z990⟩,⟨Z1824,Z6026,Z1824,Z1824⟩,⟨(R u113 Z2518 113),(R Z6813 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z293,Z3808,Z7477,Z293⟩,⟨(R u119 Z1193 119),Z5258,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1974 u118 118),(R (R (R Z6205 u10 10) u74 74) u105 105),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u122 Z2979 122),(R Z6952 u105 105),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z542,Z4388,(R Z7626 u118 118),Z542⟩,⟨(R u96 Z1446 96),Z5507,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2193,(R Z6374 u105 105),Z2193,Z2193⟩,⟨Z3134,Z7080,Z3134,Z3134⟩⟩,⟨⟨Z706,Z4878,Z706,Z706⟩,⟨(R u32 Z1629 32),Z5785,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2347 u105 105),(R Z6652 u105 105),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3352,(R (R (R Z7197 u10 10) u74 74) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3645,Z7369,Z139⟩,⟨Z1023,Z5142,Z1023,Z1023⟩,⟨Z1858,(R Z6076 u105 105),Z1858,Z1858⟩,⟨Z2671,Z6862,Z2671,Z2671⟩⟩,⟨⟨Z316,Z3856,Z7529,Z316⟩,⟨(R u96 Z1242 96),Z5287,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2013 119),Z6238,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3006,Z7001,Z3006,Z3006⟩⟩,⟨⟨(R Z588 u10 10),Z4676,(R Z7754 u118 118),(R Z588 u10 10)⟩,⟨(R u85 Z1501 85),Z5653,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2237 u105 105),(R Z6432 u118 118),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R Z3181 u58 58),(R Z7102 u118 118),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z749,Z4927,Z749,Z749⟩,⟨(R u96 Z1654 96),Z5857,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z6732,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,(R (R Z7221 u10 10) u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z183,Z3699,(R Z7406 u118 118),Z183⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5185,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1885,Z6136,Z1885,Z1885⟩,⟨Z2738,Z6893,Z2738,Z2738⟩⟩,⟨⟨Z353,Z3874,(R Z7551 u105 105),Z353⟩,⟨(R u25 Z1362 25),Z5357,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u48 Z2041 48),(R Z6274 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3050 u115 115),Z7036,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z627,Z4751,Z7785,Z627⟩,⟨(R u96 Z1547 96),Z5697,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),(R Z6552 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3254 119),(R Z7145 u105 105),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5001,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z5887 u10 10) u74 74),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2428 112),(R (R Z6754 u10 10) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3463,(R (R Z7264 u10 10) u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3760,Z7451,(R u1 Z212 1)⟩,⟨Z1148,Z5217,Z1148,Z1148⟩,⟨Z1929,(R (R Z6174 u10 10) u74 74),Z1929,Z1929⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6918,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z401,Z4124,Z7599,Z401⟩,⟨(R Z1409 u89 89),Z5408,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2084,(R Z6322 u105 105),Z2084,Z2084⟩,⟨Z3105,Z7058,Z3105,Z3105⟩⟩,⟨⟨Z657,Z4814,(R Z7832 u105 105),Z657⟩,⟨(R u32 Z1580 32),Z5738,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,Z6600,Z2313,Z2313⟩,⟨Z3320,(R (R Z7175 u10 10) u74 74),Z3320,Z3320⟩⟩,⟨⟨(R Z933 u81 81),Z5059,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5989,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2474 112),(R Z6786 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,Z7293,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3617,Z7330,(R u65 Z71 65)⟩,⟨Z996,Z5110,Z996,Z996⟩,⟨Z1843,(R (R Z6036 u10 10) u74 74),Z1843,Z1843⟩,⟨(R u113 Z2552 113),Z6842,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3816,Z7488,(R Z297 u69 69)⟩,⟨(R u32 Z1209 32),Z5262,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1978,(R (R Z6209 u10 10) u74 74),Z1978,Z1978⟩,⟨(R u122 Z2985 122),Z6961,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z548,Z4492,Z7735,Z548⟩,⟨(R u96 Z1456 96),Z5540,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,Z6398,Z2205,Z2205⟩,⟨Z3144,Z7086,Z3144,Z3144⟩⟩,⟨⟨(R Z723 u74 74),Z4903,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),Z5807,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6682 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3384,(R (R Z7205 u10 10) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z160,Z3656,(R (R Z7378 u105 105) u118 118),Z160⟩,⟨Z1029,Z5146,Z1029,Z1029⟩,⟨Z1866,Z6098,Z1866,Z1866⟩,⟨(R Z2675 u115 115),(R Z6869 u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R Z326 u3 3),Z3860,Z7533,(R Z326 u3 3)⟩,⟨(R u25 Z1255 25),Z5302,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u119 Z2017 119),Z6254,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7008,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z600,Z4715,(R Z7762 u118 118),Z600⟩,⟨Z1508,Z5661,Z1508,Z1508⟩,⟨(R Z2241 u105 105),Z6448,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3208 u118 118),Z7129,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z767,Z4932,Z767,Z767⟩,⟨(R u96 Z1658 96),Z5862,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2390 112),Z6738,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3439,(R (R Z7248 u10 10) u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z3706,Z7414,Z187⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5191,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1892,(R Z6144 u105 105),Z1892,Z1892⟩,⟨Z2749,(R (R Z6901 u10 10) u74 74),Z2749,Z2749⟩⟩,⟨⟨Z360,Z3878,(R Z7559 u118 118),Z360⟩,⟨(R u25 Z1376 25),Z5368,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u48 Z2048 48),Z6288,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3075 u58 58),(R (R Z7040 u10 10) u74 74),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z634,Z4772,(R Z7797 u105 105),Z634⟩,⟨(R u96 Z1557 96),Z5704,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),Z6568,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,Z7151,Z3264,Z3264⟩⟩,⟨⟨Z883,Z5013,Z883,Z883⟩,⟨Z1750,Z5951,Z1750,Z1750⟩,⟨(R u112 Z2432 112),(R (R Z6758 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3489,(R (R Z7270 u10 10) u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z256,Z3764,Z7455,Z256⟩,⟨(R u85 Z1175 85),Z5226,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1934,(R (R Z6184 u10 10) u74 74),Z1934,Z1934⟩,⟨Z2840,Z6930,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z443 65),Z4172,(R Z7605 u105 105),(R u65 Z443 65)⟩,⟨Z1413,Z5415,Z1413,Z1413⟩,⟨(R (R Z2109 u9 9) u57 57),Z6342,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3113,Z7062,Z3113,Z3113⟩⟩,⟨⟨(R Z666 u69 69),Z4841,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1600 96),Z5746,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2329,Z6608,Z2329,Z2329⟩,⟨Z3324,(R (R (R Z7181 u10 10) u74 74) u105 105),Z3324,Z3324⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5064,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1798,Z5994,Z1798,Z1798⟩,⟨(R u112 Z2478 112),Z6792,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3553,Z7301,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7312,(R u65 Z21 65)⟩,⟨Z968,Z5069,Z968,Z968⟩,⟨(R Z1815 u115 115),(R Z6004 u105 105),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u112 Z2483 112),Z6800,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3773,Z7462,(R Z270 u2 2)⟩,⟨(R u85 Z1186 85),Z5247,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1951,(R (R Z6198 u10 10) u74 74),Z1951,Z1951⟩,⟨(R u119 Z2873 119),(R Z6939 u105 105),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z522,Z4232,(R (R Z7613 u105 105) u118 118),Z522⟩,⟨(R u32 Z1426 32),Z5476,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2159 u10 10) u58 58),Z6361,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨Z3121,Z7069,Z3121,Z3121⟩⟩,⟨⟨Z679,Z4859,Z679,Z679⟩,⟨(R u96 Z1605 96),Z5759,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2337,Z6628,Z2337,Z2337⟩,⟨Z3331,(R (R Z7188 u10 10) u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R Z7357 u118 118),(R u65 Z118 65)⟩,⟨Z1015,Z5132,Z1015,Z1015⟩,⟨Z1848,Z6050,Z1848,Z1848⟩,⟨Z2645,Z6850,Z2645,Z2645⟩⟩,⟨⟨Z303,Z3829,(R Z7496 u118 118),Z303⟩,⟨(R u32 Z1221 32),Z5267,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1998 u55 55),(R (R (R Z6216 u10 10) u74 74) u118 118),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u122 Z2994 122),(R Z6966 u118 118),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z560,Z4556,(R Z7743 u118 118),Z560⟩,⟨(R u25 Z1472 25),Z5583,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2223,Z6418,Z2223,Z2223⟩,⟨(R Z3155 u117 117),Z7093,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z738,Z4915,Z738,Z738⟩,⟨(R u96 Z1647 96),Z5814,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6712,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,(R (R (R Z7210 u10 10) u74 74) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z173,Z3666,Z7397,Z173⟩,⟨Z1036,Z5164,Z1036,Z1036⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨Z2680,(R (R Z6884 u10 10) u74 74),Z2680,Z2680⟩⟩,⟨⟨Z345,Z3866,Z7540,Z345⟩,⟨(R u25 Z1309 25),Z5308,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u119 Z2022 119),Z6264,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3035,(R Z7016 u105 105),Z3035,Z3035⟩⟩,⟨⟨Z616,Z4731,Z7774,Z616⟩,⟨(R u32 Z1523 32),Z5671,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),(R Z6542 u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,Z7136,Z3234,Z3234⟩⟩,⟨⟨Z774,Z4965,Z774,Z774⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5867,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),(R Z6743 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3449,(R (R Z7255 u10 10) u74 74),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z192,Z3719,Z7421,Z192⟩,⟨(R Z1120 u21 21),Z5202,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1899,Z6162,Z1899,Z1899⟩,⟨(R Z2757 u50 50),(R (R Z6908 u10 10) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z378,Z3883,(R Z7590 u105 105),Z378⟩,⟨Z1396,Z5386,Z1396,Z1396⟩,⟨(R u112 Z2065 112),Z6300,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z3082 122),(R (R Z7047 u10 10) u74 74),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R Z644 u9 9),Z4778,Z7807,(R Z644 u9 9)⟩,⟨(R u32 Z1573 32),Z5714,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z6578,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7158 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z920,Z5030,Z920,Z920⟩,⟨Z1760,(R (R Z5964 u10 10) u74 74),Z1760,Z1760⟩,⟨(R u112 Z2437 112),Z6769,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3498,(R (R (R Z7277 u10 10) u74 74) u105 105),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,Z7318,(R u65 Z32 65)⟩,⟨(R (R Z986 u81 81) u115 115),Z5077,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1820,(R Z6012 u118 118),Z1820,Z1820⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6808,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z288,Z3799,(R Z7472 u105 105),Z288⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5253,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1959,(R (R Z6202 u10 10) u74 74),Z1959,Z1959⟩,⟨(R u113 Z2930 113),Z6949,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4296,Z7621,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5500,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2184 u74 74) u105 105),Z6368,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R Z3128 u57 57),(R Z7075 u105 105),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z695,Z4866,Z695,Z695⟩,⟨Z1624,Z5779,Z1624,Z1624⟩,⟨(R Z2344 u105 105),(R (R Z6636 u105 105) u118 118),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3339,(R (R Z7194 u10 10) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7363 u105 105),(R u65 Z128 65)⟩,⟨Z1019,Z5138,Z1019,Z1019⟩,⟨Z1853,Z6070,Z1853,Z1853⟩,⟨(R (R Z2651 u50 50) u51 51),Z6857,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z310,Z3852,(R Z7524 u105 105),Z310⟩,⟨(R u96 Z1236 96),Z5277,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2007,(R (R Z6230 u10 10) u74 74),Z2007,Z2007⟩,⟨(R u122 Z2998 122),Z6995,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z564,Z4619,(R (R Z7749 u105 105) u118 118),Z564⟩,⟨(R u25 Z1485 25),Z5643,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2234,Z6426,Z2234,Z2234⟩,⟨Z3166,Z7099,Z3166,Z3166⟩⟩,⟨⟨Z743,Z4923,Z743,Z743⟩,⟨(R u96 Z1651 96),Z5837,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z6717,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3427,(R (R Z7218 u10 10) u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z180,Z3677,Z7403,Z180⟩,⟨Z1040,Z5182,Z1040,Z1040⟩,⟨Z1879,Z6130,Z1879,Z1879⟩,⟨(R (R Z2705 u21 21) u55 55),Z6888,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩⟩,⟨⟨(R Z349 u69 69),Z3871,(R Z7546 u105 105),(R Z349 u69 69)⟩,⟨(R u122 Z1351 122),Z5323,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2035 48),Z6269,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3046 u115 115),Z7025,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z621,Z4741,(R Z7780 u105 105),Z621⟩,⟨(R u32 Z1534 32),Z5692,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z6548,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3250,(R Z7140 u118 118),Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4992,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5871,Z1723,Z1723⟩,⟨(R u48 Z2409 48),(R (R Z6749 u10 10) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R (R Z7259 u10 10) u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3756,(R Z7446 u105 105),(R u1 Z201 1)⟩,⟨(R u85 Z1127 85),Z5207,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6168,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u119 Z2823 119),(R (R (R Z6912 u10 10) u74 74) u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z385,Z4100,Z7596,Z385⟩,⟨Z1406,Z5404,Z1406,Z1406⟩,⟨(R u112 Z2073 112),Z6316,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z3093 122),Z7053,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z651,Z4795,(R Z7821 u105 105),Z651⟩,⟨(R u32 Z1577 32),Z5724,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2308,Z6594,Z2308,Z2308⟩,⟨Z3317,Z7172,Z3317,Z3317⟩⟩,⟨⟨Z926,Z5055,Z926,Z926⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u48 Z2471 48),Z6780,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3505,(R (R (R Z7285 u10 10) u74 74) u118 118),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3614,(R Z7325 u105 105),(R u65 Z65 65)⟩,⟨Z991,Z5097,Z991,Z991⟩,⟨Z1828,Z6028,Z1828,Z1828⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z6816,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨(R Z294 u69 69),Z3810,Z7478,(R Z294 u69 69)⟩,⟨(R u119 Z1194 119),Z5259,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1975 u118 118),(R (R (R Z6206 u10 10) u74 74) u105 105),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u122 Z2982 122),Z6953,(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z543,Z4404,Z7632,Z543⟩,⟨(R u96 Z1450 96),Z5508,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2200,Z6378,Z2200,Z2200⟩,⟨Z3135,Z7081,Z3135,Z3135⟩⟩,⟨⟨Z707,Z4893,Z707,Z707⟩,⟨(R u32 Z1632 32),Z5787,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,(R Z6656 u118 118),Z2348,Z2348⟩,⟨Z3357,(R (R Z7200 u10 10) u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R Z7370 u105 105),Z141⟩,⟨Z1024,Z5143,Z1024,Z1024⟩,⟨Z1860,(R Z6082 u118 118),Z1860,Z1860⟩,⟨Z2672,(R Z6863 u105 105),Z2672,Z2672⟩⟩,⟨⟨Z320,Z3857,Z7530,Z320⟩,⟨(R u96 Z1244 96),Z5293,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2014,Z6240,Z2014,Z2014⟩,⟨Z3009,Z7003,Z3009,Z3009⟩⟩,⟨⟨Z590,Z4700,Z7757,Z590⟩,⟨Z1502,Z5657,Z1502,Z1502⟩,⟨(R Z2238 u105 105),Z6442,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3184 u58 58),Z7105,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z761,Z4928,Z761,Z761⟩,⟨(R u96 Z1655 96),Z5858,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z6733,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,(R (R (R Z7222 u10 10) u74 74) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3701,Z7409,Z184⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5186,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1886,Z6138,Z1886,Z1886⟩,⟨Z2743,(R Z6894 u105 105),Z2743,Z2743⟩⟩,⟨⟨Z354,Z3875,(R Z7552 u118 118),Z354⟩,⟨(R u25 Z1371 25),Z5359,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u48 Z2044 48),(R Z6276 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3051 u115 115),(R (R Z7037 u10 10) u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z628,Z4757,(R Z7789 u118 118),Z628⟩,⟨(R u96 Z1548 96),Z5700,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),Z6562,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3255 119),Z7146,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5002,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5914,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2429 112),(R (R Z6755 u10 10) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3465,(R (R (R Z7265 u10 10) u74 74) u105 105),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z247,Z3761,Z7452,Z247⟩,⟨(R (R Z1170 u21 21) u55 55),Z5223,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1930,(R (R Z6178 u10 10) u74 74),Z1930,Z1930⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6922,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z403,Z4147,(R Z7600 u118 118),Z403⟩,⟨(R Z1410 u89 89),Z5409,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2105 u9 9),(R Z6324 u105 105),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3107,Z7059,Z3107,Z3107⟩⟩,⟨⟨Z660,Z4816,(R Z7835 u118 118),Z660⟩,⟨(R u32 Z1581 32),Z5743,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2314,(R Z6602 u105 105),Z2314,Z2314⟩,⟨Z3321,(R (R Z7178 u10 10) u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z934 u81 81),Z5060,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5990,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2475 112),Z6787,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3536,Z7297,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3618,Z7353,(R Z87 u74 74)⟩,⟨Z999,Z5116,Z999,Z999⟩,⟨Z1844,Z6038,Z1844,Z1844⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6846,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨(R Z298 u69 69),Z3817,Z7491,(R Z298 u69 69)⟩,⟨(R u32 Z1210 32),Z5263,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1981,(R (R Z6210 u10 10) u74 74),Z1981,Z1981⟩,⟨(R u122 Z2988 122),Z6962,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z550,Z4496,(R Z7736 u118 118),Z550⟩,⟨(R u96 Z1457 96),Z5541,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2206,Z6410,Z2206,Z2206⟩,⟨Z3147,Z7087,Z3147,Z3147⟩⟩,⟨⟨Z724,Z4904,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5808,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z6684 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3385,(R (R Z7206 u10 10) u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3660,(R Z7381 u105 105),Z161⟩,⟨Z1030,Z5147,Z1030,Z1030⟩,⟨Z1867,(R (R Z6102 u10 10) u74 74),Z1867,Z1867⟩,⟨(R Z2676 u115 115),Z6872,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z332,Z3861,(R Z7534 u118 118),Z332⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5303,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2018,Z6256,Z2018,Z2018⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7009 u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z611,Z4719,Z7768,Z611⟩,⟨(R u85 Z1512 85),Z5666,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2243 48),Z6534,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3211,(R Z7130 u105 105),Z3211,Z3211⟩⟩,⟨⟨Z768,Z4940,Z768,Z768⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5863,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨Z3443,(R (R Z7249 u10 10) u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z188,Z3708,Z7415,Z188⟩,⟨Z1095,Z5192,Z1095,Z1095⟩,⟨Z1893,Z6146,Z1893,Z1893⟩,⟨Z2750,(R (R Z6902 u10 10) u74 74),Z2750,Z2750⟩⟩,⟨⟨Z366,Z3879,(R Z7560 u118 118),Z366⟩,⟨Z1380,Z5373,Z1380,Z1380⟩,⟨(R u48 Z2050 48),Z6290,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3077,(R (R Z7043 u10 10) u74 74),Z3077,Z3077⟩⟩,⟨⟨Z638,Z4773,(R (R Z7798 u105 105) u118 118),Z638⟩,⟨(R u96 Z1558 96),Z5705,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z6570,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7152 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z894,Z5014,Z894,Z894⟩,⟨Z1751,Z5956,Z1751,Z1751⟩,⟨(R u112 Z2433 112),(R (R (R Z6759 u10 10) u74 74) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3491,(R (R Z7271 u10 10) u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z261,Z3765,(R Z7456 u118 118),Z261⟩,⟨(R u85 Z1177 85),Z5229,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1941,(R (R Z6193 u10 10) u74 74),Z1941,Z1941⟩,⟨Z2853,Z6932,Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4191,(R Z7607 u118 118),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1419 32),Z5416,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z6344,Z2136,Z2136⟩,⟨Z3114,(R Z7063 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R Z668 u69 69),Z4843,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),Z5748,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2330,(R Z6612 u118 118),Z2330,Z2330⟩,⟨Z3325,(R (R Z7182 u10 10) u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5065,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1800,Z5996,Z1800,Z1800⟩,⟨(R u112 Z2479 112),Z6796,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3555,(R Z7302 u118 118),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39884 ok39884)
