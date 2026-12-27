import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s40941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 1062940778772709414) (lf 57349)) (node (lf 11342766245) (lf 1144024267454660680) (lf 11342766245) (lf 11342766245)) (node (lf 50033081294923) (lf 981886985428484148) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105561) (lf 7305793433487435923464) (lf 2105561) (lf 2105561))) (node (node (lf 43432789811215) (lf 3375473) (lf 891820486546735172) (lf 43432789811215)) (node (lf 16174686381) (lf 7822131139562495524888) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 1157554855733985288) (lf 7583965261) (lf 7583965261)) (node (lf 9298226494919463764140) (lf 9002758783581515202574) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428900450345598984) (lf 810737553325326360) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 9298086838244058185752) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 909817295487451172) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654554370230) (lf 9076545764274534137878) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 105014032031887) (lf 810742501865848876) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515697) (lf 7822320294045380313118) (lf 1515697) (lf 1515697)) (node (lf 8191345281055680184474) (lf 129753177604204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 9076680874462378754074) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 891803993872318502) (lf 4764917767)) (node (lf 2441260) (lf 1117009266760155220) (lf 2441260) (lf 2441260)) (node (lf 59928551710789) (lf 9372062982216054931510) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676933) (lf 909801899707416584) (lf 15906676933) (lf 15906676933))) (node (node (lf 927837191354318991) (lf 3473785) (lf 8707773038774536716358) (lf 927837191354318991)) (node (lf 11363716799950966136868) (lf 7895963151853741735960) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 1107974028549603342) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 882783600478027790) (lf 1974385) (lf 1974385))) (node (node (lf 50029859676187) (lf 1134996726496591896) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 9371702679952213475356) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571222) (lf 1157559255793827878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 207816020156506) (lf 7453376400973216923670) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 1319071) (lf 981880387217866798) (lf 1319071) (lf 1319071)) (node (lf 1459212463857270853) (lf 8043591156435308150824) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853205) (lf 5682272789415183171592) (lf 14832853205) (lf 14832853205)) (node (lf 3375385) (lf 9076861018447473901594) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261177481) (lf 3440975) (lf 891820483057057842) (lf 110512261177481)) (node (lf 1433647) (lf 1117024659922944112) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 1144034164602814554) (lf 15906480325) (lf 15906480325)) (node (lf 16711753897) (lf 7748308128972945932302) (lf 16711753897) (lf 16711753897))) (node (node (lf 14026940553) (lf 3383707) (lf 9003074068540780544074) (lf 14026940553)) (node (lf 65425170161687) (lf 7895990173451506008088) (lf 65425170161687) (lf 65425170161687)) (node (lf 64327403610181) (lf 738678859909857306) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 9003074035555431710734) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286173) (lf 1080953531236483100) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 6641584558137745408030) (lf 4228243487) (lf 4228243487)) (node (lf 14564384981) (lf 945863684692525124) (lf 14564384981) (lf 14564384981)) (node (lf 9445872510601273245884) (lf 6125057707475405668378) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125905692598437) (lf 102266796531766) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302181895) (lf 8043681228427855724584) (lf 5302181895) (lf 5302181895)) (node (lf 6376054863) (lf 7453178234893030866952) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 909817289648783396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11611119755) (lf 3359067) (lf 1107996566926999602) (lf 11611119755)) (node (lf 3288719405) (lf 1144016569598197776) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 9298140914424935563348) (lf 13893198023) (lf 13893198023)) (node (lf 1639378441600868396) (lf 6125057700878335901710) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 47830836371463) (lf 918823943845543952) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825655861) (lf 9150404799263056248856) (lf 3825655861) (lf 3825655861)) (node (lf 16443416773) (lf 1157554856941944858) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511255) (lf 693636814174634006) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 17044242358287) (lf 783718705078321192) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 7379508364282998194206) (lf 516145) (lf 516145)) (node (lf 52232909905995) (lf 1107994368642302022) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 9002758790178584969242) (lf 2105593) (lf 2105593))) (node (node (lf 10846928735012546469894) (lf 113262181245006) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 119310502125765) (lf 9298086849239174463532) (lf 119310502125765) (lf 119310502125765)) (node (lf 9371950412022486253726) (lf 7231871349203642138632) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162411) (lf 7748542328248197529636) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 13020446858) (lf 3359031) (lf 7305793449980110340134) (lf 13020446858)) (node (lf 12416524455) (lf 1135019267223158860) (lf 12416524455) (lf 12416524455)) (node (lf 181425459019851) (lf 900822192269885494) (lf 181425459019851) (lf 181425459019851)) (node (lf 9445732885817342951584) (lf 9002893888271801679880) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3482023) (lf 9076707919149887209540) (lf 43433863667727)) (node (lf 8855234388183685070992) (lf 9150296712871999160344) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 1157560353292206088) (lf 7583965201) (lf 7583965201)) (node (lf 17114734799) (lf 891790796242960398) (lf 17114734799) (lf 17114734799))) (node (node (lf 10330573028833030774792) (lf 102265521373208) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9150418326558640242840) (lf 9371909843336049639448) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631495) (lf 1157559255659610148) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710125068344) (lf 909809593067388950) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 122606218043535) (lf 927836092177694764) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105521) (lf 9298059819944828796958) (lf 2105521) (lf 2105521)) (node (lf 999919527894007962) (lf 5682236760618164142088) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 8707755000186771390490) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134925950983) (lf 3342663) (lf 9076707902657212792870) (lf 40134925950983)) (node (lf 7315267629) (lf 1080981569252753494) (lf 7315267629) (lf 7315267629)) (node (lf 114912724082885) (lf 981894682412531784) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369543845) (lf 9076861008551869251592) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898505) (lf 3219847) (lf 8707809067571555745862) (lf 44531361898505)) (node (lf 16443220149) (lf 9371702677753190219800) (lf 16443220149) (lf 16443220149)) (node (lf 185823505580115) (lf 738672804677034006) (lf 185823505580115) (lf 185823505580115)) (node (lf 1657395039200477232) (lf 9002902898769591320590) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 87421711769739) (lf 783715955829489692) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685107357) (lf 9371765730346996776988) (lf 12685107357) (lf 12685107357)) (node (lf 1777753) (lf 141300398063666) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 9076689879462610255894) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 8043600163634562908200) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 7231799291609604079624) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 1107970178916728858) (lf 3490073) (lf 3490073)))) (node (node (node (lf 109962438246537) (lf 3227987) (lf 1098986069003108402) (lf 109962438246537)) (node (lf 3154436111) (lf 1144050655733727352) (lf 3154436111) (lf 3154436111)) (node (lf 44535523139599) (lf 9298122893429356281928) (lf 44535523139599) (lf 44535523139599)) (node (lf 136354744303784) (lf 675618017618608142) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 14295670937) (lf 3506559) (lf 1107996567195795530) (lf 14295670937)) (node (lf 135802102669479) (lf 9371729699350954491928) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 882794047985975322) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675407238955171892) (lf 1098956382592204814) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10478164998020239958042) (lf 810737553727979550) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325103) (lf 9150341752166807830558) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 1098986072023400516) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893308837950) (lf 7453223280784909303834) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1026915284316102818) (lf 954863187500105782) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 963883583378350274) (lf 8043744278822639026216) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6375989279) (lf 9076491713382424199176) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 90168141168676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13758603409) (lf 3440993) (lf 1108000964973576242) (lf 13758603409)) (node (lf 3288703017) (lf 6198808653873847435288) (lf 3288703017) (lf 3288703017)) (node (lf 13893197967) (lf 141303082745889) (lf 13893197967) (lf 13893197967)) (node (lf 139104127639725) (lf 7453223274187839537166) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256777044238889312262) (lf 981874338628845584) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825639465) (lf 927843788020891672) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 1157560354500165658) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800663) (lf 7305649325995941199894) (lf 8523800663) (lf 8523800663))) (node (node (lf 52228882915343) (lf 102265857007656) (lf 52228882915343) (lf 52228882915343)) (node (lf 466993) (lf 900822190659272734) (lf 466993) (lf 466993)) (node (lf 67626072694859) (lf 1098989370558283850) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195139) (lf 891797393312727066) (lf 3195139) (lf 3195139))) (node (node (lf 100066833784994) (lf 119859855179866) (lf 100066833784994) (lf 100066833784994)) (node (lf 114912455614601) (lf 7379508373079091216430) (lf 114912455614601) (lf 114912455614601)) (node (lf 761889) (lf 8707610875103090622472) (lf 761889) (lf 761889)) (node (lf 3309867) (lf 8707809048879858073636) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1006706695) (lf 3440961) (lf 9002893904764476096550) (lf 1006706695)) (node (lf 101716168319113) (lf 981897979403911246) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416439435) (lf 7896107283534492270646) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925315) (lf 8707754990291166740488) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 3277173) (lf 9076743947946906239044) (lf 96217938927759)) (node (lf 20535754803) (lf 6420223625954293252120) (lf 20535754803) (lf 20535754803)) (node (lf 14027448465) (lf 738678859104550926) (lf 14027448465) (lf 14027448465)) (node (lf 17114685615) (lf 1098956382189010958) (lf 17114685615) (lf 17114685615))) (node (node (lf 101715094462601) (lf 918823944382414872) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466222637210) (lf 7379409283991684235292) (lf 104466222637210) (lf 104466222637210)) (node (lf 118211661586583) (lf 141298251022372) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 1107967979624480790) (lf 16712130745) (lf 16712130745))) (node (node (lf 8191210140627843104918) (lf 810743601377476654) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 9298239963929923944478) (lf 1630403) (lf 1630403)) (node (lf 8389369947) (lf 7231763262812585050120) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 7748542322750639390746) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 9076743931454231822374) (lf 22541666230281)) (node (lf 59927477723173) (lf 1135024766928781398) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980293) (lf 1117004870257147980) (lf 13758980293) (lf 13758980293)) (node (lf 196820500791334) (lf 1107960283312078856) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 10035389090458612408334) (lf 3342715) (lf 9003074066341757288518) (lf 10035389090458612408334)) (node (lf 31339772796967) (lf 7895981166252251250712) (lf 31339772796967) (lf 31339772796967)) (node (lf 117661972979906) (lf 882787998994300950) (lf 117661972979906) (lf 117661972979906)) (node (lf 1974481) (lf 8707773007988211138574) (lf 1974481) (lf 1974481))) (node (node (lf 120407060603019) (lf 900809546141335580) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091061) (lf 963872585308356636) (lf 16980091061) (lf 16980091061)) (node (lf 5973401625) (lf 115454224252961) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 909809596288811030) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 24741763391493) (lf 900818892459933748) (lf 24741763391493) (lf 24741763391493)) (node (lf 1026937276696404162) (lf 927843789094633512) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14832738461) (lf 9002686722688942260232) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 7453232293481722200100) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1269899) (lf 3391829) (lf 945864778902454322) (lf 1269899)) (node (lf 11879702695) (lf 837756401773428752) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720623630) (lf 9298140910026889052236) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 15906726091) (lf 7231817309306648477710) (lf 15906726091) (lf 15906726091))) (node (node (lf 116560313417880) (lf 734173610343907344) (lf 1108000965242306642) (lf 116560313417880)) (node (lf 135802505322647) (lf 7896017195049270280216) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804051) (lf 1157533966220705818) (lf 14832804051) (lf 14832804051)) (node (lf 139104664330421) (lf 693636809342795798) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14832345243) (lf 900809546275553310) (lf 14832345243) (lf 14832345243)) (node (lf 12819292319) (lf 8855211861385427648542) (lf 12819292319) (lf 12819292319)) (node (lf 14564270233) (lf 141300398506052) (lf 14564270233) (lf 14564270233)) (node (lf 1153061708849987774) (lf 9076536759274302636058) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 30239724216359) (lf 981891933365026870) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661570228418) (lf 9371765739143089799212) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587355) (lf 7305649318299359805448) (lf 17114587355) (lf 17114587355)) (node (lf 3260709) (lf 9076680879959936892964) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112160656195722) (lf 3539297) (lf 129750560243762) (lf 112160656195722)) (node (lf 7583703081) (lf 6346391613663047041048) (lf 7583703081) (lf 7583703081)) (node (lf 14966972559) (lf 725164211529007112) (lf 14966972559) (lf 14966972559)) (node (lf 132507057627309) (lf 9076536752677232869390) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782161559) (lf 1144003925214478352) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639529) (lf 7822320290746845429784) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 747687708901818404) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672215) (lf 738672810448420886) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431767) (lf 963862690173468712) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564857) (lf 963872585442574366) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357961242) (lf 111058862293025) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 1098962979258777626) (lf 3260675) (lf 3260675))) (node (node (lf 31338833174565) (lf 138550948683900) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399365) (lf 7527172397661583638574) (lf 14027399365) (lf 14027399365)) (node (lf 1827025) (lf 882780298319118344) (lf 1827025) (lf 1827025)) (node (lf 3506477) (lf 1062939680201080868) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1543626759) (lf 3547567) (lf 7748524314949199642662) (lf 1543626759)) (node (lf 12416524425) (lf 1135020368882270286) (lf 12416524425) (lf 12416524425)) (node (lf 8634058124478159274122) (lf 9371900852629469298742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007269) (lf 7748542312855034740744) (lf 2007269) (lf 2007269))) (node (node (lf 113811198828687) (lf 3375481) (lf 9076897070334237114436) (lf 113811198828687)) (node (lf 64325524299827) (lf 7379454317788934766616) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948553) (lf 891801246435426318) (lf 16174948553) (lf 16174948553)) (node (lf 139654084772014) (lf 7453367389375915655182) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 14563877001) (lf 963859940656201752) (lf 14563877001) (lf 14563877001)) (node (lf 4094074925) (lf 837761900136955932) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068439) (lf 909818394999078950) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812229816) (lf 7748515298953851863062) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270367) (lf 900827139535339566) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 6715425583125804515368) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 8707502788712033533960) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 8707809043382299934746) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605864921497911300) (lf 3391821) (lf 1062940779712708646) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 1080983770423492698) (lf 12684992677) (lf 12684992677)) (node (lf 14027432133) (lf 981902378993926230) (lf 14027432133) (lf 14027432133)) (node (lf 15369576617) (lf 675618012786769934) (lf 15369576617) (lf 15369576617))) (node (node (lf 14026940559) (lf 3441021) (lf 1098987168917782598) (lf 14026940559)) (node (lf 34638307680279) (lf 7379481339386699038744) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972369477) (lf 1107967980363235350) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177905) (lf 8707809036785230168078) (lf 16175177905) (lf 16175177905))) (node (node (lf 981871590655615114) (lf 954852741669879836) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564735) (lf 1135009371148746780) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 891820489163980868) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609204256988) (lf 9003074039953478221846) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1315075283132653572) (lf 981891933230809140) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5302198343) (lf 7527172394363048755240) (lf 5302198343) (lf 5302198343)) (node (lf 6376087639) (lf 6125012661583527231496) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 9076545771971115532324) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624369291) (lf 3424599) (lf 108859839004722) (lf 13624369291)) (node (lf 11745419407) (lf 9371765723749927010320) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 9372062994310682837068) (lf 14027448519) (lf 14027448519)) (node (lf 68727060930605) (lf 8707556835206096961550) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 30238650343447) (lf 819744752043212816) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974287310998) (lf 7600878297068635340824) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564368581) (lf 1157540563290570778) (lf 14564368581) (lf 14564368581)) (node (lf 1117027413064843444) (lf 7748326147769501958166) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1810589) (lf 963877533244899358) (lf 1810589) (lf 1810589)) (node (lf 17114325151) (lf 8855220868584682405918) (lf 17114325151) (lf 17114325151)) (node (lf 51133398278171) (lf 1157554859894734918) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056889) (lf 7305658335394219212826) (lf 1056889) (lf 1056889))) (node (node (lf 2751782919) (lf 1144014371850010678) (lf 2751782919) (lf 2751782919)) (node (lf 44535120453641) (lf 8043699245025388494892) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967038111) (lf 9002749773083725561864) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 8707755005684329529380) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1171471) (lf 3244397) (lf 7748524331441874059332) (lf 1171471)) (node (lf 11879702673) (lf 837756402310299672) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 1157533965012746248) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 7305658328797149446158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117659959230615) (lf 878294296514854936) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416639129) (lf 9371864807339775852568) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151126) (lf 891802890870751265) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139654621749462) (lf 7453232285785140805654) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 86441664369572614550765582) (lf 1116985077504344104) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 1135009371282964510) (lf 1548473) (lf 1548473)) (node (lf 122610245066907) (lf 1157554860700041298) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 7453367395972985421850) (lf 3326211) (lf 3326211))) (node (node (lf 10920724719606218129416) (lf 981894680869027912) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399305) (lf 8043681231726390607918) (lf 14027399305) (lf 14027399305)) (node (lf 1810641) (lf 1062924286098292744) (lf 1810641) (lf 1810641)) (node (lf 3162419) (lf 882796790993535014) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 17314136068) (lf 3326259) (lf 1098969576328544294) (lf 17314136068)) (node (lf 97318121824393) (lf 963882483530252364) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290627659) (lf 9371864822732938641460) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1777825) (lf 7453367386077380771848) (lf 1777825) (lf 1777825))) (node (node (lf 43433863553039) (lf 3408241) (lf 7748542345840383574084) (lf 43433863553039)) (node (lf 11879653521) (lf 7895918115857467949080) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 1098966828892192776) (lf 5436448785) (lf 5436448785)) (node (lf 17114734827) (lf 9076545759876487626766) (lf 17114734827) (lf 17114734827))) (node (node (lf 10330573015638421454856) (lf 878300893584719896) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416524441) (lf 7896161310237346398232) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415303) (lf 1157536165915082788) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 747680009703178262) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076303) (lf 819749701120606252) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515681) (lf 7896107270340352737310) (lf 1515681) (lf 1515681)) (node (lf 999920078253867162) (lf 141303082860652) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 882790197547794458) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 7748542329347709157414) (lf 4765048839)) (node (lf 2441262) (lf 1135023665269669972) (lf 2441262) (lf 2441262)) (node (lf 59929625469003) (lf 9372080996614564446262) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906676901) (lf 8707809033486695284744) (lf 15906676901) (lf 15906676901))) (node (node (lf 927837191354310794) (lf 3506553) (lf 9002920943954426413126) (lf 927837191354310794)) (node (lf 12416622757) (lf 8043537104443686584344) (lf 12416622757) (lf 12416622757)) (node (lf 50033618231379) (lf 88520216494094) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200706640) (lf 7453376396575170412558) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 155033153011739) (lf 1144003925751349272) (lf 155033153011739) (lf 155033153011739)) (node (lf 8389107741) (lf 837764099160244252) (lf 8389107741) (lf 8389107741)) (node (lf 9076770979996205891734) (lf 1157560355305472038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 207816154374234) (lf 7748524306153106620438) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 1319069) (lf 981891932828155950) (lf 1319069) (lf 1319069)) (node (lf 1459208065542299652) (lf 9150395800859894513704) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832853197) (lf 6051207670890045292552) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 1062934182642941978) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261243017) (lf 3457359) (lf 909834881834975282) (lf 110512261243017)) (node (lf 3288719399) (lf 1135039058432458864) (lf 3288719399) (lf 3288719399)) (node (lf 15906611405) (lf 1144052856300486780) (lf 15906611405) (lf 15906611405)) (node (lf 136355549839560) (lf 8707538820807587446798) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 7674638256168252850312) (lf 3408255) (lf 1062960570922008650) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 8043564126041450856472) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200349672429731908) (lf 1157515274522755098) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727329169461) (lf 9076861011850404134926) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279055281669775386) (lf 1134996726765027356) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 8523341871) (lf 6715371534432717832222) (lf 8523341871) (lf 8523341871)) (node (lf 14564384969) (lf 1157540566109143108) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 738675004639838234) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 900819991971561526) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839052807) (lf 9150485872852442087464) (lf 5839052807) (lf 5839052807)) (node (lf 8523604055) (lf 7748326140072920563720) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 945846087204618276) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13758603403) (lf 3318163) (lf 111058862293042) (lf 13758603403)) (node (lf 3288719401) (lf 9371864802941729341456) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 9298276023513268551766) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639371844329504812) (lf 738668407570071566) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 47832447049751) (lf 927831143100301328) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655849) (lf 9297978751853001097240) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 1098966830100152346) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511223) (lf 6125057705276382412822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870935) (lf 878297596123529256) (lf 34636696870935) (lf 34636696870935)) (node (lf 499769) (lf 7896017198347805163550) (lf 499769) (lf 499769)) (node (lf 67626341195859) (lf 108862456676422) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105585) (lf 9076545766473557393434) (lf 2105585) (lf 2105585))) (node (node (lf 100617059377319) (lf 116560716128340) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512069) (lf 9371873825534146887724) (lf 13490512069) (lf 13490512069)) (node (lf 778333) (lf 7305658325498614562824) (lf 778333) (lf 778333)) (node (lf 3195179) (lf 9002920925262728740900) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 7453367402570055188518) (lf 2483101701)) (node (lf 11342766217) (lf 1144026466477916236) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 981886985562701878) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925349) (lf 9076680864566774104072) (lf 1925349) (lf 1925349))) (node (node (lf 9961593105864873607183) (lf 3506545) (lf 909834885056249924) (lf 9961593105864873607183)) (node (lf 168228903354419) (lf 9297870665461944008728) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 88519813840904) (lf 14027448525) (lf 14027448525)) (node (lf 17114734767) (lf 909805195020877838) (lf 17114734767) (lf 17114734767))) (node (node (lf 10268893321) (lf 107214867202072) (lf 10268893321) (lf 10268893321)) (node (lf 104466222637210) (lf 9372062965723380514840) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804653068499) (lf 1107975679092113444) (lf 135804653068499) (lf 135804653068499)) (node (lf 16712130805) (lf 945838390623223830) (lf 16712130805) (lf 16712130805))) (node (node (lf 122608365592727) (lf 963864889196724268) (lf 122608365592727) (lf 122608365592727)) (node (lf 2105505) (lf 8855355976573503766558) (lf 2105505) (lf 2105505)) (node (lf 1810525) (lf 6051171642093026263048) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 9002902905366661087258) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13745036271621) (lf 3424585) (lf 909818392381833254) (lf 13745036271621)) (node (lf 4094009381) (lf 1080981571400237142) (lf 4094009381) (lf 4094009381)) (node (lf 130306155323595) (lf 1117002671233892424) (lf 130306155323595) (lf 130306155323595)) (node (lf 974919) (lf 1062924287038291976) (lf 974919) (lf 974919))) (node (node (lf 44533509398537) (lf 3244411) (lf 9002956972751445442630) (lf 44533509398537)) (node (lf 16443154597) (lf 6420241640352802766872) (lf 16443154597) (lf 16443154597)) (node (lf 185823505596499) (lf 1157516373765963798) (lf 185823505596499) (lf 185823505596499)) (node (lf 13577380161132188794928) (lf 9076689875064563744782) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 102815008792731) (lf 819744752848519196) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091067) (lf 900822190525055004) (lf 16980091067) (lf 16980091067)) (node (lf 5973401685) (lf 108856349179937) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 7748542320551616135190) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368227) (lf 1144009973803499566) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 9150404808059149271080) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353237) (lf 7305586267904576503816) (lf 16980353237) (lf 16980353237)) (node (lf 3522841) (lf 747687701452734500) (lf 3522841) (lf 3522841)))) (node (node (node (lf 109962438312073) (lf 3277139) (lf 1107993268392067122) (lf 109962438312073)) (node (lf 4228243471) (lf 1144052854756982908) (lf 4228243471) (lf 4228243471)) (node (lf 43435743043599) (lf 7896134317226884448332) (lf 43435743043599) (lf 43435743043599)) (node (lf 136355549610152) (lf 6051225688587089690638) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 14295670941) (lf 3539327) (lf 9003074072938827055186) (lf 14295670941)) (node (lf 135802102669463) (lf 6715425574329711493144) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368595) (lf 882790198017556506) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028053) (lf 1107963581846962190) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1279072875734892573) (lf 819744752982736926) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 12819325087) (lf 837764099294461982) (lf 12819325087) (lf 12819325087)) (node (lf 16711885013) (lf 1157559257807093828) (lf 16711885013) (lf 16711885013)) (node (lf 17114783967) (lf 7748371185964799000602) (lf 17114783967) (lf 17114783967))) (node (node (lf 1026919682362613922) (lf 963870386754863158) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 963883583378350274) (lf 9150548923247225389096) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523603999) (lf 693629117593239560) (lf 8523603999) (lf 8523603999)) (node (lf 3522847) (lf 7305793448880598712356) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13758734481) (lf 3473761) (lf 115456908869682) (lf 13758734481)) (node (lf 3288702993) (lf 837755302798655512) (lf 3288702993) (lf 3288702993)) (node (lf 14966972615) (lf 134151224172660) (lf 14966972615) (lf 14966972615)) (node (lf 130307900154029) (lf 7748371179367729233934) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256777044239291965446) (lf 981891930814890000) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3825639449) (lf 963872585039921176) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 88521021800474) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800631) (lf 7453223278585886048278) (lf 8523800631) (lf 8523800631))) (node (node (lf 52231030431771) (lf 900812295390167080) (lf 52231030431771) (lf 52231030431771)) (node (lf 1056825) (lf 918836589168787486) (lf 1056825) (lf 1056825)) (node (lf 50033349713947) (lf 1098989368410800202) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 909811792090644506) (lf 3219847) (lf 3219847))) (node (node (lf 100067236438178) (lf 131953878917232) (lf 100067236438178) (lf 100067236438178)) (node (lf 14564270279) (lf 981886985025830958) (lf 14564270279) (lf 14564270279)) (node (lf 106390194915959185433296928) (lf 9002758780282980319240) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326251) (lf 9076743930354720194596) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1543577607) (lf 3473729) (lf 9076680881059448520742) (lf 1543577607)) (node (lf 12416524453) (lf 981897981551394894) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 9371846809433940754486) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925283) (lf 9002902895471056437256) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3309941) (lf 945863682075279428) (lf 113810124972175)) (node (lf 1482805) (lf 6641584554839210524696) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1157515273717448718) (lf 14027432137) (lf 14027432137)) (node (lf 15772278959) (lf 1107963581577969678) (lf 15772278959) (lf 15772278959))) (node (node (lf 119307280507017) (lf 927831143637172248) (lf 119307280507017) (lf 119307280507017)) (node (lf 12617998490) (lf 6420223628153316507676) (lf 12617998490) (lf 12617998490)) (node (lf 135804116164759) (lf 141298384650278) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114393) (lf 82471559774230) (lf 16712114393) (lf 16712114393))) (node (node (lf 8191210140627843104910) (lf 819750800632234030) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 6641611585233067819048) (lf 1663171) (lf 1663171)) (node (lf 6241869853) (lf 7305550239107557474312) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 8707773014585280905242) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 945847189400862758) (lf 40133852274697)) (node (lf 11068532865974057410596) (lf 1144031964036055126) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 130306960629963) (lf 1135019268766662732) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175112393) (lf 5682272792713718054926) (lf 16175112393) (lf 16175112393))) (node (node (lf 82209907429036952849072136) (lf 3375485) (lf 9076861042636729712710) (lf 82209907429036952849072136)) (node (lf 31339772796951) (lf 6641611576436974796824) (lf 31339772796951) (lf 31339772796951)) (node (lf 119860996235458) (lf 1062938032812687382) (lf 119860996235458) (lf 119860996235458)) (node (lf 1974449) (lf 9002920913168100835342) (lf 1974449) (lf 1974449))) (node (node (lf 120409073885339) (lf 900827138327379996) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 981886983817871388) (lf 12684992669) (lf 12684992669)) (node (lf 5973385289) (lf 141303082745906) (lf 5973385289) (lf 5973385289)) (node (lf 139104664527069) (lf 8707809041183276679190) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29139809902597) (lf 927840490224205876) (lf 29139809902597) (lf 29139809902597)) (node (lf 1026937276964839618) (lf 954865386858905640) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16980353181) (lf 9076473698983914684424) (lf 16980353181) (lf 16980353181)) (node (lf 3293467) (lf 7748380198661611896868) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1663115) (lf 3424597) (lf 1062958370958917682) (lf 1663115)) (node (lf 11879702671) (lf 7526983229984559317008) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720590862) (lf 9298239989218691383372) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1925323) (lf 7305604285601620901902) (lf 1925323) (lf 1925323))) (node (node (lf 14228553880) (lf 756694357259911184) (lf 1099008059638710380) (lf 14228553880)) (node (lf 135801968320663) (lf 837769596450029592) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 909815645750247450) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982748884) (lf 7231817313704694988822) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12684861595) (lf 900827138461597726) (lf 12684861595) (lf 12684861595)) (node (lf 17114325175) (lf 9297933719155262193694) (lf 17114325175) (lf 17114325175)) (node (lf 16711884953) (lf 909835987185123398) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 738675009471676442) (lf 2105473) (lf 2105473))) (node (node (lf 3154452519) (lf 1080963977066709046) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 900822191598796844) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 7453223270889304653832) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 882795695105933348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112161729937546) (lf 3359079) (lf 1108019656671526962) (lf 112161729937546)) (node (lf 7583703057) (lf 6420178589958019465240) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 1157515273314795528) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590605) (lf 738668412401909774) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782210711) (lf 734173610880778264) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639513) (lf 9150485864056349065240) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907527) (lf 1157516374705487908) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204444672183) (lf 747680004871340054) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664234464075638292494) (lf 981877088682983464) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564849) (lf 981886983952089118) (lf 1564849) (lf 1564849)) (node (lf 121510733439179) (lf 111061479931978) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 1107970178647736346) (lf 3285391) (lf 3285391))) (node (node (lf 22542605918217) (lf 139650460311678) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270277) (lf 7600959373956556062766) (lf 14564270277) (lf 14564270277)) (node (lf 2105567) (lf 891787497708077064) (lf 2105567) (lf 2105567)) (node (lf 3359023) (lf 9076897052742051069988) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 2617368583) (lf 3178821) (lf 8707755006783841157158) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 1144027565989544014) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 9371909859828724056118) (lf 1679437) (lf 1679437)) (node (lf 1876165) (lf 8707773004689676255240) (lf 1876165) (lf 1876165))) (node (node (lf 783713206245908618) (lf 3408249) (lf 1098986069406154820) (lf 783713206245908618)) (node (lf 64324987412517) (lf 7527028270378879615000) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 945844441963970574) (lf 14027399313) (lf 14027399313)) (node (lf 131957100495022) (lf 7748515294555805351950) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 119309428007049) (lf 963877532842246168) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074909) (lf 7379454319987958022172) (lf 4094074909) (lf 4094074909)) (node (lf 135804116066455) (lf 1157536166049300518) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979483) (lf 9002893895968383074326) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 927837191689322542) (lf 270365) (lf 270365)) (node (lf 42336097181701) (lf 7379508369780556333096) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389369933) (lf 9002650693891923230728) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 9002956948562189631514) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869319544422404) (lf 3440973) (lf 9076897053841562697766) (lf 79791760605869319544422404)) (node (lf 15906218149) (lf 1117012565295038554) (lf 15906218149) (lf 15906218149)) (node (lf 15906513101) (lf 1080983769819512922) (lf 15906513101) (lf 15906513101)) (node (lf 16712081609) (lf 7231799294908138962958) (lf 16712081609) (lf 16712081609))) (node (node (lf 114908697059465) (lf 3506557) (lf 1107994368172539974) (lf 114908697059465)) (node (lf 30239992635415) (lf 7527055291976643887128) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610195) (lf 1157560354231730198) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 9002956941965119864846) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952629915) (lf 963859940924637212) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309039) (lf 1144016570403504156) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 1157533969039278148) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609204256956) (lf 9076861016248450646038) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1315079681179164676) (lf 1080962877555081268) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 5839069255) (lf 7600959370658021179432) (lf 5839069255) (lf 5839069255)) (node (lf 6376087631) (lf 693629112761401352) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 747687706284572708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10537279627) (lf 3473751) (lf 945866977925742642) (lf 10537279627)) (node (lf 12819226767) (lf 918836588229263376) (lf 12819226767) (lf 12819226767)) (node (lf 114912858267791) (lf 9372081008709192351820) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722466349) (lf 9002704740385986658318) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47830836387863) (lf 102265521307664) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107986675685179542) (lf 7822239225953552613400) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16443449557) (lf 1062934181702803482) (lf 16443449557) (lf 16443449557)) (node (lf 1135041811574325428) (lf 8707556839604143472662) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14832607389) (lf 981874339568369694) (lf 14832607389) (lf 14832607389)) (node (lf 9371806279240076607646) (lf 9297942726354516951070) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626206978123) (lf 1098987168514752545) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056881) (lf 7453232287984164061210) (lf 1056881) (lf 1056881))) (node (node (lf 3691372583) (lf 1144021519950659638) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964745) (lf 9298077842039919706156) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114587343) (lf 9076536749378697986056) (lf 17114587343) (lf 17114587343)) (node (lf 3457321) (lf 9002902910864219226148) (lf 3457321) (lf 3457321)))) (node (node (node (lf 17043571204103) (lf 3309933) (lf 8707755023276515573828) (lf 17043571204103)) (node (lf 16174686383) (lf 7379409281792660979736) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 909815644542287880) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 7453232281387094294542) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870386419859607) (lf 774708756306296856) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622839) (lf 7822347312344609701912) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 891802896977936420) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139654621749430) (lf 7748380190965030502422) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 87421577519247) (lf 1134999476013858856) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 1144016570537721886) (lf 1548465) (lf 1548465)) (node (lf 122610245001371) (lf 141301338030162) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 7748515301152875118618) (lf 3350935) (lf 3350935))) (node (node (lf 97318121824421) (lf 1080973872671359048) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270217) (lf 9150485876150976970798) (lf 14564270217) (lf 14564270217)) (node (lf 2105565) (lf 1098953083654127624) (lf 2105565) (lf 2105565)) (node (lf 3195187) (lf 891803990382493734) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 1335435) (lf 3391797) (lf 1107976775717503014) (lf 1335435)) (node (lf 11879653543) (lf 981896879892283468) (lf 11879653543) (lf 11879653543)) (node (lf 181424653697099) (lf 9298122882434240004148) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105553) (lf 7748515291257270468616) (lf 2105553) (lf 2105553))) (node (node (lf 25840603750407) (lf 3441009) (lf 8707773037675025088580) (lf 25840603750407)) (node (lf 16174686377) (lf 8043492068447412797464) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 1157559253780561928) (lf 7583965257) (lf 7583965257)) (node (lf 16175161551) (lf 747675611656667150) (lf 16175161551) (lf 16175161551))) (node (node (lf 10330573028833030774806) (lf 819744752580083736) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622825) (lf 9150548914451132366872) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 1157540563961659428) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 882787994900512790) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122608365592731) (lf 102266125443116) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105529) (lf 8043681222930297585694) (lf 2105529) (lf 2105529)) (node (lf 999920078253801626) (lf 141303753949302) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 7453376403172240179226) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3342661) (lf 8707773021182350671910) (lf 1122313)) (node (lf 1417261) (lf 981902377450422358) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 954873084648259656) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547845) (lf 9002956938666584981512) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3539321) (lf 9076707920249398837318) (lf 1187857)) (node (lf 16443187381) (lf 9150341748868272947224) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157846528083) (lf 141296774627342) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1657395039200706608) (lf 7748524301755060109326) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 155037179543579) (lf 756694358065217564) (lf 155037179543579) (lf 155037179543579)) (node (lf 12685107381) (lf 837765198671888412) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061472918) (lf 91270270631974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 8707754997987748134934) (lf 2072701) (lf 2072701))) (node (node (lf 1319065) (lf 1080959579020197934) (lf 1319065) (lf 1319065)) (node (lf 1459212463588810756) (lf 9371756729744811786280) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16980353243) (lf 6124994647185017716744) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 9076897047244492931098) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92369178460297) (lf 3162451) (lf 945863679390810162) (lf 92369178460297)) (node (lf 3288719375) (lf 1144046257687216240) (lf 3288719375) (lf 3288719375)) (node (lf 8707854109071898132676) (lf 9371864833728054919240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136355549839528) (lf 9002686725987477143566) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 12147990681) (lf 3441023) (lf 9076897073632771997770) (lf 12147990681)) (node (lf 93696104730989123407757334) (lf 9150368770466037219352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262711230546) (lf 747686059164614682) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1675407239156768852) (lf 1062927585573175310) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1279072873855819802) (lf 756694358199435294) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 8523341855) (lf 837761900271173662) (lf 8523341855) (lf 8523341855)) (node (lf 16711885015) (lf 1062957275004371012) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 7231862351899992031258) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229502117) (lf 918834390481076278) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512367419398) (lf 9298059825442386935848) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 6376054815) (lf 8707556831907562078216) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 1062939679261081636) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13758734475) (lf 3375457) (lf 1062964968028782642) (lf 13758734475)) (node (lf 3288719377) (lf 9298086833846011674640) (lf 3288719377) (lf 3288719377)) (node (lf 14966972619) (lf 9298239996915272777818) (lf 14966972619) (lf 14966972619)) (node (lf 1639378441399271468) (lf 7231862345302922264590) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10256632915856673923078) (lf 963859940119330832) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3825655833) (lf 9371765728147973521432) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 1157559254988521498) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 738672805616582678) (lf 8121147479) (lf 8121147479))) (node (node (lf 52228882915351) (lf 810740302842593320) (lf 52228882915351) (lf 52228882915351)) (node (lf 499761) (lf 837769596852682782) (lf 499761) (lf 499761)) (node (lf 67626341195851) (lf 141300532723782) (lf 67626341195851) (lf 67626341195851)) (node (lf 3162371) (lf 747682208726433818) (lf 3162371) (lf 3162371))) (node (node (lf 819750800968704162) (lf 117660227756118) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 110514274869385) (lf 9298140892434703007788) (lf 110514274869385) (lf 110514274869385)) (node (lf 778321) (lf 7453232278088559411208) (lf 778321) (lf 778321)) (node (lf 3244331) (lf 9076707901557701165092) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 4630585349) (lf 3375425) (lf 7748515307749944885286) (lf 4630585349)) (node (lf 97318121808009) (lf 1144026468625399884) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813212455051) (lf 1135009372893577270) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876163) (lf 7453376393276635529224) (lf 1876163) (lf 1876163))) (node (node (lf 9961593105864873598982) (lf 3539313) (lf 8707809066472044118084) (lf 9961593105864873598982)) (node (lf 168228903354419) (lf 9371657641756916432920) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448521) (lf 725164211931660302) (lf 14027448521) (lf 14027448521)) (node (lf 16174932143) (lf 945833992576712718) (lf 16174932143) (lf 16174932143))) (node (node (lf 12416393367) (lf 900809545872900120) (lf 12416393367) (lf 12416393367)) (node (lf 12752224443) (lf 6198817663272125448220) (lf 12752224443) (lf 12752224443)) (node (lf 122609976631447) (lf 1157560355171254308) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554777) (lf 1062931982679687190) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7010483411371519295630) (lf 981891932693938220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445588753034933305504) (lf 9298077834343338311710) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 6124958618387998687240) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 9076689881661633511450) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541129293829) (lf 3162443) (lf 8707809049979369701414) (lf 22541129293829)) (node (lf 7315234853) (lf 1117010366271782998) (lf 7315234853) (lf 7315234853)) (node (lf 14027432139) (lf 963882482926272588) (lf 14027432139) (lf 14027432139)) (node (lf 974887) (lf 9076897037348888281096) (lf 974887) (lf 974887))) (node (node (lf 10035244966473436872712) (lf 3277179) (lf 9076743949046417866822) (lf 10035244966473436872712)) (node (lf 1098981675520925860) (lf 7379472332187444281368) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410953392339) (lf 141297310908438) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974509) (lf 891790799732785166) (lf 1974509) (lf 1974509))) (node (node (lf 120407194837147) (lf 102265521405980) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 918836589034569756) (lf 12685058221) (lf 12685058221)) (node (lf 5973401673) (lf 111055640870945) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658288700) (lf 9002920917566147346454) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 819754099167117364) (lf 1351717) (lf 1351717)) (node (lf 954875284611965122) (lf 9371765736944066543656) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832803997) (lf 7453160220494521352200) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 7231871364596804927524) (lf 3195163) (lf 3195163)))) (node (node (node (lf 900812294652559497) (lf 3293523) (lf 107760327360562) (lf 900812294652559497)) (node (lf 11142112670088899641358) (lf 1144052856904466556) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232104534031) (lf 9371900864724097204300) (lf 52232104534031) (lf 52232104534031)) (node (lf 1117024664285675688) (lf 6125012664882062114830) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 12080873624) (lf 734170311808974864) (lf 9076861049233799479378) (lf 12080873624)) (node (lf 105015642742935) (lf 7379508360984463310872) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 1157532866709061658) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028021) (lf 6051225692985136201750) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286299) (lf 102265521422366) (lf 1286299) (lf 1286299)) (node (lf 17114325179) (lf 7379472335485979164702) (lf 17114325179) (lf 17114325179)) (node (lf 14564368537) (lf 1157560357318737988) (lf 14564368537) (lf 14564368537)) (node (lf 17114783935) (lf 8707601877799440515098) (lf 17114783935) (lf 17114783935))) (node (node (lf 1026919682631049378) (lf 963877534855512118) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 113263121064130) (lf 9372062974519473537064) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070935) (lf 6125057697579801018376) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 7453367401470543560740) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13758734493) (lf 3490145) (lf 1099008059235991602) (lf 13758734493)) (node (lf 7583703085) (lf 7379400274593406222360) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 10805583994) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091597) (lf 8707601871202370748430) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985504407) (lf 1116982327450206224) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639541) (lf 981886983549435928) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 141297579933722) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 7748371183765775745046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696838159) (lf 900827139132686376) (lf 34636696838159) (lf 34636696838159)) (node (lf 96718788214909369626001440) (lf 927843788423544862) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694811) (lf 1157559258209747018) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227907) (lf 945840589646479386) (lf 3227907) (lf 3227907))) (node (node (lf 1384489) (lf 131954483085424) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 1135009372356706350) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827037) (lf 9076545756577952743432) (lf 1827037) (lf 1827037)) (node (lf 3391789) (lf 945846089889234980) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 2617319431) (lf 3506497) (lf 882796794617561126) (lf 2617319431)) (node (lf 11342749833) (lf 1080977171206242382) (lf 11342749833) (lf 11342749833)) (node (lf 8634004080183119200394) (lf 9371864823832450269238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128658162860194) (lf 9076689871766028861448) (lf 128658162860194) (lf 128658162860194))) (node (node (lf 113811198713999) (lf 3342709) (lf 9003074065242245660740) (lf 113811198713999)) (node (lf 31339638579237) (lf 6715371531134182948888) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 747686058359308302) (lf 16174948557) (lf 16174948557)) (node (lf 17114456239) (lf 78073513263118) (lf 17114456239) (lf 17114456239))) (node (node (lf 119309428007063) (lf 927848735823216664) (lf 119309428007063) (lf 119309428007063)) (node (lf 12752216218) (lf 6641584557038233780252) (lf 12752216218) (lf 12752216218)) (node (lf 135804653068487) (lf 882796797234806822) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114361) (lf 7305793441184017317910) (lf 16712114361) (lf 16712114361))) (node (node (lf 8191210140627843072142) (lf 102266259660846) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 6715398561528040243240) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 7453124191697502322696) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 9002920919765170602010) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 9003074048749571244070) (lf 40134926016521)) (node (lf 11879686309) (lf 1144031966183538774) (lf 11879686309) (lf 11879686309)) (node (lf 14832738507) (lf 981897980947415118) (lf 14832738507) (lf 14832738507)) (node (lf 16711983305) (lf 6051207674188580175886) (lf 16711983305) (lf 16711983305))) (node (node (lf 10035389090458612408328) (lf 3391869) (lf 1062958371898753094) (lf 10035389090458612408328)) (node (lf 65424767508503) (lf 6715398552731947221016) (lf 65424767508503) (lf 65424767508503)) (node (lf 119861130453186) (lf 1157554856673509398) (lf 119861130453186) (lf 119861130453186)) (node (lf 16174948529) (lf 9076707889463073259534) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407194820747) (lf 918823944650850332) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091053) (lf 1080966175620202524) (lf 16980091053) (lf 16980091053)) (node (lf 8120901717) (lf 141303753916466) (lf 8120901717) (lf 8120901717)) (node (lf 139104664527037) (lf 9076743922658138800150) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 29140078338053) (lf 954862087988478004) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 963872586113663016) (lf 1630279) (lf 1630279)) (node (lf 9298154428528259072156) (lf 675614719083724808) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326235) (lf 8707610890496253411364) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10403045515) (lf 3359063) (lf 1098987168514752562) (lf 10403045515)) (node (lf 105015105872015) (lf 9297870661063897497616) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448523) (lf 9372026965513663807564) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 7453178238191565750286) (lf 1941613) (lf 1941613))) (node (node (lf 14228553884) (lf 783715955024183312) (lf 1108015258893467756) (lf 14228553884)) (node (lf 855785096552431766) (lf 7379517368183718068248) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14295916741) (lf 1157536165243994138) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982748852) (lf 7305604289999667413014) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14832345243) (lf 927831144039825438) (lf 14832345243) (lf 14832345243)) (node (lf 12819226783) (lf 837765198806106142) (lf 12819226783) (lf 12819226783)) (node (lf 9150562459341049888920) (lf 1157536168196784198) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056895) (lf 747682203894595610) (lf 1056895) (lf 1056895))) (node (node (lf 30239321546759) (lf 1116992774085738550) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933166964805) (lf 918836590108311596) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038159) (lf 7748371176069194350600) (lf 14967038159) (lf 14967038159)) (node (lf 3326245) (lf 7453376408669798318116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112161730035850) (lf 3424615) (lf 135248118464562) (lf 112161730035850)) (node (lf 11879702701) (lf 6641539518842936737816) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 882794046778015752) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 747675606824828942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100066162573463) (lf 878288798956634136) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416639157) (lf 9298059816646293913624) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907479) (lf 882795697723179044) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775308983) (lf 7231871356900223533078) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550798358) (lf 981891932425502760) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 1080966175754420254) (lf 1564833) (lf 1564833)) (node (lf 121510733439131) (lf 111059332448330) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293443) (lf 84670583029786) (lf 3293443) (lf 3293443))) (node (node (lf 10920724719606218145828) (lf 963880282359513160) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 119310502109321) (lf 7822320302841473335342) (lf 119310502109321) (lf 119310502109321)) (node (lf 1826977) (lf 909801896485994504) (lf 1826977) (lf 1826977)) (node (lf 3457327) (lf 1098968477220110372) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 4764852231) (lf 3195205) (lf 9002902911963730853926) (lf 4764852231)) (node (lf 19998818348) (lf 963886881576763476) (lf 19998818348) (lf 19998818348)) (node (lf 44535388921925) (lf 9150566945342316298294) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876133) (lf 9002920909869565952008) (lf 1876133) (lf 1876133))) (node (node (lf 927828394321764490) (lf 3424633) (lf 1107993268660912196) (lf 927828394321764490)) (node (lf 64325524299813) (lf 7600815246673852039192) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948497) (lf 1062938032275816462) (lf 16174948497) (lf 16174948497)) (node (lf 139654084542638) (lf 9002893891570336563214) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7969822190145161576584) (lf 981874339165716504) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 7600815248872875294748) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 1157540564095877158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 207816154382459) (lf 9076680872263355498518) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 270361) (lf 963865988708352046) (lf 270361) (lf 270361)) (node (lf 46734143692805) (lf 7600869298665473605672) (lf 46734143692805) (lf 46734143692805)) (node (lf 6241755165) (lf 9076437670186895654920) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 9076743924857162055706) (lf 3227927) (lf 3227927)))) (node (node (node (lf 92919001391241) (lf 3490125) (lf 1098969576731738150) (lf 92919001391241)) (node (lf 15906349229) (lf 1135026963804553306) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 1117012566838542426) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712081577) (lf 7305586271203111387150) (lf 16712081577) (lf 16712081577))) (node (node (lf 114910844559503) (lf 3539325) (lf 9076743951245441122378) (lf 114910844559503)) (node (lf 65424633258023) (lf 7600842268271616311320) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 88520753365014) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 9076743918260092289038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981886983818403978) (lf 963877533110681628) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309023) (lf 9371864809538799108124) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 909834887673495620) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609204125884) (lf 9076897045045469675542) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1315079681447600132) (lf 1116991674574110772) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 4899528711) (lf 7822320299542938452008) (lf 4899528711) (lf 4899528711)) (node (lf 8523604059) (lf 7231817306008113594376) (lf 8523604059) (lf 8523604059)) (node (lf 3473693) (lf 882795691481907236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11611021451) (lf 3539287) (lf 1062960569982206002) (lf 11611021451)) (node (lf 855780697969049742) (lf 981886983012565008) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 9298122900026426048596) (lf 14027448463) (lf 14027448463)) (node (lf 68726792233005) (lf 9076491716680959082510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 107214867136528) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 7896026202248525037592) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832804037) (lf 1062938033081122842) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 9002704744784033169430) (lf 2023543) (lf 2023543))) (node (node (lf 14832607389) (lf 981891931754414110) (lf 14832607389) (lf 14832607389)) (node (lf 516157) (lf 6715425577628246376478) (lf 516157) (lf 516157)) (node (lf 51133398212635) (lf 1098987169387544646) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105599) (lf 7748380193164053757978) (lf 2105599) (lf 2105599))) (node (node (lf 3154436103) (lf 109963646361672) (lf 3154436103) (lf 3154436103)) (node (lf 12101460473106039095304) (lf 9371864818334892130348) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14966972575) (lf 738665113867026440) (lf 14966972575) (lf 14966972575)) (node (lf 3506473) (lf 9076689887159191650340) (lf 3506473) (lf 3506473)))) (node (node (node (lf 25839664226311) (lf 3342701) (lf 9002902928456405270596) (lf 25839664226311)) (node (lf 11879686313) (lf 7526983234382605828120) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1157536164036034568) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 7748380186566983991310) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117659959279767) (lf 783715955561054232) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416622761) (lf 7896134288639582126104) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 891802894830452772) (lf 119311441748167) (lf 119311441748167)) (node (lf 136356019486902) (lf 8707610882799672016918) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 105014032031895) (lf 1144006675268616232) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 7527172388865490616350) (lf 1548449) (lf 1548449)) (node (lf 120410684874907) (lf 1157559260491448428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 8707745992987516633114) (lf 3416479) (lf 3416479))) (node (node (lf 101716168335525) (lf 1135017068199903304) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 7896026217641687826484) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810593) (lf 1107960283043086344) (lf 1810593) (lf 1810593)) (node (lf 3227955) (lf 909818389160411174) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 1597579) (lf 3424565) (lf 91267652796454) (lf 1597579)) (node (lf 101716168335497) (lf 1080976071694614604) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459003467) (lf 9298140896832749518900) (lf 181425459003467) (lf 181425459003467)) (node (lf 1712289) (lf 8707745983091911983112) (lf 1712289) (lf 1712289))) (node (node (lf 43432789794823) (lf 3457393) (lf 9002920942854914785348) (lf 43432789794823)) (node (lf 16174686353) (lf 8855148807692109463576) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 1107974028146950152) (lf 5436416017) (lf 5436416017)) (node (lf 16175161519) (lf 882783596854001678) (lf 16175161519) (lf 16175161519))) (node (node (lf 84628054252200188107210760) (lf 878301993096364056) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 9298122867041077215256) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 1157554857613033508) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872528070710259286072) (lf 891795194289471510) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 105014031999119) (lf 900814494413422636) (lf 105014031999119) (lf 105014031999119)) (node (lf 1450145) (lf 9150485867354883948574) (lf 1450145) (lf 1450145)) (node (lf 990912328639266970) (lf 5534662808028219293704) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 7748524308352129875994) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13745036271623) (lf 3211591) (lf 9002920926362240368678) (lf 13745036271623)) (node (lf 3288703013) (lf 981902379597906006) (lf 3288703013) (lf 3288703013)) (node (lf 12249124504285802504260) (lf 963880283903017032) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16443547813) (lf 945830696726446088) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854089) (lf 3187075) (lf 909835984567877702) (lf 26939175854089)) (node (lf 12685058213) (lf 9297915701458217795608) (lf 12685058213) (lf 12685058213)) (node (lf 185823237144659) (lf 725164212468531222) (lf 185823237144659) (lf 185823237144659)) (node (lf 13577380161132188794928) (lf 8707754993589701623822) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 155037179559963) (lf 878294296783290396) (lf 155037179559963) (lf 155037179559963)) (node (lf 12685107373) (lf 837769596718465052) (lf 12685107373) (lf 12685107373)) (node (lf 9076798001593970114710) (lf 141298385240102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 9002902903167637831702) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319057) (lf 1116988376039227438) (lf 1319057) (lf 1319057)) (node (lf 1459212463857246212) (lf 7822239234749645635624) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853149) (lf 675614714251886600) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 1098962979661971482) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109961364504713) (lf 3195219) (lf 1062957271447273522) (lf 109961364504713)) (node (lf 4228243495) (lf 1135043456478969976) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 7896134315027861192776) (lf 1695823) (lf 1695823)) (node (lf 131956697792680) (lf 9076473702282449567758) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14295474329) (lf 3473791) (lf 1098989367941038154) (lf 14295474329)) (node (lf 101717107859607) (lf 9297942723055982067736) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262711230532) (lf 88521021210650) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1675405039931916340) (lf 9076897040647423164430) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10478164998020239958042) (lf 783715955963707422) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325111) (lf 7379454321087469649950) (lf 12819325111) (lf 12819325111)) (node (lf 14564384921) (lf 1157554859760517188) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893577273406) (lf 7305649328194964455450) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 810742502202319010) (lf 927841589735833654) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 118211393167559) (lf 7896161319033439420456) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604047) (lf 9002704737087451774984) (lf 8523604047) (lf 8523604047)) (node (lf 3473695) (lf 1107975676205875236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11611119761) (lf 3408225) (lf 1098993765584617522) (lf 11611119761)) (node (lf 7583703087) (lf 5829873772398985314328) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 9298276025712291807322) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127639757) (lf 7305649321597894688782) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10256777031044749778950) (lf 963877532305375248) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8120639543) (lf 900822190256619544) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587159) (lf 1107974029354909722) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440148023) (lf 7231862349700968775702) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696870927) (lf 819747502097350696) (lf 34636696870927) (lf 34636696870927)) (node (lf 1056829) (lf 9371765731446508404766) (lf 1056829) (lf 1056829)) (node (lf 67626341195803) (lf 1157554860163170378) (lf 67626341195803) (lf 67626341195803)) (node (lf 3187075) (lf 882790193923768346) (lf 3187075) (lf 3187075))) (node (node (lf 95668787273890) (lf 119859251011674) (lf 95668787273890) (lf 95668787273890)) (node (lf 14027399367) (lf 9298276000423524368428) (lf 14027399367) (lf 14027399367)) (node (lf 761937) (lf 7748380183268449107976) (lf 761937) (lf 761937)) (node (lf 3260715) (lf 909817292870205476) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 4630814725) (lf 3408193) (lf 8707745999584586399782) (lf 4630814725)) (node (lf 11879653541) (lf 963883583041880142) (lf 11879653541) (lf 11879653541)) (node (lf 129207314800843) (lf 7527172402059630149686) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876131) (lf 7748524298456525225992) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365067) (lf 3178869) (lf 9002956971651933814852) (lf 87420906365067)) (node (lf 20535738419) (lf 6346436649659320827928) (lf 20535738419) (lf 20535738419)) (node (lf 16174948559) (lf 693632416597884942) (lf 16174948559) (lf 16174948559)) (node (lf 17114685647) (lf 1062927584633176078) (lf 17114685647) (lf 17114685647))) (node (node (lf 14563877015) (lf 900827138058944536) (lf 14563877015) (lf 14563877015)) (node (lf 104466222637210) (lf 837756402578735132) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804116164807) (lf 90170759004196) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 1098960780235522070) (lf 16712130777) (lf 16712130777))) (node (node (lf 8191075032088930599054) (lf 1135001675037114412) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 9371864810638310735902) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 639585917232857096) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 891797396802551834) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133315338245) (lf 3195211) (lf 9002956955159259398182) (lf 40133315338245)) (node (lf 59926672416805) (lf 1135024764781297750) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 981896881435787340) (lf 130305886871749) (lf 130305886871749)) (node (lf 581671) (lf 1098953084057321480) (lf 581671) (lf 581671))) (node (node (lf 10035389081661512728584) (lf 3309947) (lf 945864781586907206) (lf 10035389081661512728584)) (node (lf 1499191) (lf 7600833261072361553944) (lf 1499191) (lf 1499191)) (node (lf 981902380739748034) (lf 882794047717539862) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16175177905) (lf 7748542316153569624078) (lf 16175177905) (lf 16175177905))) (node (node (lf 102814874558603) (lf 107214867234844) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058205) (lf 927843788289327132) (lf 12685058205) (lf 12685058205)) (node (lf 8120901719) (lf 141300800766002) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 9076707893861119770646) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078370853) (lf 102266662314036) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878649893058) (lf 900822191330361384) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16980353229) (lf 8707538817509052563464) (lf 16980353229) (lf 16980353229)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171595) (lf 3342675) (lf 909835981346619442) (lf 1171595)) (node (lf 97318524477583) (lf 837755302261784592) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322848423588720623686) (lf 8855419052257054507084) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1941739) (lf 693632411296284686) (lf 1941739) (lf 1941739))) (node (node (lf 14228357272) (lf 734172510832263184) (lf 1062964968968519762) (lf 14228357272)) (node (lf 135802505322663) (lf 7600869289869380583448) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206611) (lf 891801247240732698) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641074869) (lf 6125012669280108625942) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12684861595) (lf 107214867251230) (lf 12684861595) (lf 12684861595)) (node (lf 12819292335) (lf 7527046288075924013086) (lf 12819292335) (lf 12819292335)) (node (lf 16711885001) (lf 107762945048644) (lf 16711885001) (lf 16711885001)) (node (lf 140204310257855) (lf 9002749782979330211866) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1368103) (lf 981884785264377910) (lf 1368103) (lf 1368103)) (node (lf 117661167575234) (lf 7527082324569524437036) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070927) (lf 738665109035188232) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 7748515306650433257508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 94568470151306) (lf 3514795) (lf 1108015258624950322) (lf 94568470151306)) (node (lf 3288670225) (lf 6198817661073102192664) (lf 3288670225) (lf 3288670225)) (node (lf 13893165199) (lf 1157503178686709768) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091565) (lf 9002749776382260445198) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171548823) (lf 1134996725959720976) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825541145) (lf 7600959361861928157208) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 747687700647411745) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 9076536757075279380502) (lf 7986667575) (lf 7986667575))) (node (node (lf 52228882882575) (lf 927833893154439208) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564861) (lf 954865386187816990) (lf 1564861) (lf 1564861)) (node (lf 67626072629275) (lf 1157560357721391178) (lf 67626072629275) (lf 67626072629275)) (node (lf 3252619) (lf 1062934181702942746) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663461) (lf 136351925428344) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 1144016571611463726) (lf 13490512009) (lf 13490512009)) (node (lf 1827033) (lf 747672313121783816) (lf 1827033) (lf 1827033)) (node (lf 3440941) (lf 9003074047650059616292) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 4764803079) (lf 3522881) (lf 7453376409769309945894) (lf 4764803079)) (node (lf 11879653513) (lf 1135020366734786638) (lf 11879653513) (lf 11879653513)) (node (lf 8634058123378647646346) (lf 9371873831031705026614) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941733) (lf 891787501197901832) (lf 1941733) (lf 1941733))) (node (node (lf 113810124955787) (lf 3252619) (lf 9076861041537218084932) (lf 113810124955787)) (node (lf 33538661834789) (lf 837761899868520472) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 882794047180668942) (lf 14027432081) (lf 14027432081)) (node (lf 139654084772046) (lf 7305793436785970806798) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 12416393353) (lf 954852741401444376) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 6715371533333206204444) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 1157532867514368038) (lf 122609976533143) (lf 122609976533143)) (node (lf 16711884985) (lf 7453367393773962166294) (lf 16711884985) (lf 16711884985))) (node (node (lf 1318945) (lf 900815593925050414) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9150368779262130241576) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 7748272096877392019464) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 9076707896060143026202) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 9076861025044543668262) (lf 40134926082057)) (node (lf 15906250925) (lf 1080983768276009050) (lf 15906250925) (lf 15906250925)) (node (lf 15906480331) (lf 981901279482298452) (lf 15906480331) (lf 15906480331)) (node (lf 16711983273) (lf 6124994650483552600078) (lf 16711983273) (lf 16711983273))) (node (node (lf 9731956873) (lf 3416479) (lf 9076897071433748742214) (lf 9731956873)) (node (lf 34638307680295) (lf 837765198403452952) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 1098966829831716886) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 909805198242299918) (lf 16175177937) (lf 16175177937))) (node (node (lf 837756402579759242) (lf 927848736091652124) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091037) (lf 1116994972639232028) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 17247977522) (lf 5973385241) (lf 5973385241)) (node (lf 139104127525053) (lf 945838393307840534) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1315079681447624741) (lf 963869287243235380) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 981886984623177768) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 6051225685288554807304) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 9002758795676143108132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624270987) (lf 3408215) (lf 1107994367903711282) (lf 13624270987)) (node (lf 12819226791) (lf 837764098354937872) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300559) (lf 9298276018015710412876) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 7748326143371455447054) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 810737552788455440) (lf 1237015) (lf 1237015)) (node (lf 1107989974287311014) (lf 7527091320773662916632) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443416787) (lf 945844442769276954) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982617780) (lf 7453178242589612261398) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1548445) (lf 963859941058854942) (lf 1548445) (lf 1548445)) (node (lf 17114325167) (lf 7379481342685233922078) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 1062958370958917665) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 7231871359099246788634) (lf 1056893) (lf 1056893))) (node (node (lf 3691323431) (lf 1135007172595253302) (lf 3691323431) (lf 3691323431)) (node (lf 40136939708425) (lf 981886984891613228) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587351) (lf 8707601867903835865096) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 7748524313849688014884) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112161730035856) (lf 3178861) (lf 7453376426261984362564) (lf 112161730035856)) (node (lf 11879702697) (lf 6715326495137909162008) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 1157532865501102088) (lf 5436465229) (lf 5436465229)) (node (lf 130307497500845) (lf 7231871352502177021966) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117658348617879) (lf 756694357796782104) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416639145) (lf 9371846792941266337816) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 1157532867380150308) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 7305658333195195957270) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798350) (lf 1080956280485314600) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 1116994972773449758) (lf 2105535) (lf 2105535)) (node (lf 122610245066955) (lf 141300801159242) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 7305793443383040573466) (lf 3318163) (lf 3318163))) (node (node (lf 10920724719606218145800) (lf 963880284506996808) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490495625) (lf 7896107279136445759534) (lf 13490495625) (lf 13490495625)) (node (lf 1810649) (lf 945830694041829384) (lf 1810649) (lf 1810649)) (node (lf 3522863) (lf 1107975676474867748) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 2617434119) (lf 3227973) (lf 9076689888258703278118) (lf 2617434119)) (node (lf 19998818348) (lf 981901277938794580) (lf 19998818348) (lf 19998818348)) (node (lf 51132458688581) (lf 9372026953419035902006) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443613413) (lf 9076707886164538376200) (lf 16443613413) (lf 16443613413))) (node (node (lf 927837190414786698) (lf 3449251) (lf 7748542346939895201862) (lf 927837190414786698)) (node (lf 11363464596172608782372) (lf 7822176175558769311768) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8855378520966094717072) (lf 1157554856136638478) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139653681889454) (lf 9076680867865308987406) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 1269787) (lf 1080953530968047640) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 7895963154052764991516) (lf 4094009373) (lf 4094009373)) (node (lf 8191327264458147414166) (lf 1157554857747251238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1702429936701104218) (lf 882787998524538902) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 270353) (lf 963877534318641198) (lf 270353) (lf 270353)) (node (lf 46734412128261) (lf 7896017203845363302440) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389369885) (lf 639585922064695304) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 9003074042152501477402) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110511187435657) (lf 3359055) (lf 1107976775986495526) (lf 110511187435657)) (node (lf 1062952877965025444) (lf 1144034163059310682) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832738501) (lf 1135026965348057178) (lf 14832738501) (lf 14832738501)) (node (lf 16174882985) (lf 7453160223793056235534) (lf 16174882985) (lf 16174882985))) (node (node (lf 11879456905) (lf 3359103) (lf 945866980610162762) (lf 11879456905)) (node (lf 65424633258007) (lf 7822203197156533583896) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 141297311498262) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 945833995261329422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981886983952621706) (lf 981874339434151964) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8523341879) (lf 6420223629252828135454) (lf 8523341879) (lf 8523341879)) (node (lf 103972048106303450790821912) (lf 1157536168062566468) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153060608667254972) (lf 1107967979893473302) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 99517413531813) (lf 1135006073083625524) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839118407) (lf 7896107275837910876200) (lf 5839118407) (lf 5839118407)) (node (lf 6376087583) (lf 7305604282303086018568) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 891802890870865956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13758505099) (lf 3178841) (lf 1098989367538040882) (lf 13758505099)) (node (lf 1450033) (lf 1135009370343440400) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 9150566961834990714964) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441600868428) (lf 693632416128122894) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 30238650327047) (lf 900809545336029200) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515577) (lf 8043600154838469885976) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 1062934183112704026) (lf 16443482325) (lf 16443482325)) (node (lf 8523817079) (lf 9076491721079005593622) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 1116982328389730334) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 837768497341038622) (lf 516153) (lf 516153)) (node (lf 67626206978075) (lf 1107994367903711265) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105597) (lf 8707610884998695272474) (lf 2105597) (lf 2105597))) (node (node (lf 3691307015) (lf 112162669617228) (lf 3691307015) (lf 3691307015)) (node (lf 114912455614661) (lf 8855364991469339918380) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587295) (lf 747672308289945608) (lf 17114587295) (lf 17114587295)) (node (lf 3522857) (lf 891802894360690724) (lf 3522857) (lf 3522857)))) (node (node (node (lf 25840603766799) (lf 3285391) (lf 9076689904751377694788) (lf 25840603766799)) (node (lf 11879686289) (lf 7600770210677578252312) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 1157540562082611208) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 8707610878401625505806) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 878297595049787416) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 9150512885654113337368) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415315) (lf 1157533966891794468) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371592886) (lf 9002758787979561713686) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 122606218076311) (lf 783720904101576748) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105533) (lf 7600959365160463040542) (lf 2105533) (lf 2105533)) (node (lf 999920078253867210) (lf 1157560360003092588) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 9002893898167406329882) (lf 3449251) (lf 3449251))) (node (node (lf 92919941079177) (lf 1135017070347386952) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 1777873) (lf 74774978379784) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 945847186716246054) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p40941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b40b0802b004a002c006819f0152029c016802f023e45fc588818d14ce29ec53780cb1502472c53891c314fa0d9c3f891a086cf02948e1802500160034015802f033e02a4053802d023e05848bf8b11031a299c8ba91ad239601cc029815901962a0453e859501ae00041b38a7902460d341a487ad151a45bc3b580830f3629fc07385c323a62a148ebc5cf0b09470e0b0802b004a002c006819f0152029c016802f023e45fc588818d14ce23cc47a91c2a3ab18fc34c51cb82c247228d6c025001600340cf80a9014e00b4015802f023e05848bf8b11031a29ec06b917514ea47348b7808314fe0ddc5338a6f239629c431f91ad150d474e29584a30bd6130c8e8c867239f22dc428486d8f0621b42f551cd869229e28e5c16100560094005800d033e02a4053802d005e047c8bf8b11031a299c8e4c8f311ea471e0308008a38b3f742778feaa35f0c848d9517582c200ac012800b001a067c05480a7005a00bc08f917f162206348d7807922e91fc62ca865b0fe1470e0318008a38317bc2395175804a00ac01780d714ce0cbc08f91748fdf1d7c3b0876315162a24543859706421af429a8659098e08cc429889f0fdd46fe197827d037e01b467a91bd8c720eca8d7c16100560094005800d033e02a4053802d005e047c8bf8b11031a299c0ab91aea367166c32e87f18466109c3f8883d90de20f28d7c19f014e00ac0b0917f004a002c00680a9005a00bc08f8b11031a29d48d78a67034629ec53780d7071a09f4142827714e22a1c8b7808314fe46b68d681a302b246ca8d6c75b063200042db85db0baa2a345418343235a46ee17086ed23730db48a591b7901a46d646088bea367123430491b18a92034a8d7c00b00021d4c3ae875f0ec22a345458a89063a1afc17682a1100a1df4407836d067e46b609180e50f5a46ae454879aa3531d4c3ae875f0ec22a345458a890686469618e82ed22fb1afc8d2418d804a00ac08f80d700f206848be818ca34f086c0f5c1ab03d5465637186ed16092e267f6856b1fcd2d861c78b4d00c60eca5a6c1a922b92c4606b8079034a457c29485ef0c0215342a885530a8e063c5a38b8317022e1c5888759018a2d8436082ed232a13d42ca859716fa2e2419b838d067201b45a68319234b0a841b68805116e203a27ac759098e21443be8867113617ac27a8704a32b09f413b8b4d22de0c6415088050efa203c125836ca2ff058408f80d7005600b403c918f22fd46262549181824e21243d7c8970f5d45fe012802b01ae46540b0802f001a067c054802d230246241b7811f22fd4626012802b232a05040669189064a29e28c4c11f231133d667b8cf5071946261888a78a303035c8af855123120dbc8c051a38c360ec28c0c11f2301468631f8a86a33f1384156519d8c822a228c4c14101ae457c8c485290a9a15442a98547169a2e0c5c08b87063e16643ac814b0f721eec3be877f10ce214c27384c29a1f343c688838ca33706948af8601071946660a582a10f76227c4035195823e01e40d091950319465e0328008a32b047c8be5193837e464619682aca31f0dc41bc9183061645e28c6c2fd0199462e30b8614a31306948af86010a9a154406a8b47230f0cb413e838ca30b188c3148444a30706840c6518186262da28bfc31314f145f61ba8079031e0d2c1aa85ef0bba457c8bdcae901062ada8bac30b22ea063453c811d16d145e65a2830314f145de3df836d0f0620528bac1a1034a29e25e2caa7023a2f128b9c347061545c61c88008a2cf03348b380d4a2df2d5c08e8a72a2830e3c8a0516d8606459a8b5c7b122d321fc3f351678a9a457a8b2c40522c743c41105161844a088208ec1a50aa204728afc1a5023945563939154a2bb0e3c004515b895245662039157906221228aac1270e421ecc8a9c863115d4546072879b0ed61fec1485149864645223a4c393001113ae3aa85c30e91139e27584e70bd5453e30e861487930e441e4514d8eaa171c3a45145a28a19828a5c7550e9145263ab859f06da052c4079147916e1ee28a2c75b0d52450e1b688871112204a8a0c4d509651dce09387b10ee644fe4198408a27b22dc441513b909222ae44b88aaa273001c1e848559182215289bc881107f230441f513587220f42426c4a90eef21343648777112521de4538876a267187489947678fc21d9c43b8664a2670aac0e6479f90fe1e7a898c395001144be87c8408a25b449c111476d8eda000a895c249044544a687b87ae8ef71dec3f551278fd21dd600187770ee944962049123a1e2088a3c5c8a90f15448628880fc9063225c418511f801e06f288ec00f0fcb1f940dc876f0f9d1f563bd87d4a2370e4c21883b2a2331f343f0511790362112870c00321c206f288ac28f221612a2889c8631099444643f884aa21f0f8c321510d89560a44885c84d10c62002884c8a90ff532ee15d8cbaa20f0af414851058ff21f3645387cca2070a6c147510189aa035287fc7610ebe135c36950fd90fe1ffa87dc40721f3000c41890f7912e1db287ac00f037143ce87583a2a1e31fa4877c863106943b62108406a1d720b440dc8a7103543a63b0875d0a1e1be2873c04f016e027a872c1bb21c7000c870c7cd114e1d9286fc04f0011209e4548826a1bb225c3f250db8a2212d286cc1ab04b9435e24282710d51) (ReplayFast.packedGroup 6 0xddc1a78a9501c62a842a185d5078e18241fe84730c36137488d4b5781ae04740668a97064a0c2a1e5c549091a45c4038829f87520ff20a1c02f00560a7c0a183cb121a243c207c05100110f2e1e58143053e04a406b802f00560094028840e95df173c304440f86e601e409b81390692103c556caad07a129b61c7848d0b9e29b455a8609081615241d943cb8796050c14f80a5001a002c57780ce96430e3c13b8b20881f173c2468bb322e211cc1c9840f15ef18e430a4aef80a22c7c038827d037e0cb41d48cf4957b173c246837706ea168c205860907d611ca556c083010245ba536c5a10b460eca45fc49322e2173c3d6c40b08e50f4653f807f1579050e14f8129005e00ac0a183d114f601fc55c878786922b9a1e8c3cb02860a7c0c680a5001a002c01283d1091a033c2a4837706ea1e1c7a283fd037e0aac1c883c700ee16a427186090b9e12d21e8c29f0796050c0c6800d00160094067854906ee0dd405287871e8a06fc155806f00ee001c24985a90c120ff4271850907a11e1e27083a9232601da1e5c29f01990ad60718ad882870a7c094818d005e00ac053819f00f2002c3d68a7b14da01fc0b6816f01022ae457780cd02862ab40df8cc30795050e13b831f02861edc3dc87870efa22fc407825d03c61a5456a8af70eaa452c15a836c8f5b0a7c0c6800d00161eb40664ab5891a2e8c30447ad814a1eb4067492794ee01fc55a47ad8f5a249c66147ad87961eb403b4927999a06fc1d480768f5b0ea47a28cc9054e083c1c643cb837e33048c3429f8252063406b802f00f20034005802522be17bc2ff854d0aa2154c2a3829f0f5a0dcc1e5892716ae2e94590cbb30011249e430834900a204da1e5c07909ce249c00380d50386014c1d88f6709623dec59083ca924f139c06b80a517690f2e43083cb069e3ddc37f84ef1f020afc60847ad804a035c8af854d0c020694094818d005e0294006800b124e1eb25abc391072611ca3d6d15f0aa2153430081a5014a01e45bf80d50f5a218214fc0d722be151c2a885ff0bde029403c829f16fe0d345ab8ba5026d2d5e8af85470aa215342ff85ef09ce2d5c5dad167037e01ba5d2c00700b22c825bfd15f0a8e15442a686010bfe17bc0d280d5230e01bc5abc00700a62c861e78472853f035c8af85510a9a18040d280a510c20d5c14f892796420352430c861010602045ab486196fe01fc5f944e79e8a0e3c273429f81ae457c2a68601034a035414f87ada30e09dc03780070f590a7e06b915f0a8e15442a68601034a03548c3806f000e014c1e587ad09620a7a3d6d15f0aa215348cd82a709cf468c7a2429f853e3d247a38f4b089613bc623429f838607ec1d88f7b1eee3d5c277824917ed05161c783b08253063406b802f005600b40548079001a00940d0829f124e0dc48c181950bba0514095812909cd15c68db836c89cf0e041b8807915ce45ec27390d90011139e2f885ef071e0e441fe414581ae01e40d08371032a177c2ec85d30bda16dc1c28379033e46345348aa915462a843aa859306ce051454f87b70f721e1c3be886110ce17ac273852f0ae22a9438d87ad154d249e14f81a101ae00ac0168079124e0d545d28bb511ee23e45488083153a17740c7812900112ed65d2892706b20d541a58373053e068406b802f005601e40128bb3176a17740c78129179a2b9a5e9c8bf0f0e22043544bcd891a45c4239865323a92ed6493835506960a7c015917a96c33e047a881c316c12ece0d481ab043505460a88608974b249c1a58377053e068406b802f005601e45738bb30bba2e940c74bb386aa0d2c8bd4ba5974a15240674ba5891a1824028813d0b42033a5d1c3e108e52e862398b9d8ca61a62493c0d700f2460c0a680d700f206840ca85df0bb2174c2f985ed0b6e0a7c0c6802b005a02a40cf800d124e2e745348aa915462a843aa859306ce051454f87b70f721e1c3be886110ce17ac273852f0ae22a9438d86cf152e2a9c192873c973b035c49380a500f2460c0d081950be62c868c38b1f80a201ba585c7550eb22c2a58bc78510e1249e14f80cc8f5b1b2c39e436383c60b5214fc1a102be063406b802f005a02a40cf8079001a00941b182df06e20e0417f830305f20c1c8c181950b6e174c2ec85dd0bbe249c14f812b018e2ed45db836717650a7e0168927031a029c03c800b0f5a0a7c0028b1583d20972493c7550eb22f3214fc18d005600b405380a9033e249c14f814316422c7c58a8b17163b0cfc8dd429f801600043dc87bb0efa1dfc407880706da2c7414f82b922a11e6e884879a963b2e9419f8b98924f2c74492892700112e563bf889c963b0c6c5d08ba3173e164c2978a67828a1fc62f587b9116e219a3d6c19f0f5a1fc418d81430f721eec3be877f101e201c1b6829f05722eb41a18b948fe32c740418b128f5b2e4c0418b9c86c7068406b915f0a5217bc2a685510aa6151c0c7819506960d8c0968c2b0eb230946138c2906cf16341b3436386c62eba261d17702850d8e06a8b2b06c6050c3dc87bb0efa1dfc4338853184a16642618c2718561d64273436386de0d8c18f8c25184e30ac5e9859909ea06fc35d82ac8ed7162c2d385ad150a2a041b3c5b923a50636016802b02c2063403c80d7023e463a160c759054220143be880f11360db41608704831b)) (q (ReplayFast.packedGroup 6 0x23dc54c831706660cdc0e38a8f178a46cc54d83a9029e3d1215ac0d7033e457c08e80c5018e14a42f785f70aa6151c5a3896d17362ef45e18bbf01021b043ac82ed06ce2eec27a8bc10b2a29a45dc41c3828604a40c6802f005600b405380a9033e0034005802506c60ad453d807f02da05bc55c83cb09ce070a098c1310011139e3a9875f0ec22bd457980cb14fe2bc20e1c32f04ee068c1c6834f15aa243c065814d09ce070c1d88f6704020aec7ab43cb84ee068c566878707960e343a9875f0ec22bd48d28af287970ca457342b5804a002c00680a9014e00b4015802f0252050c1b181a3031a035c0cf83cb065e1fbc15a85ef0bee18042a1854f0a92240c13b838d06922bac1ab834f0dfe2c2c0718a87120e2b9457086e114e5240e03f80d7033e2ab447f88fd15822b1455f875906ce2aac56142b5810205bc06b819f00f2240c13b8bb3056a1d4c3af876101962aec4cc8aff16022bec53fc53514fd2aee54587610eba1bfc55d8add161246545644abb8ec21d740718ae515c21b8455d4ab395b6038c58142b584ee2ecc19781a301ae0e341a482b513322ba215ac32f034609dc1c6835706920d3c3208b0b056a12343ce80cb15d62a1e0718adb06ce2b7a481c16f00fe035c0cf8079155a23fc3b78ac101962afc29589030ea61d7c3b08ac7158a29fe35e859714ef17ac8e884c6920712343ce8ac306ce1d643208ac48fdf0cbc0d1819f00f223d43f78277151629dc48185ef0bee18042a1854f0a920e345418a8915020d5c3ac86e706ce1bfc5428a73829a130c7c080531641240e5458a7711e62a1c53f89991506190454486e714e6240c5414a87951629dc55987530eba1d843b18a8d15122a1c2e3833f0dc62f4c8a54ab384ee0cbc0d191cd07191d162f58ab30e892aee0a68b60956f17ac8a58ab3a36a21923f7c8f311ea067c03c8aad0fde17bc2fb85430a9e15245418a8915021d641b38a8515570024098841109851fbe24688f50ede2a0c3208a890eb2032c5408367150a1e741bb87ef237e29c2539c75d0dfe2b22481ca890eb212343ce8a8506ce032c540479d83462ada1e5c0250016003405480a7005a00ac017812902860d8c0c6819f00f20f2c0b680810f3a240c29486010a86153c2a48aab056a2a2c13b81a314e62b745828b0305c21b041608aeb062e2d5a539c2770346038c5708adb0eb20bb455986c106ce0e3427a8adf0b2a2af456b42b595fa2a2c15a490384ee2ecc06b890314e619044cc8a8b157526662ea83c713322b8e1ca851e9577068c55d8add160a2bac1948349071a1d7437f8b090dc62b2255dc0e315c22acc55d875d15ca1bfc3708ac9829a33a255dc1a3071a0d245694ab78b4e2bba559c2ed0eb20c5c19b836d15c6203c35f877d100a0a82539c27703462a2c56c82e11566190457f875915d20ca41c6875f14e62c02559c34915d1240e13b8bb3120626645674aab95a2038c5658a8b869e2c524ccc6390d2618523cec07f01ae067c03c8aad11fa2acc3ce85290a86153c2a48ac1158a2afc3ac82ed0d820d9c27a8ac30b2a2aec45fc063117d1e76246807f11fe05bc0b6819f00f21904562875905da1dbc56080e3124e26643ce875f158e29ce18e917c8f3b068c3ce86089333169c2d68ac306ce2afa3cec2ed0eb2176c56486e1156e2c4413e899915551dbe24685d5078e2184239875d0ec62e721e5c0250016003405480a7005a00ac017812902860d8c0c6807914ea0f2c1208277239a2c5453b919d0286068c094802b014e067c005800105da29cc53c808d06521e341c6876f0ebe1e7454580e7063a1afc29782c0962b09dc0f1825c94e70bb43ac81a314f20ca41c6875d0ebe2a34545833f0dc60c742b8914c8797035c0cf8aad22de46c41e5476b80da29f21e5c1a314ea46a43208a890eb2123447a886115060f2c539876b0c1129ce2db85db151a1b845398a791623068c1948347071929ce1a182ed0eb209f45388999863246e2430c48d034617541e3860907fa16b42d891bc879729d40d191a90c822a243ac82ed091a2a0c29783cb15021b0427a83670b162bbc54243cb951229dc54186e7091a23cc0d185ad0c12176c37f814d1ea23e045a683ab00c207321b1c0d7033e457c08e80c5018e14a42f785f70aa6151c1e5807f10c209dc5398999069e0d8a539c3290692466a4cccc0901c6309a430c19f10c22fd45fb899917d22fec36082ed0eb213d41b3859517f22fc4534c40b029a130e25885808797035c8af85470aa6031c08e814117062e045888b870eb20d9c5c2813316d1050e0a1838106e20b7c094818d005600b4053819f00f20f2c5398a6f11ee29a403f816d01022a4454e8aa909860c6c54982f516292aa63aa8695155129ce16f807905fe0be41838a7316360e041b88b1496370e041b890d8962718740e54b0d86f20dc41854a73833e2c3403f816d17262c4c5398b96961b2c345a08b4916862cfc18d87590676130a539c31b0eb2130a533c083010229ca1e5c143060646320a1c129031a035c017802b005a02a40cf802502860f2c54c8b471636457c0b785290a9a154c5de8bc30b321d6453343cb828604a406b802b005a029403c8025023a29bc03f808115220f2c54e4b5786920e321e5c0d7023a29bc06b811d11ee2dfc5ab80510796033a5bfc48d06ea) (q (ReplayFast.packedGroup 6 0x1d743b18c1f0ec230842cd8c130a7212143a982f30e1222743bf88f5033a1e4c594806714b209cc05a48f58eba1d8c60f87611842166c60985390ebe308c3a988f5122a195c52c806b182921463ae859b13b6468c3af875d184630643b18c1f0b36304c3c389d913b618142fd885113323052487c7630ec2226e30c864290a3195c1cc8d46907318941d9459b8c0a243c012889b072e1d743b18c1f10a23054240875f1846195c2cd89d913b61d4c1c58389084e20e43be88830d5609cc52c90df0185226e48780250c0218141fe8a6f0eba1d8c60f875f1846214460a8657121e00943c3860507160e24028804f005e33840618c9f16ce29640b08081196a305c1e380fc90a31e1c3ae89d913b618142fd8a670eba1d846108927175a0bc43c3875f184627644ed87530c0a17ec60c86bd0a6a165c384889b0efa214426383971331249e493878714d235f431c8a710ec21d7c3694a73801a0e8a538c7870c0a17ec1d4844500a629be3ae89d913b60022534c7870eba1d84610875f184627644ed86050bf61af460c8a6787522666222896d80a6002248ac75f0eba308c191859f0ec6307c2448273033e1d84610875307161c2444d889d0efa1dfc3dc879310d2052405885eb023e05a403c802f16cd05c606b875f0eba308c3a985f307160ddc2cf83230bd605241b68171023e06445b3490f8eba1d8c60f875f1846243c32c865717a23054035806d14b22ca40cf82730b3e0c8c48a87910efa1ee40a549278eba1d8c60f875f1846195c60a865917a227644ed9196922b01ac52c8907833e241a487c7870eba1d846108763183e1d7c61187531902245449388850efe22744b6890f18321af429a8708921f1d743b08c210f0e32044b683ef0ec6307c48a8927110a1dfc3ec8d59121e14f45728043175a18bc0fb496d85e20bcc5d6804315c9243e3c38c810eba1d8c60f8915124e22143bf889d0f4a31a43b08c210ebe308c3a987090e0e1afc4878bff020e032457249278eba1d8c60f87530d4924561388273175a010452c490f81ae1b743c3875d0c0217cc1f78d590a4a13dc60d4907891202d23c3c6170f0d240e0cd859f064623fe39888bb0f061efc0a548f984e6122435548f58646167c3848731113622d645b88b4917f1af429a85970e1213148e7889a90c3003c41183a690971d843b18644904720943ea81bc8fdf1f4c3d5c86310451e1e327875d13b2276c30a476f8f0a1eaa3b5c59f029519d602a813e89eb1d8c3af864f0cf51046186813e87a312ac1d5c003109621fc3b843678ec21d7437c43638a2244d2160c05500110ad62b484a8853f1d742ed860883fb0cec170836c838709f40df821a831b2c8c1908b3882872e54408412f89260a7a094c7f1029502a62f9875d1741029e246800922e20e3c1fe402f86ee17cc0c9402d805e00ac01680a70152067c03c800d001600940c681290286070c16f8385056a07f45378a9911ee01fc0408a91153a2aa40978a9f0fde14a42a1854f15422a940718367152a2a8c17a8a930d8213d42ca88bf153504be24688f911ee0e140d185ad0a9218242ea8aa101c62a5454b812f06f245ca0fec2b5033e01e41b18b1b07a202040fe890f07562b9a0fecb1b060a0bdc17e82df01ae10443b5876f0f0e2acc56e8ad1160a14d436082c106320c745588b07060a2c1417b8add12360e041bc837104ba07f434a823f0dfe2c2403686750dc60ecc7e847878a8626623b7cb1b060a0bdc17e82df122a2b3c56c8aff15f614d436082c10632471c557476b89ca038c5598ad915962b8429a86c109ea1d642ca8a87117e2b5a208cb1b01ae1524208876b1332246c1d58aea8ed72c6c48a83ab15d1104658d82f701c6241c1d58ad287a345e447a807916360eae586812f825e00221b1c2f7056a01e4533892707a20d8c03f80e3157223fc56085430edd0d8e15a8a6707a20bdc493830505fa0e1416f819f14f629d4544875906c62a0429a86c105820c6453883ab0a862a0c27a85950ed50eae24688f510c21e74541836715090d8e53383d1091a23d417b8927060a0e140d185ad0a92182443085db15062a3437f86ed029a23cc17e8f811ea20eac8e481cc856b067c181836302de020420882b5175d104618382f906060bfc1c282df01ae15440638411091a1e74481896d0baa0f1c571878692db2e7c5e58bc717921d6429a86c10b1a29da481c0e317522e645d38bab0b1a14d436084f488230ad45d84363a2f20ad60a68b0c8387050c094818d01ae00bc015802d014e02a40cf80a500f20034005802503860ad45378a9900fe05b40b7808115222a741b184110ea61d7c3b08bc5154a032c53f8a9e88230cbc47c88f703462aa40658a9f0fde17bc2fb85431542038c1b38a9515460d3c1c682750262130c208840b00e519ce30e81c886c7035c54983630ea61d7c3b08bc5234a2a921b1ca931532123447c88f703462aa41b18a9f0fde14a42f785f70a86153c5508aa506ce0bb43608aa309ea165c2ca8aa71536102c55a84450d2619cc30a47ef953e123447c879d0f0e2a8c1b38aa086c72a642a483628f0f12340d185d5078e18241fe85b10797186c1d943639532123447b81a301ae16b430485d51542038c54a834f06c60e3413a81c7029a0f2a273c05100e50f2e7a284d51e9613bc1f18f4686c7) (ReplayFast.packedGroup 6 0x272572c46f22692b8602780b700e52b7e0bd8674958b01545624321837e0c823f9c8c10fe52b6e157829095b31c8c41ad15310691dc63b8800295af18bc6b2485b9086222442d48ad90fe22b256ac37f06ee0c42569c76318752b262b7840887172b24655838b057e344a567c723227612aa566c17b01f91fae3f58723101622c2564c38b057a0b0c6564ac78e364492562c17b01452b0e68f8d7f057a34ca0b8c75f02e2302c38d8c0c95831d7c0178c330e3630ba55fc42119992af66288c4f0cb22f623c6c1610032023400190f70f192aee2eb851c9573045c0694ab5893a0a1c0614ab3866e1cfa3d6c48b0f592ac624985a30c111aa63ad86a88da31b442d5873c8bd30c8c39745e38bd2178c06d8aa502ea2abe3e187a084db186c1364aad8c420eba555c5430baa12343044aa98c9e1a7a553c63b0c7a01224edc39908fe109a407c5eb13b605e20fec31d0eae098432e81fd101e165a552c53101b604120a5c19f0b3a052a2cbc7570b2e1b0c3984aa3800644a40914a7f872a135c259479585e614f42f587950209104e0298412949b1d8c3b083e314fd221e44383a494971d7c3ae8a4b149a0dfc1bb840f0622310a550c215009102a612e80a8953f10c454ec05300e12a6e239825d0d392a66445879790de1e5a54bc273091202c254ac6190c2923fe2cf88fe95270e441f283ae9097212c548c4b70da52a3e0d480088f070674179853d0f0604123dfc86f0f7d203e45a880e951b2cec5bd812118812a261c886148f970e4486d47858f0a1f2a3d4c7630eba1a5a3bfc77f0f512a1e1bf837706191ea642984c48f071ea43c188a30e110ec631483b0950b0c8c2cf8a838336052a540c2ed033614f40824a0d833a167c50647db91121f6a44ec19d11391e9644f87a4902320441b64a7f8c36190a0a1c14306d902a63b1875d0c0a02a434e4a7b833a042405a8a718f4a227c3c94809918220223f8c19b024216fc0a4c7f1029129be4518a6990de1ea2533c64f0cf9298e02b800894b3193c34b4a0d8646052a505c783033a1ea4084459b8ec61d842cd49db8f8621924ccc0b708e5249e2f587958f4a227c43447818f021e5248ac8810f8723043e1490f8c9e1a6245bc38f0c420eca44ec1090f72052a425c7610ebe1d7437c86fb0daa139415782931073129c885828c900b1d843ae8804900f1d843ae838506ee0b5416b88058a361be23f7c62f1ab11fb608580f883830e3c0e047a38ad244323ccc56d22191e463f783a48efb18643b0875f0da91d4e6998d7f070a0ddc45b46ab9a9a10846b746738daa032c369438b9a6a32ec69143218ec61d84302860107fa190a0e0c4e1107100be3ae875f18b600bc428876318aa070432c878717b9070601788510ec21d7462c875f18b60e141bf81c1055a22746be41c1864207b40e0432190a200bc683875d141a1d8462c875f18b60c8462686bd1afa1b5c41c890f0526351c1e9800f038a0e8a190c851005e341c3ae876118b21d7c62d84b70642351c007823305261afc6be86190da90c86428802f0ec21d7462c875f18b60c8460186bf09c235f2190c38506fe467a136c3f7075d08ce1d381c58fde06ea0e0c619109506fe3b18761041619120b6c7850f3100be3ae8a0b005e19cc0b6802f0ec21d8c0e2416d8eba00bc5058b12805f06b43ae87610ebe316c3b18c550ea600bc622848502da2f740e0864282db09b432c832104661aac89e87ec805f06b43ae875f18b61d8c62a802f004a0104531819f04e6122405a87910efa1fb40b68c03037e2f7432c8321046505b63ae802f00862be40208a630ec231643af8c5b0d7e05b2017c75d0ec231643af8c5b005e1afc35e8c03189a06fc06582a18c0a0e2c1c4807700ea013c061402f835a1d843ae8c590ebe316c302838b071200bc53180c3009e0a8459e80750b3e0c8c0df8c0305da1dae0cd9198854321443ae8a0b0ebe316c3b18c5500ce2f7432c91331af900be428875d0ebe316c3b18c55005e06fc5ee8659055635f2017c7630eba31542448273033e06b43b08c590ebe316c3a98c03063a0bb40b68af905422014403877d0efe1e4440787bb01620db4017876b167900be03c87610ebe1d741c5814d018e00bc36b8b8f02ce33920b6c7610eba316429e82ed0ebe316c18e876318aa1224139819f035a1d4c2f9838b06ee0a84402877d0f221e8c40780b1020a0db403c80d702da06545c748f58c3a1d8c3b082010c8922de68f82d7057a05c244ec6bf180507160e2864491370e8c443c7ef03711ee63dc88b70f45214630b84f490271e04443478787120dfc11f464d8ec21d7437d459b8c2e190a0b8c75d0ec6307c2cd8c13090a1d84610875f184619345e886590ea609b435588870f0221ac40988850efe1e94441877d0f72226c3c38d7d0d7e2ffc47a8ae505e606744288539019604140b88b288c9b1d743b08c210b361e1c3af8c2307120dfc44e86bf17fe08fc3b18761038a06fc32647df8f0a1f7a44ec75d11ea2b9444d8763183e1e1c3af8c231afa195c60a889d0eba23d4572859b182600cc0358a5891eb21443ae87611842249c48a80c9018e2ffc59482ed11e92456428875d0ec230843af89151845249e44d88510eba1d8c60f876118421e1c3af8c2317a219646be89158d7e03245ff489b8ec61d842cd889a913b)))) (q (q (ReplayFast.packedGroup 6 0x475677a84bf1dfd474e0e581c90526089414687ff043d474610a81caa39b3a1c1eb8d8ea39708541f78bd88ae315c43a351c99062101a8e3c4e52269470e34d8287013d46fe1558af8a37b2f448ddc7e910022c028dcc00d1bcd46de1d083d3079e32ee2728cbaa36715ac25491b19092213c86e8803160146b60068caca353187410a83ef0c8d469625391a387a613941e751a18402079a613cc27106d467e56d81eaa33b00346e64b3b87c62cea8cdc00d00261db264fc017193d466621083a6a32f090411151958026464e3b68cad106243628c7c291231b43f43b8518788b230928bfd0e3037145f60f187e4a2f70cc43a051798d1a192a8bbc3ef04160f341e781e703d213f4346864b22eb0bec38c517380e644268848070a2df155c259516988b20f9c1e65153857e0a428a8c04b0216313a8a4c7cf227b4374110512984421ffc14742dd87ca0f3a16dc2dd06e20b6a884c333047d441630d83e3075d43de5fb83a6a1b71fa43d590ef0746436659e8404a1af0af46d34d358c8e190c18287189a2718ac316901899eb13342594ce989a212ca672d00d04923a6a666c4d30961330e10481e69977129c42488451062206c2028b3d074132d68ac84aa995b2fdc1d14cab84120b1c0f44c9f8022399a634c40922ae12a262dc25118b308140f34c55802238ea0a8c13903460542627c20b07de0f341e7804b08d6151c2904b858ad62e12626c63903d1311e15f8bfa988b0fdc57a4c438756129a620c4b7095130ce89a83cf088e0f4c615d0f30809309e3bd821e984b0f7c1e64c2387c60f325cdc1f3173530860058b66983f1f241b64c1b888e057c0514c199086219260bc3e3079d305614d81bc9827186c57a83af0a8216a43044c118a8a1c62606c0111bc130260a680ce9807053409c4bff801e002c6f04bfb85360a325fcc63b0d312fde40d800297eb0b5c5f9c2f901ed2fc6011877497d308b40de4bdd8492087a5ecc0b700912f4e085804a97a3444c8778bcd8ad6101c2548bcb883612dc5524bc9857e0a325e3c1ed03d1071e0ff81c6978b00443bc4bc381d21e7c3b84bc1821601125dfc0110ee92ef615f8bbb8eea20041464bb98ef220dc2024bb582f6026a5d8c2f705b12ebe40986a8975b18a40e64bab892e030a5d4c55301a507ee12881fb03cd2e9e43487f8974b18a45d1c43f07652e86401828c94e710845394b9f9b4600347734b9d89da13c47744b9b801606e25ccc2af03d52e5e4478b9388122e3e272844722692e1e2b583cd079e111c2728b858812455c4474b83884222fe2b588be97032c140dc4b7f879a2124223883108112d9e009877496c309640f34b57879a0f4c1d14b4988de0f325a3c3350e811f960f581e9048207b43f24b438482087a5a0c56b111e212488690dd055e2cfe111824103d52cf61e98b3b888e0f323f2c7e5043d2ca612c8ac496430a6c58bc28d220a06f258ac22d0842003c58684049627207c4358664961b20b441b87cd0ef606e4584c21f160b07b412081e6960701448ae4b01851e0884149822503992bfe08580ce95fb21b44644aa58c520eca4edc39111ff06a420748c1888e101245fd159111d22a62539117074d229e028814d0279227e1c8840e912f15ac20482911123200c41b488f8ad612aa444d0ef081121fe0a680d490f31a9c40988648253066c0944795833a1e5243ac19b11fd1dae18d876a8fe3164c3f848738eae22fa437c19b22911e0e3ac878290c7067455248198b2a276a2f4c7570bd1202e17e91868e131d6438447078eb21c1a0a3c19b028d1d1e3aa8746815b067c05640af833e02ba382c7590e0902d60cf80b48163067c05846a58eb61a92351c75b0d4504260ce8108820706740814105833a0412080c19d0201041e0ce81068e5b1d5c39647318eae1cc2397c7570e5d1a9e3ad86a68fef20643fb47c190321f023e4c86f0f911de640587789007202c40147b590161ed23d9c8630f65210e44488428feb22243fa4867913e219a42cc89f10b1214e44f88529057227c4154631918218c2438c87f11211ec643f87b090d7225c43c478991521e2229fc8a70a7d21a6453888e8c6321cc318486790ea18c22f5c8710bd5219643585ea90bf21a42f5481590ce17aa3b2c8650bd514fe42f853e86db20541b640038eca000a3bcc77900051da63b4800295f70e3c86f4173833205ca0bac19902e905de0cc81768167067c0594179833205e23d6c5cf0f591b463af86d095671d7c5594aad871e2ab2209c39308252be60d48b128b2f0c742cb4a97833e2a5a47cc75b11f10f2e1c783ca825f152409741c385fa070a57ac38f23452bce17e91928187069c06143af871e0eba20ac393082906560d08194832306840c843ad871e0eb21d9c38f076512c61ca84b0895f0e542574af18eb6435a1e7c391079d0f361c883cc89670e5425944b5872a12d220cc3930831079e0d581e6882f0e4c20b47418ebe1d020f4c1ab03d107960d581e48e331d8438c41c9835207220e5c1a90395071e0d481c6839b06a40e6418f8342063a0c9c1a103251d463ae87508e7f1d7c39f473d8ebe1cf239dc75f0e751ce63af8738956b069c55a426d871e09b23ecc89f0fb12bbe14887ff0441205e1b685eb162e205a406c80d06d92bae1b68819102d2ba614882230fff45a43ff4ae782f6) (q (ReplayFast.packedGroup 6 0x1d843b18a4b0c86029c1f78a4d1a8e15a4640800d07a61d7c3d591a3074a2a446be4a9b89ea029c5268d4714961d8c3b0864307de320400683d30c8a07b48748d7f0c5a347c47a8d0715360a4c0dd87d30f560e9425b8a4b0ec61d8432180a707de0e241c2864517660e442fd85f3081e35ea54dc0a7158e13d48748d7f0c5a347c47a8a9a958f292c87f4a9b86ce029c52587630ec2190c1f784a107120e143228bb3072217ec2f98ac7081e299c54d85850ade3002563c4f51afa341c14d8d329097292c3b0875f10952a6e27a926494cf029c1c892328fdf10242238a6722690c8645590dd0442197439040a98dbe315a053ca9b0642029c1b385fb0be602a456a85850fde090431784f50ebe35646b28cd10ade30fc1118ad30fd2195c91047ef8ec61d743f784470d391fbe05384f515ae2b1c3f74ad795ae029a563c367014e2a6c19080a90bf617cc2c28ad50ebe18bc668856f187e2b4c32c865722c92a6e05381cf0ec61d7430285f307120ddc54d432186fe0e2427a823f014e073c52587630ec218142fd83850c8a190c10d83f7088a2b82054c05514961d8c3b086050c0219143218215169a0ff2053ca4b0ec61d8432186450c0a17cc054847306ce18041908ac7009e06a410a80a68643292c0d58afb064106fe1208c26815306fc1bb8389015206fc1b387610ec6292c3228ac7042a1814321860107fa06a457d4ac789ea347c52587630ec2190c1e9864503da0e241c28cf3043608b41fb925d1a2d06fe52587630ec219143ae81bf11ea1a74120825903c61bec27a8ac717ce2f7c116862b1ab12f7e3158cfe958f0dfc1c484f5047e0d9c5638c9318de112c63c4ac789ea1d8c3af875d184e2f7c5f18be10cae2b1a649c3671a1a33fc2258c929a1b002c3f24d0385760a3263ec4d507652f9e27a8d0c86cf292c5f383671aaa06fc63e801711ea340c00587630ec219140f684f51ace08b48bf4be786ce13d46b38be703ce07b447a8a4d1a0634fc68dc22d22392f9e27a8d6706ce292c3b187610c8a23d452681e31a0634fc116923c86cf1d843ae838506ee346c91c862d1ade0d9c28d82d50df52b9e02a8ae6957f07b43224a4b957e448c3ae860b149635bc3b187610df60abc34c824115d234ba525d123157e1d7c6bb84f51ace1d841c4837f0c3218746b68d03047e1c9c1168a4b0dbe2f9a919c37f06ee48ca6bdc58509652afe89184f50c0a17ec930860b0eba1d8c34b84470d32090455f885099c31dec1114abf8c3a182c3ae87630d2e111c34c824122462afc66a8c73043e497c3f4926319da43bc204856b228235ea55fc75d0c161d8c34b84470d320904933860f0c1a13d430d8abf081e338255fc75d0c161d8c34b84470d32090493391230c1e18342078abea4cf15bc892526599c247746bc4c7389ea31cc6c15263a246183c30685fb0be6103c2c252618c36111292fc37f071213d4314823f24952af63b1875f15794976210889aa4b71f340dd4ac7958e360a92cc4f5045a35f292bc56b0951495600783a2a4a72e5442f52518cae309a927c4bf0749493687e828ca2c7458c203524b80a2053403a52498f9a06f2686cd7f045a3432923c60f248b1834004524396e22d9406e8a78a483014c2188414a47f00cc53d474980b21d22919c40f0621448e307860d12d934ee11f806e9a1f106c5498c7299ab13d41c4838506fe0ddc6c1822d1a1d31ce6bb84211aa12afe55f8cd48293066c18f814894cf1394255490f801e0e9a428d1230809166e0ff81c889eb13d41e9859a89eb1d8c3af84f50c42193c220867a89eb1d8c3b0875f0c0a180430b86450c8607b4428832107fa085432784f50cfa106c112890f113633cc3178cfe921f0c8469d862f1a2d2146428841b0ec21d8c30b8645121e48cc0f188f50c860fbc3af8c7319ee31dc0058a670fc931ce3b087630c2e191491988f50c860fbc0f6875f18e6299e1128a6698e7243c120889b18e6003410f83a310361f8244dc00f113548f600787e4a47720842b49111095148e66aa862f1a3543ce00790f2a46f200c88152358c3e1852613cc27080948ce48787630eba0e241bb825d0c9e11bc34b52318c9e1852917c7630eba0e241bb825d08d21a5a916c1ab0c2948ae41183a28fd71fac1115229915a1f9a913c8010521468e88987ab2345489625f84a4a34712fc1d291a30949488e0d486230c29447688e8220a44343bc203521f916a205290ec8f924372a6454b488991121fa290cc5690955485e205857e881b103400452159026231a909c1ff03cd484686e8222a41f194402984370829483642188c6921f1d8c3ae890ea417194420a5209805e1c6c2035207833e219442f87810f4a02cc1b48108898717dc2f7854d0a8e130a902c5a10b09480e04c920186aa064a8ffc5490a820f228fec3d30c8d47ee1a791f985f20b5a5ccc241173147de4188404a3eb07240e591f3844a0a4c89451f187a60f3a8f7c18104aa028a8f6c04f1c9945be21083a7080e12dc8b751eb855e07a28f4d1270441479e10081e8a3cb190436c51e384820abc57451e1896e12c28efc629044a0734149841b0cba2a9425b86c8a3bb0e542074cd9865a09d41c64cd799b2335c1c6513788a644dc35451dba24e087a8dbc4bf0d9132ee8db881f106210142238cbb22694766001881b2331) (ReplayFast.packedGroup 6 0x33b62538cd9a22e0e92368c3310da1335602b84630829334689a8a9b0d3932fe32984690829329616681ea992713bc2534c898936030a642c1ff0c3a46840e5859b190307a41a782f5005d31fe31481ca98f30be40f44c7786b2177c0c94c738b4a1cfa637c5d10ea1319e2ed8c6586a61d42630c629154a105c1d785490b9e1684246838c98bf0f3489a8be18b9a2f8262bc56918d1314e90f872c98a3073417e81c8842308440e54c1d8f6a20da5f7c1ff17dd304e12c81ea980f16a41c64bef83920cb40e54bed87ae0e8a5f3c56917bd2f962e785d509692f8e10581e697c3150c3a94bdf8812455c2554bdb86a203cc2ec8194972317742ef869e971b09f4193831496b7069c0d281ff00892d661d38b53a22e12a25a8c30d026d2d3e40d9254969b069c0d0809a962319f433f833115af16bc39e4ad5802e008c6f24ad38bb2063a563c5d507192b0e2108404910f003c4434ac18d2e025434c4abd8dea45d2558c51309612a6e2eb8a9a9557028404f85d901e60d4402a819095370d4c37b8750952310bc9054a87866a19e439f4a6d8a86154407c4a6782ae0332526c51b22691ee63dc810494970cc439f48f58c1a1912454c60f0c89212e22083ae905f1ab4405881d86ae1a5a405c6ad0d3520162d185a909651ea603a807104fe030a3cec5f702b213443c4c0d5019e0bfc8af47878c2e193c22187638d5a19fa3b0c65300a610d420a475f84120b240f4402f805e33623aec02f1825054601781508ea700bc5584745805e2aaa32dc02f14d91826017879c8bf700bc40545f3805e2c421c6c02f0c110c56017838c86270c4c1b7831489eb08b4686438b80d601221c4c121167100be017839314961d8c3ae86530d3218540d5922e85432fb45f7871b17d50716885828e814f200c1474039801e07141d2402f814e00bc1508389005e349c01c8cbf014e18b44028d8487130e2401787531aa223d466a802f14961d8c3b0864511ea07b444d8d108713292c3b1876107a6190a1c2c5cb068a1d121bbc3450e8d0d9e25f88a88073035c01c881c854329346394039800a0e141c5802f0ec61d741c4837700a2013c5338ced194a00640b082a100721a7412e8367169623d466a436789ea23d43c34039805e00e41b387630ebe111c34985f3044a17ec693824916b649445ac45fb805e08940f582af15de34da2f9c03916961d8c3af8b750cb22de2150c367007200bc0538a4b0ec61d7434c87a90482111c046878b0fc620bc10f8405044a106c68782a08b0312b42c04385870a01842fd43858f1200bc676838b00721d7c42583850be6013c0318ca502c22d4c32d8b8c870b212c3c4802f19da0e2c06b80390cae19641c2804f00c632940b08b4e90971e240178ced0716035c01c87630ebe20740278063194a05845c88b8b0cba2d4240ec3850be51e2606b878900a20e12403c08100fe309a3c4c0510be700bc05383910ebe1e221c5c0d7005e029c1c8875f0be60ddc0ca819100aa0e2c3c4c0090bf606a466a898e8efb02dc0234753949a029a1c5c0d70be60ddc0c8819500aa0e1601c80a707221d8c3b0875d070a0ddc00485fb03560b5437d838b130619644e9460591761efc0a345fb814e0e4427a800903521e1a1bfcb950e0d05c6120919e807709045744039805e13d46c1402f86ce1d4c3be8421005e00e430285fb09ea029c52684450ebe17cc1c4837f047e05c45ed822d17ce43a42bf803b1a091df60178389014e00e43a98a4d06ce13d42fd85f306fe0ddc6a68cf721d215fc6a1830d047e15a41168bd6805f1d843b18a4b0c8a190c05383ef00721d4c0f68a4d005e31dc67b800b045a02a68a481b8805f1d8405387530c0a17ec27a8a4d088a0d9c3af8421005e02a40b8c03914960e2405383670ea6108439381710c0a17ec27a8a4d088a00bc38d85f306fe08fc55e90ff0afd180689a881f088e47da0b8ca4b0ec61d8432183d30c8a07b46849259113500e63a988f502e200e4300877d0e4e18b4690477d8c0a17ec27a80a7149a11141b38421005e1d843af80a88c03029c526862d1a2d00e60b888f50ea618142fd84f5014e29342228a4b0ec61d8432183ef0c8a0d9c3af86010be600e46a68d4b21d21c9c2bf84e31a8615a46288c6518ce318432d86c117ca070c603403986ce029c5268a4b0ec61d84321864503da0f4c30285fb09ea11143a988f502e21d7c2f984210efa00e46918d2121d21c9c2bf803b1a391df630285fb09ea029c526844514961d8c3b0864307de0d9c3af85f31912321487487270afe31fc01dc56918a100e6210800d14e6005440e881f0f1220c401d803924121d8c3b0875f18a61df462b46ab85e614f4355477d85e614f424482730d571c1c326c6a9102622820b8c753149643fc2fd85f30afe029c47a88070c9a18142fd84f5149a11141b38a87158205c421086ab1a2e0af46944753814e0d9c27a87610bf617cc54d857f1af215a43be88f5152234cc403884b1afe2b0c3a98c1d0dc24432548c36709ea35e42b485fb0be615fc0538a4d1a8e292c3b187610c860fbc1c483850c8a2ecc3008d7d09c612fc5338c368efb0d9c27a8d790ad217ec2f9857f014e29346a38a4b0ec61d8432183ef1902003432281ed0ebe18046838a910fa606ec149877d1afa138c25f8c610d7e317a548c36709ea))) (q (ReplayFast.packedGroup 6 0xdf42fe80fb0d761d04506838882cf06840d18a85161d03ee0d081a714a2068c587837d0bfa1cb45bc87410d961b345b78b5f05d60c6c5988c38804f069c0d183850242293c0b38b35091209cc0d080fb151a009c2df80ab0e8e2ebc46341678342068c07d8a8d0eaa009c0d383850242293c2df8a6b015606942af87470712231446488cb0b2236045ca816724be18f431d82a11631059e0d381a3149e065c179853d0e1221b4395847d15d62cbc132868d164903ee0d381a3070a048452780ab034203ec59a868b0d122c94050807f194503ee0d18385024229ac05581a1034a059c92f8c8b197a03ec5934167834e068c0908a4f091209cc3ad85bf14d6065c29e816703460df42fe85910e7e2ce20b3c86d0057222c3544027834e068c1c28121149e29ac05581a106c20d140b3816306820cf45468b25164e1a2c6458b3524be12242938027006200ac3ba8b190fae078c0f08d24870b06840d18b730a6e30ec1c286cf868a0d04546868b17d50e160d18b3303422dcc29b8c3b0abe30fc191859f034a2bb41c28c3d0a7a0bcc63681a714ba02ac0cb86cf151a172c3a388c9119621b4575847d04ca1e5661a868d17d51b3e0d38a5d03422dcc0cb868b0d122fac61a82650b9211f440b43778b960dda29bc1a515da0e1461e8c6d03462ccc0d38a5d03422dcc0cb837d0bfa05ac39f8c3e82d709cc29e82f3064614dc0b5816506da29a408245378646167c24482730a7a0bcc40b81630f290e1663681a515da068c59981a714ba06845b980ab0c060e0c0cb837d0bfa32cc48382ef05ca0bac5db8c0b180218f46458c3b151a12242e585370e821c643208c3f0dba30a42cf853b070914de0d28aed03462ccc0cb86bb0d9e1b3461b8c3f0b3214dc6294c6d815631b2483d2631966481c0d28aed034e29740cb836d0f2e490c6149253176e00c431d89071875494e9318cb3240e494a931c1a116e6068c1a2833d151a322c6054cb383462ccc1be85fd06360c8c6008cb3187d494e0d28aed034e29740cb836d24861904614524394d214ec5985207834e29741378273176e18f461d4cbd8bea0dd43788750996f322c5464cb38d9a1d02645c5f506ea1bcc3a84c398212052c2638027005632b2598c033021121560d181a5096e034236fc4ef0955157e2fe837d0e7d0a860268031191503ee07d80d9197902ae2fa837505421d4436f86f30de202ac0d081a501f617f41be873f16e630fc61c8c0b01c632cc393870b196d02ae2fa83750ea21b742fe837d0e7e06840cb81a50abe15b42b38a6b07121d5c055812124a6490c5b885310e53217c42c84f881571d5c0d081a501f6069c0cb81a3161e293c5938b3101b20b9419e853109f232cc42e88550e521dbc40687650156041a36fc2a10dbe17d41ba87510dba069c0d1925f240e494c0908a4f091211f459a8689165d481e9038a6aa4c3069c0d08a5104e62dd292fc1a103462ddc0908b36871306840d18388a4a7069c0d08a51091211f45ba868916d929ae0d081a3034a29ac0908a78a40f159c2af8197240d1b7e2fa837505421d4436e85fd06fa1cfc36f52078eb20bcc29e92530e0d1b7e0d381a1032e068c0d28b7314ba30fc5998aed187a1d5c2cf82f30a7a1c1c45088a31026345c61d8689186a172423e886c854317f41be873f034e06840d181a5151a1d5492c8b7314ba30fc5998aed0b96167c36f827304de099461d8bb7054218f431f868d187a30a461a853d0066121c04092068dbf068c59985fd06fa1cfc61f859f064606845b985cb068a069457681a714ba1d540cb925f15d6232c8a5926118761b7c61e863b1852121c29d8816a4c3065c575888d034e345c52e525f83422dcc2e581a515da069c52e8755032e0bbc1798bb7187a18f461d84890c821aa4614888b0a7621b292ec0d905ca307c0bc52598342068c38d838987122de2928ccf7071934ee1c3837d0346069c69d523d9cce48e63178e60a4670f3489a83d309ca33b2917c3ef170d48ae2e6851ea44303cc2ec8190a41714b42e085eaa413012c06151a38a9a138a8c0c42f082d45fe1168220a277008c3bc511d85a6304a88bc3cf091a44d287fd119037943a6691856d2301361620b848b083131f63148c7c97db00345f64d83906e10226bfc7fd10920a3c2548293096e03526bec5df0ea135ee1f081449af3143c89a4d778ca610621d8c38f076135be254913b0e4135b654885cf082d359e1f1861b0c8d35960d381a300e1356625f8cd9244935560d584a101ae13bc16a851f12ae246406c89ca9aa306a40d381a306fa0e1c9078d3a9a9b13c48864d4b8e4e21326a3c4ef057644326a1c1a70342027269fc1a70342118c04e4d3783e6226a699c40b0139329e38586d48f73003c915435f8342069402880f7194d0d761ae835f0f722a0a396c3230e5934be1038c79009934a617e82f503d1349e11d81cc8b0316842e685809a4715b42554d2187de0f3268fc01d08962ee268ec04b008a150c24d838c9a2f09cc24486a894e3183436986d906620bf418a452785e614f40838a710165148e29385ef0a4534461ca83910726175423985ff0a39343e1c88393091a11ca686c41d083e217a684c2f30e09341e2ef81949a0b006c0088de299ff15b42544cf78a9215041e74cf38b0e16142e78509226908d611a82390629) (q (ReplayFast.packedGroup 6 0xbcc437816306b91e560d38a5d02522f5c135886518761d5c1b281a515da04ec0cb92630c7a18ec5db8c2905de490c1b6412986ca069c52e81a515da06845b9813b004e19e461f87570b3e052c1b4826f04e62edc61d863d0ce230f4617853d09062a0c09487bb02ca1e94082414b8cf230fc0d38a5d03422dcc0138865187619c4617848302961e04058807f01021e520a5c1a714ba009c33c8c3f10ca30ec3388c2f06ca1ef40a548658b3e1d5c1b281a714ba069457681a116e604ec0138655032e068c0b58489187a498c47c888b111a204c3cb8aeb14b60b945db8a0d0c82322c6148a8d0a76172c432467986ca009c3378679187630bc2ce8a610f7a2a0a530c1a714ba122413980270caa19a640986a686cb009c1b2831f06462f5c61f866f187619a40d38a5d0912009c32a80b50f2e222c353466997ae009c33481a714ba069457689e713d200c40198bb715ee30a252fc92d125e295a52dc0310169295e3279234941b04ec0d081a318162d940908b2690970af44e0477785361ddc253481780a6105a0f1c6170d5a190a0b3c62107c6212a09dc1a1034604ec0b381e3102e069c0d0800712ba268c475809b14ad205e0b381a1034604ec40b8a0d1329078e0b381a1034604ec6758a5b132a078a52dc1a1034604ec50681e38342068c09d802703c6201a52bc07f191928360d381a1000a06ac662809b04923232483c64f0d5a1a6243cc50f0969205e40380268f8309cc24491430f81201e327918a82cf06840d1813b19d6205c0b38806902f06840d1813b03c627a2403c0270342068c09d8806902b11a420c48078c9e090411187e721fa338c6639223220633023ebc7c91192452a3e0c2730d4d18162cf83230c0a1cc20b3c1670e57009c30f80270e13279c4f4923083c70e0c1be838706ea0e4c1ca81e28abf09cc244887882cf06840d1813b19d6009c0d081a30276059c10ec65100a610dc20b416787060df41c3837519a615a453f8cd681570894015c1a92265009e0d081a30276069c1be85fd004e337401580ab044a08b403b821d198102ae0b3870908360df41c380ab047e009c0d081a3027633746b2805319a610846648aa50c52001c0d4802b0706069c2fe837508021cac2b4873f19ae157c2698ce30e4e18543478a648e57009c0d081a3027633aa384c02b034e296c1be8387015608fc01580270342068c09d81a70bfa087639f8ceb02ce08742afca5f0e36298210ec35f02ce009c0d081a3027633ac2fe837d0e7e08721afc6070bfa0e4c1c78444843b00ac01381a1034604ec66e81a7043a338c3938a5e843b06a41c1837d0c0e17f41c383750c4e18543298cd3088a15a466b84d30da632f425741678056069c52e40ab8056069c52b402b804e06840d1813b005602ac0b38cd300a6106c329841682cf106c66e81a703460df41c38421199201dc112823f00e218a402783af191a01fc10f87e3104e331c0278c8d010201ec03f83d30c520f8c66783c50c5e1394662835f0402038c8e940ab8342068c09d802719ba00ac0d386070bfa02ac112822d198201dc037804f00a632346698445230a02040e4840510664444100838306fa0e1c1ba8cc50c5e333c31683e3182e339c1d884e50a1e12dc2538cd68157009c0d081a3027600ac0d380ab19a6201c0b38c8c8157157c0d081a30276009c01581a70e56019454f8cc90f8231c40068709015634fc6678bed103e437410e47c1870e0df4395823f0e5b069c0d2821500891cae0d381a300a601ba384cc8d00fe01ec8ed40ab80ae069c0d080aa8d2308540e4455f804e06840d1813b0abe00aa2b8c7c1028d157e6b2804f00a632344038cd28a6f18643858642870b18643858644854309246134167809e350c22380ab184d00ae0d081a30276009c6758cdd05421c9c67181670cb20df41c3802b16e6253c4a68b4b16aa1c6c5bd8691070900ae0d081a30276009c6758cdd05421c9c67181670cb2069c1be838716e6253c528894d16961c6c0158b7b16da1a3c1c2c6150c4e08fa150c1a10bfa0df439f8b7883c7335c2b48cd2805709040d381a1088e00aa0b3c1a106fa17f439f8b790342009c0d1813b19d62dd466e872719c62dcc4a7894d0e362dec3418a948057028401540fb809e350a055c241013500ae0418c8c804f0e1405581a70342065c0d1837d0bfa29ac0138b0f14a231b4015925f05e603ec2f2848908fa2dd45b686890d1a1cfc5468b5507120d0c13283230ae103ee1c28a6b0056497c29e82f318da06840d18027161e164c0d38a51032e059c54685bd0bd61dbc07d8b3105422da4018863f1689059e636838514d600ac92f853d0342068c0138b0f0b26065c0f185eb02da069c528816716da14dc3458b5504ca020c05845378342009c636838514d600ac92f853d03462c3c2c9819703c621b44458b7524c21aa2150c76f0211078e01381a1070a16ec5b681678d1203ee01381a116ea0e140d38a510abe345c1c4888b0f7e059a015cc6d0342009c1c281a303c600ac07d85b90b7a2dc465e8a8c80570684013838514d614ec5b4863b24c206845ba81e3034e29443208b45006202d43cb802a83c706840d38a5103c312242438b750c762da207dc3850342068c0138b0f0b26065c43688150bd622ec8a391cf0ede0e140d081a3004e2c3c2c98a6b0156) (ReplayFast.packedGroup 6 0x3a8c59b8eae96e315ac87d4b6f801e20043d591f107492db600f877896d7003c00f918d16d30a6c6814b5fa4b61fe25a5c00f05362d541b48e3f05760a3459088010ff21eac4348b4b121d2d561e983ef007207cc6ca4b4b8cba46da59bc50f09611806210860123312cae30b8b3122462cac91c862f166d2d167468a6118292ce6112924a966f003c73d8e7d1cfe108459a84b7156238dc01084b30aae43ea59ace7f045a39ec210800f2332207c4358e850e4e1992595cb2b166318bc7404b2ba472185c007862f16552cbe74584211d1d2cb671f84211c852cae25f8e7b1d0a39fc593c569164b46642108b23a392207a58ec00f121e08cc41281f30faa2fa46cc4b19a31a440a587c6171cfd2bde11690ff22fd2bb61578700957b0abc37e4ab3855e1c0c37e4a8d8e1e1be2543c2910e460abc3a1870094f310d41c64a6b8b06009a534c29b14cb15b488a4a61845a3ae252fd15f023a151c1e44a5b88c2483a527c6b304b928362308d20925f1de44278cfe924f08b473f48758aae21d245ece791177118420a88b998be106245ac4612465220e01084ef188521d620d841690cb089403a482f875612a2405c3b51aa920260ce925c8f831d5458e455f833e157a3cac34705b105262ce814882a301440a8479388f2482a3b7cc6108291cc62178d6c809b14f4026472f8ca24602395c62509c20512367c01d1a091a9e0028d508cf314f468446698c9e202a2f5c64f105d052e311814a8bd30d4491045e780ae34fa2f2c6231a4d16461ac8d7c8b130d64683458796b632122b3c5451579120e1a68c6e871316bc543436b8c520eba1b2c5b315650d7619a85ab0e7d0b161c8922c84d71ab4322425186e60e0416a41e18b1217b42c3419784a207aa0c6c2d303d505b629c870682d7169439e416984ea09720a5c23b039104ee13386a88203041c16288090f4101361798706804f013409d814b0242068401381010c3e25344a792308297068c0138a5f0203069c0d1804d027605ac0908a4f14d6009c0b485910b1e0e245968667020200c40c68b188203009c09d804d02d604840d181a7149e052c59a848904e6040453582f30a7a19540b68161020e19a43d3418d834624bc49681a7149e00cc57b8b2a82db069c0d18a4f091209cc0598797111623e20b4c1a70346013409d816b0242293c0a58b350b7e0404535853d0eb2009c32a81970abd052e0d1804d027605ac09085bf020229ac29e8759004e065c0b6814b163205a42f5876f034e068c5278a6b05e614f408480330c7e2caa0b4c04d027605ac09081a3034e293c0808a6b05e61d6401381a1090611f45968b2f0ce22c8c344826b151a0d141ae81e08297009c09d804d024205b40d381a3149e16fc0808a6b05e614f43ac81a1032e05a4241847d165a2cbc3368389031a1c6c0a5418d8242068c0d38a4f032e29ac2df816d02d2120c596866d071219c40c6803104de19540f0872f02c622e43d2810682db068c2c8858f071219b45964169806209bc0b485eb02da02ca0f0c1a70346293c32a81970bce120c59686710cda06341c48aeb117a1cba0b5c1a1034e294401381e124c209ac1328b4b16aa19c45b584830d1604ec02681a103462a341ae85bd161e164c0808a6b0a7a1d640138655032e0df42fe886d117605aa1aec37d0bfa1cf492c41e1809a06840d18b0f0b26069c5288101027629ac29e8759004e19540cb81e10d5a157c5ba41e18276013401381a10bca19540f086a70d5a2dd20f0c1a10ace068c58785930caa0df42fe8883116a05ae2f4873d07110406026813b004e19540d381a1032e068c0d281010242164c5288a7916ee05ac320863d16d207845ba853b0eb623e4445924310da0b942de8cb7141905ae026813b020204840d08b450276013408081a50342048453c81a714a200c41378b77004e19540f080b50342069c52881e1034a29e4018826f05de1e4c3cb87a511161a9c5ba863b06ba2da2080c04d0276009c32a81a70346497c0b58a6b149e04041b28489090e2cd431d8b2a86cb069c0d18a4f163200c41378365016504060d381a3149e2c6401882ef03422c3c32a81610d5a2cd447c888b14d204021b4c51b079d0d960d381a3149e2c64018826f05de1e4c3cb87a511161a9c59a863b16560d7629d810882d704ec026925f004e19540b58641034e068c5358a4f166a2cac139848911f200cc4458797016905ae0d1863d166d05a60b08169124e041a026c1a3009a2cca0a5c68915190136013804d0253187c384404d834a2bb40268c3d0eb2069c52e81a116e604ec0cb837d0bfa04a461d816b06b904a60d08b730276068c367804d187a1d641b4812906ca069c0138655032e068c1b58aeb029622f403b866d187e167c398436b834a2bb40268c3d0a7a1d640948365034e29740d08b730276009c32a8197034609ac1328bd717d619e4338868b187e30bc546859f0e62120c2e5921e809b0da40948365034e29740d28aed0276009c32a819724c61cac63587c1187618f431d8bb7009a00c4641436982520d940d28aed004e19541b582f305d630f460083690d9a21d461f4369834a2bb41798c3d05de2edc1b4837d0bfa18f461d873d10ca30fa094c37d0bfa1aec094835d8e7a30fa094c1a714ba04a45eb826b034a2bb40d08b730276167c3ca8c3d0a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x22d45b180d915a122d607180dd14e90cce038833300e518de45a8403191618da651c4d11943056406a4c8b993a322c27e8509193714442878c9a993b06940d180cc993745a48bb879d0719322e2589135222e12d42688cf70b9e18241c681a501992ace4128821100621c41468ab30d8d31c613c80c297430f1c8bc4b4589fa0fac1e74b179d86466475a46378c2e100c638800f0c6e3aa476088238c1e18340048053168a3aca31bc403116a31c4007860f0c1a002402986371906326c64e829b0cbb08b441191988c6f1834307800900a61d7c31a81e903d6081431b820b0dfa1bec28984ff06ae457c53380cd03460c5231ac00f055e197414d8c8b0d922e8400783a5051a18d44008ea7077a1dd232ece891d1e2d147454635801e0a3458b88010cba18d264ecea30c563ad264dce890c563a4a646c1bb249a1f425d0cba1104922963c288a49917224c44a87ab1006243c1468b2e990b08f411b831499073a9c3158ec298e3399c8918c159cd2185c7368b45001a362c1058c1503ce1ff4637c24124212d16210919923b2207c1e091f6960f1d0c37d48b588062d1430b88b5160e31bc7578ebb1d723a3414d8c4298df326c5fdc60b00a622ea45acb07001e183c30688b517f63acc2078e5b0ad62e1c25483d319b1310e007919908422094621823297f722d4583860f0c1a185c2078c6f104a208440191110952129c27283cf0c7207a41578bfb1d1615ac7274c6f801e243c1d28b2f07a60f3c1e684e5088e31247588b851cb131b60ac84e2916b2c1c00788b498c30a6c62f4b5396a60e92621c80318852d162018b07001e318475d86171d72448c7579199104a1f545a24ba7974e1b22630c403160e448c6304c6b8ad64452630c00f0c1e183430b8c611d463a9c2109199103e20c42078e5318c715ac2034c618c2e003c307860d18c23acc760919910424444254856b081e396a630c00f0c2e183c306840f162b2c5414d8c3b0fa6200462fcc4303752c567458b2f1d1e393c58a83bf117d31762eb851e98a720848888c92909b21344878825189b1f545f4484d8c16106c40b855709522134422865d2491312614d800f094e1ddc42287cd103606f432e890e98771eac8898c3a988707b48f5828c98732f1c0dd4b07960e39a4735860f0c1a103c725856b0952212441884070842185c7364b078c16324402988bb160d30161b482d318992c1e7338e6b00a639bc1cb860b0c5630e4738860109c6152430b85290a8215342a58e6d0dfa39cc39c82d30e4e38d42778b071892318c60282eb07ae1c1c5378108987321fc7258c39109e33fc7394c3d909e209461dc4a707760e9261cc803182a362c00b8c37801a1de260ac20b03d20abc1488e6296eb0fa41e64b379cde12fc73548bd87d614141e7476189c6153406646018b4216a420b44038c022cdc0078b7508061d8431688bc96df1de4427888e917b215425b8e811cf212fc73e84b101aa142427e815922d20e323b0c4b71d8e3a0c75584bf1d7a12c406984e50a2203fc723801f17860aec74944038c022cdc3b08b75117a2dbc201862d182930a608b804a982b32546148c151c6d30a673d800f0c2e39fc2109199103e20944188779080a004c2238d211b19100e7418617080530561b185110f962f5e22c846b0962168492844039d6a003c76184212332207c412883116da391c1b187cb088e155c2014b6f96de2f5c31684e5001e183c3068e7b1cfa44d41e7844707a60e9440f8831081e3934600c56b08112f5e7418eb5001e185c6008ec296df296c3168e7b1cfa129c0078845103646645874a5b9d6a3af400784a7108a206c8cc86171d8522f673c862d1d551d865ba8601117a2dbc31684b70c162de40298c951d0239e425f84611cfa1d8420c84b10aee296a5b7c60b16f232847638eab16de12fc2308ebd0ec2142452dc4fd071922f65ba8b370c0222f452d84e50c5a2dbe3058b7900a6328475584610ec210641e483eb0c660e342e8869694b722f45b7862d0c162de40298ca11d8e3aac2308a5b0ec210647618577071a2f5c7654b6f80a6182c3168eab1d7a118420c84150aae106c5b784a4917b182c0298c9511792f5e39c84fd23fe1c9c62e4b758c022dd25bcc05308aa10b420a4b758c5e2d2a5b7c8451036243a5a5c62b1d052cde3008b359cc22cae3168e70910f111c69046018c2e180231ac7ab121d180659591230c0218d444384b716ea2de459a8eb9166e3a9a59ac00f08422cd41168b4b16d7003c5b54b4b80061dd43e687e917ad2cd675284b101aa0564259850b029a1612443c635001e2d2c59a8887182a3ae4753850f17da366400a8c9d001e1de441283a507a60f2425884cb09a21164235838c910f3a8c7588eaf045a143c4434635801e18d492384bf00a23a047548eb31d82396c210822d16e22dae86d81dd043d18d6007863516973a047598c011d8118d659a8b4b182a3a9c747829b16d6390c28d836916de18d455ecabd051930560078c01a332207c41290dd0faa2f5e116821f03a606e25a5cea31d622d2c745488797da36540f991f1110d18067308e691cce39bc7368bd71cd6143c5f68d8b001a47843004bed87de0f3a5ebc60f0c1a12fc5eb800d1b160fbc5c3840f1c952f5e8cc881f10622b0c2238a4d1c6a007c8ec4b799cf22cdc73e4b75896e) (q (ReplayFast.packedGroup 6 0x30540674b2f90422c5c1b78d290526183c306840f0012014c59a800f167a2e8459782d918712e861b185110f9612c45b5c5cf24092cf6306860f0012014c207850f180a2fb425a879d19e52cd67368e691cc6108414788010f5643bc1d08b3d15852c5e69482ac9043185c1498b17001e448c4108ce31a0a33ac21081bd0fa629863d590ef21b24952410d123248e014458b800f05262cd441083cf226a0f4c22383a5103e20c42028409189a10842b58e5890430a4c58b9123248e014459a84e5001e208453083a5233231341e98b871cb12d56690820b03ce07a42b38ba0966b003c7578eb1045a06f43e98b318f56444c596d1a507492c5e7368b371cd62c5c7348421248e01446834b1799222fea119c4c30806185c11949278a220f3a119c233124e12dc25884b30a1e14442ab9123166a2cb42238d21162d2cb60078b2d0c5a3ad47238409003e43e2596c00f1d0239fc73d842119312c5e0078293162e18b46ce8eb51d8607cc0dd87d3163b1eac877916e962f003c25b84b30aae39fc73d8d8d1c6e108400990fa924f08cc8918b1d05262c5c5f68926962f003c2878b310c5a3ad47618b17084208b45b54b1797ee2c5a58ece610c5a39c42878bed1b16005469f4927924e0f3a52dc4e517d908ce923805300a20a4c1198d51001e296c1e79135088e352c493c3d3001e2c741d28039104a1f540de892716aa07cc2108d9894b70a4c52d84b71786146c2818515182a45a406781a3198d296e2728b1d189a2cb428d8a5b0c5a39fc2108e7a965b003c6418b2c9aa339847368d8b1cd2003400a8bc98842464a119cbed07de34842238bc9001e08cc6a5cce319d606f43e990ef1586341675984bf1d5d08ce00784e5046607b4025810b14c22cb46268c83894e211442787cd0ef206f400f89268467003c272823303761f4c88984a7189b3ae42108eae979339ac7258b871cd12c76007890f163a20946268e7e97872f0c3168c82965f1f4487e87d30f56003c4878b17165a2f245974ce78bf216a43d44cc782b20e32662c281050e01ca530c00f121e208641288210faa44440de84a714c1296e52d8c8399ce3af25eac419082a17342d1858297873a0425f8e7c975701bc5d58074909b0cb411f4823855a18d619780ce8987100c4268617104618d425b84b30aae491c02984c31cce3a9c751800f045a108458684068987491c6948053104618d425b84b1096617342ab8293198e003c26182ad065e033c6828ab115ee320a261c8230c6a12dc2598557248e01440298cc71a5212c42e684e50c1a082c66281e9055e0ab41be832f065a0c9406780ff098603c41c68805001e2f0c7218b2d045a2f52663ce691cda331c210820b080e079c670c83704823382621c22d21c1305617f854722bd18d630b863496bf068c0d3806e962b050409246358526448c6219123052618d47378ec1162a3aca31ad123052630540078d4b1d1e18d40f4910303da2d7a6a5c00f0c6a08b43f24d3f9cd239b46c58421001a43da65ec32f065a32f41bd832f065a030c03748238c2e208c6718d3f166d350e01087749a7f003c1498af69047185c4114d27864a0ab2411d1230526208c621ce671d463a9c58ac00f0cb9208e89182930c1e1834693840f10463a3475c8c431d5d208e0078d3f162a208a69fceb11d1e31ac72c4b15801e2c52693c60f0c1a39ac7348e6d0842103c683ce4b17d315ac8ad4b0f8ad2352a44acc93001a0f5c66c41c5838a324a426c403109a225425b8be9161e399c73c8ea31a0e185c7534d07801e12cc2ab82930842101c41688370f9a349c0dd4b0f8c5e2c3a659c7270e412c3e5f484b71cc239ec6598b0e99bb05640674cb3801e108425985570c563a0c5588e37004243ea64cc2931d0a1c9c64ac22d10d706f4332886b0f9d2fa625b84b109661734305857317d239e464c862d19663aaa5f4c4b7096212cc2e685730c5e182c64a862b19663a0a44ac40317d2399c75482930c2e3ab400788951d4d2fa630b8403052648e43178b319cfe3a040078e85112b1c9c3648c4d112921364268cdd166218bc73e4b31897e2cc2426c6170806213491e8d07001e0a4c5f48e791d4e3a8c8cc8421104a08cc693c1d90ef12136201923d1a0e0a4c5f4884d1d51349688584a697d30a4c5f44d0987ae00e261dc62f1d5521360078be9109a3a9a5f4c00f0c5e30ec73f87d317d1341e73e88558c5e3a9231bc62f1ccd100e20188550c6d326e0ac807490ab185c42a4bcfa31a0a3a42ac855096e2f3c25884b301aa034c2a385cd1936328c0ab85470b9a0e346628d05195603c40f481eb040a095c18a4d058a8e14943af915e998f399c7368e691b16108420383d721d629ca5e7cb372246331c25b80d519c621fc307860d001201840318ceb179e3aec7598e5b0ad6340e2109162979f12fc14d8eaf08422f3a675c22d19c5339e25f8ec699c73ae425f8ec099bb3aa425f8ea499af0b3c669c25703d5333e11687e5055e2bba663ce8d097e3a42662c20b01820fe40244cc186ae1bea65ec075092e01ba65bc347062929e62168a78996713fc5bc838c976307ac5d881e69917082c0f44bfd87d2011a5b1c34716c50fb61f683ce978700845e14ac7883236145634b63869207aa5aec20703d12b461aa869e95972ff45ae80db159529d62e9818e916b) (ReplayFast.packedGroup 6 0x2b3c424816302ca1ebc86e914b024a0884461831f228e2a0a992c21502954c8e2b690a6a64308ec015531f8506030a92dd25b10894c76120931b8e86241a98cc0151b1d4c5e3568646a62b305439153138dd61c8a988cbbf02e14c3e5b38800a61b0bdc16b4d25801a376a623c4f1097e3494623530b8ee243f48a95309857e13c43cc43ed8a0a0fb2555ce2115563ada668c6ad19a14c1e67f9305a22605c2942c00f097e4a1443a510d848219a25c7c56b112e2e3c8865299803e4a625b3c00d16cd4c0e3ba81708f6f1edc41f8452a5b31ecc889877525b2004c7175301803e006473f4c69897e31a297fc41b183905c640087e902e14bf62b692598026466c3b883d10f5e43f492c52338606457a634cc6924654bee25f8874a5f315a45c9c77907a220dc5c952f7803e0f42596c4bf16594bd62b49124a53f0a6c94f52f38c821bfa978c4bf14d14bbe111927d83b60a4266cd27d19b14bb600d9126a5d700446f74b538ada2d4a66cc4bf19b2474a535c2ab25a90c3e1ba85fd06fa0c3c53552e98ad640aa973c64f204931a62b4844718d14b9613f884ca5c707cc6e5414382861c12970d1530032463296fd0bd0c5a408a5abc825106e2d5a952c2bf25494b7615d82bf20614b6e14990e4a5b315b469180e181c2049a96bc46322694b5626f92b8a59300640b092c90ee14b4e1168aeea287450c65652d1803e4a5a94ec22d22fe1fa494e8aeea59f0a4c95c5253803205849298770a59b194c813486b852621aa965c46f16c2334431f83cca5931e7c07552c78e161bea962c2af160d4b0e2b49162a58313c41e84b5b89e234948a9459b96b6166a95fc80302e14ad623092b48f0b452c0bc878511954af60aa87a8a577111c52652b98e161b6295bd1b119fd4ad65ea9134a5671c2c37c52138d1a191a36ac56f080d0d7638581cd0db20d7436a4bef803e2f222cdcbef242607fc2cd81e9039609d41a78d29062946a63168ffc8d0b348434291a8a56311bc69052af9122454a956c4631a4132068d08201039632040e452ab824e037c14852a98026007c6f24cd188de09646688c1296af2b0c2108b569177194c45d52a78ca61852619c42118654a9676f82bb1ec54a8e39282930db502ae0559162a48f187492352a18a362b92721c01b1c854a7e25f8c6a96bb15ac5a084e5226a111c44b8b992249029e14d80a710e90b1e1638b5ca24f449c895529d83be1dd294dc01b0ef14a6615d8bba8247050409152978576463a94ac2490f194a4e2878c32a52312dc1d24b57888e2d5a947c56f16e52c5e21d8b16a51b4a0c736528b84924a26116821ea1d72b0c8759198a50f185c7af52858faa200c630525b83da496a937d26f1d213b0630b86191d814a0e2108a60a4ab106c92a52698c2e49a2236c4612269116e236845b07194a062369134a4ff00643ba527d87a62e1a93dc01f249149e6120869a983b101c60e8126a217442c1484ae188362b82591cb23074d2d0e1128b42972f15ac4278837172d49de1c692758a2a49ce2359134a4e30584093526f8c3e3a3a936c4bf2491034614981410946034407f80e6a4d70aec80d52698c3242c2584c22d1611390e3ba8e42a1ef007c87b5265884232ea931caab1d15498605b807096ab2d545f6525f803232b292ec7f50f792aae572846f04b2304c5b08aab00820f3292cc12701c60a42929c7b1024d2d3e6318b87105a0f4c5a75251869e0972926c161231115662ac83a68567003415948b98bce22e2924c77910eb213c4128b2c8ab321d425442b382c200643ba876d154620043d78291051e049c15985590ed5491e30c8fda95fb2bf41bb524380321de291ec3eb2473140c1e74cd58a060fb245cccd508c622e2876c56b21d948d630b905ca45b0a1c1428048a44710848ac4d838896341c6c1522189de0d9a90fc88f077e10226bec61b1af9306e1208c1aa42313bc44747ff8ffe440a905c44b0f193fbe30b8fee8fe71fcc12652078c3a18647a751ff809a29bc08351f18c2e47c2570cdc515c239627f7c61d1fdd47de5ca804ca3e3186481a4fef8c323fba865c6172195478625f88829e73185c30c8f38a3b7185c7c950c18c2e186486051598ad645648e9c4bf24ad472630c8f94a30347243119180a3933d143108f4ca36f082c5b0509582c242528d6c6170c3241b28d2c5dd0321462e30b86191f3d432e30c90caa30318a47be5179897e324a8bbc3c3077a33b28a1c87507a12bc657881f70fbe2232899c24117c5442e09387b3100143fe1578c12a1f308b481650d98c5e3eaa84ac4f701d53b0e3178fb29cdf008c00b8de690d71c94435417182e2088a736c22d0fa61fa4584cb0921e9390e3f48bdc9b0309040c64d7d8c32185c84a4d6d803a1dd26b2c2bb05213556277802107a1354688187ff22fd352e05b80449a7f02dc0374d07803a1de2682c20b189933ae1058ce383d2478c0f34cc781fe03a264cc01707ae46b2624c4bf18912d4e25f8b529907011c02283d303da226a629c4ef07a1313616981e8987332cc1478c15900622c2602c02109de2dba5fdcc53074920be2b5882e978715ac8974ba189de2e1259ec27906292cbe12c90e690430d540c844c388d2483a201c5ed0bee147a119c403098608cc30b8820962f110c1c6482190422c5c1978b2f096e12c42888b55166b))) (q (ReplayFast.packedGroup 6 0x219e0078cd88c73003c29f4631a5a240f229fc56b25a249649178dea81c3058c2b586dd0c7218c40e780e1001a4d7c0b29247160e31ba0b2c56b097e474c8ac8d6f26ba29948c4884507361d5c35f87990332059406c853f10ce3432070c6310ad62cdc92380e11ae212dc95c8b6905563f7a6b8c71f105e004c9af4b378ad62cda318c56b0c6200346b88619160e2d4e30c8b531fbd35c66b5924718dd35ae25f922323a6213c401829101ae0aec935902126f23eba637c00d1fb642e470982150392052c1129341216118c62b5863126662cde25f91d3105e212442787af10064aaa31cc1630ad6003c31c929f01c2186459b84b725720a4c5b49259051e385c3fe820b18de079a5b4c61926d52cde2b584a926562d0255ec4e510022af2555c29b18d5038685c92591c26082c0f482af0f320a4440087b301c21dd231cc00f0c664ccc318c6190ad618c425b92b905264a649b590208c631c7c3184633801e12fc9788631905e007c810460b802649222acc24915d1118e8b49276814f12fc05342e3a5a2409a159c84f104a1562118c29301a908be2ea870082c71b740b182b30c3a186430b8463214e35c46ba8fe7218e430c007829b097e18c43e98801037a06ec5b4828d046208bc171886705722042231c6170c3218743058aab08c234842319135079a18e431981e90dee1a5a555d0b91fbe354485a4a6b8aae35da159c1630566429c6b98391166e431c6b592d1205606ac52b923d22d249d4861838d155621d425b92b914d60a4c57b8fe69557490c3bc8013155535ae007800d1fce38846b4c2ab1ac7085457c4b37897e18c44008d6520560a4488182af23ce3f9a318d113094e13945f68b671c410ace08f84a10726194c1598a95035200140d592b5058b3f7c96b90208567194c15984611a420b14231c463097e0e9a231c4a1023e194c23188b30c62213a459c4610952129c2ab84e5227235da318c80305220aec7428def001a490a1d3d03d1c5e003496842b3a17212fc15990211ac60e9c6408fde874f42e425f800f0536440c3fc87cd10d235440dd86c7216a07b4381826a85670aec6b18653052220045bc80530f56444c2548557082e35dc20d843508ca0e841d3890f071a0f4c0068fdf0e1e192410a8e1682c7035c159861d0c32058c9b9863116aa4c1c3af923d22d249d425b84bf22be35a466e838c82c7185c30c861d0c16058c23088b3079a44d431c84e523d5058e2b686dd02c64dec9b88cff057612fc93492d3248d0ace2b682b3166e2c1e6b5871f8e1615b467f8a651092213c14988ab1006329c1488725055e2c1c38f4d6b896e4daa6acc16112b92cde08f84a103c215b42cb8b09247a45a493a9307097e35a46b5838d02b235fc640831321ba22ac7f18b3322fe240c3904b09961212fc81382bb0f320a44272880117da2d9c70e4b098ada33fc926884f10060a4415d90271cf611bc5728d21079a13946f283d3001a3562318c631097e409c96b8fe28c6333fc318884f08de2b9440183cd09ca0a441e98ced05763ec22cbd0a326e612fc67f8a65109e0a4c401829115f20aec1009016856715b408f80d709420e4c32982b30c2a001495a83930ca6185418989e70e164dac26d85a12456160c2e886f88567194c2cb82c508c23484250811f0ca6118c45981ad161212fc59b82bb1d020acc6f54b3788c2471c3cc4b0999fe4934427911110060a4415d8d8d001a004c3b848b39a42128408f84630ada18c459b816121d2049c27287af26c61ff46b2463199fe4934427880305220aec73092f11d01165e2b686dd26ee058c2c382010b2e12fc98a8e128b2f29941498af882c7073c2b6937d097e3f6c0b187d30fd220044578631051e1c844598b090b2d4df667f924d109e200c14882af1826399c9788ea8a6ef0e4c9b79376a6f7035c424884f1156200c14882bb24d632cc80e537994ca0a4c2f25377a6e20aec1488801222633fc25f8fdb25af003c968446380ae118c5ea92d6a6eb00346ee53739faa4bc48514b37897e128459b800f26cd4dc67d792f120394dbe0298a8ea6db058415d910aa49b15b492652cf8ee243f4967536ba5724cdc1498725051e4da660a8720a6cf15b492c8d9aa6cb06ac531c39314c54d8e25f901d17da4c546f553619d0a118c810535f9fbe161c70b535d8ada33fc42788030522038c8c451eba3d61e6245cc05711714d6e2768ceca6b3006c71e4ced801e33b2681c22d1a050c2610c8308a6af0084985535580264c2a9a9c7751cd94d4686e90fd16014d3e1e08778a69b18bc7ad534b8a821bf29a4c2cf04aa07aa9a3cfb70bca40d29a2cfb923a237b29a1c22d268315a4681533f855608040e5533d8c5641d2967d2d126160a3c81e92cf207d2d4e15591d11c2d0ef6007856d1092213c3d790dd11561de409282210e420ef4116875716a6240a99dc3ab1a454ce62b68d54a4bb062404e431f84b219a20b1c56d222612a425e8d230f66049c092816102c6038c5748aef04c20c7c126925d15054c5600692588ddf1bbc374931505214cde38586d2a66b3c9c999d2d120394cc63169056a4d749ac79252a3a1fa22b4951828ea65f038c69152a3a5461c825cecfdd173a0afc3cc4d4d857e3532989d31305214cb6356867aa657212442787af01c21de2994c65315294c9e2b68d2321d2) (q (ReplayFast.packedGroup 6 0x376a068c1c5001a003c07380d109de0b8c0b183a7077b08040f491e323410e9e5a08dd285c7039c1c981ab12d9071607380d101ae4d5c60282e3038a220c6a184b7097e20048628291051e1864157829319161b6438a871322be034a171c0d105c618646a18883100212dc95c8293051d0b8e0e280d1180a0084277888307a212fc2b690c6838b039c0d580d10726071430e858723c24ca496c91ba838b0e4c07381ab01a2058c994802109de07148f0933b1fe907168f0802109de07141eb82e3074e341c92f83d11052106c2ab83c5088e104a171c2e32672194466790d2874f4d9c76442e3804213bc02b9142838b38bc1de8d2282c733ac073c0d10c5e039c0b181c50c3a003431791f5042a18ac6f641c5801e03fe3158fb881cf03440b1800d0c5e039c07f861d038a0b6610a91f4838b37948d892108247089489440ff8c5e003c2778fb124222e0c4248b851f6a4374223910d0445039e06881630726039c07f81a9265103fe30c862f001e0084277805301fe12dc1ce92b905260a3c3fd8801104e444c1e284ab088e29aa07fc6190e3e3eea073c0d102c618bc006800f01ce37ac6e6863322f1039e06881630c5e1b7427780e70c3a08540e58293038a12fc25e93272079039e007802109de3edc8bc8053108e212442791ab0f5e4374401828f01ce057c0b08e61016e0b62073c0e701fe048a16cd1970135048e14981230199058e06881630c321aec01084ef11060f4425b856d259d059614980ff01a5058e0688c0502c647841714163910612fc277802107a2155c44184b70ee21e7c07092d11d02058455180e7028203fc06740e18726015c00486131029034606b84a101c2058c0d580d1001e00340b283910012313c16c80530c610b666ed8c87058b1874640416581a20034007816301c2059416286190a7e4cfc6e842c5874e161c1628fda82cb3f742c38e1481a3058c07080d709420594068860b0c32165c16c93550c6313c415f879916ba388216cc4a101ae18642cb84f1057e1e64964936505b1182e068816302ca2d54305936526aa0b145ae8e1c8c1713c415f92c926aa0b146cd42d9a6aa367a068c16302ca038406b84a105b218640688597160e18c22cbcd2117da0fbc10585d50c92151429040d181c2058c0b28a0d26ca03442cb42d982ca0b64068c01902c2490c3ba877110ea20043cf84b724a62a8c068828e85b305940b180e101ae182c58480130c62161c16c8e71250a3b1a584cb5d0ef24bec8624b0796ba49642b690c88c632d7470f42d99a420fbc10581e7191602541a78d2f05b1182e070816302ca28349b28ec71b3a12fc30545979d964bf46ce453f8c32035c10581e719160d3c16c8d290e2a1b6425b8b5a82cb059427882bf0f32058c98580131c2e082c01d81e6874f384c162c4bf16b505960b180e102ca42942b5925905890596070816302ca1dd44008291055e322c70a92590ada42ea162cceb1c29059600c93651d55058e07080d705b60594162800f001a058c1d384f1057e1e643168b370b2e3eea1d3c00d001e186406b82db074e4d141558fb8874f0aec1d3811f09420c4c0f08c0b0ada10362b590c8874f0aec0078619023e035c25086310a7e12dc1cf839d03520e9c02982ab08c2194c06981cb17aa0f24181811c82c7058c27882bf0f322d4a162c0e1081a2c1c58482c509e20afc9648d4d0ad639ec98592b125512cde08f84a106260784815856b18152c2616284f1057e4b243cc93611a424c2c0098dee960f4b4458390290ad649649178dec960f2c1c2b6903e960f494c92c8e83255a37b2459d0e317351036070840d09e20afc3cc92d1204118ce30e91b08c630aec1488801222622ca29fcd0b00a622ea0b1d01f1fba385415d861d02c51036968901e874f0e4469083ef081a303a162c01f2615059607081650a7e003c00682c5097e0e9c31986310c3a2d6c8648867a362474a319c00f001a0e9c1c8936f0c632d6c7fb43a78ada493467f8d4d109e200c14882bb1d063ee48e58dec858b14fc007816501c2219c162863109e20afc3cc8a0d074d18c67f985978352014c8b8453f82ca0e4407085970a7e12fc66c86310352187430a865316124b44815463196b64b447dc459781c214fc9788c4725a240fa29fc0e10a7e13c415f87990c6114fe968903a858b431498490c682cb0594070853f058a18cc6b5416581c20594007859682cb03840b285978b2e2af60d4861d0c730e4c953459781ae2e747ef453fa16e4c2485c42c58b2e429a0b2c1ad01ae0b14978933482c708540e4822515dd03860b180e116ba03840b186390a7e00340b288670c322c1c55e8b070c3215ac44784a909ca12dc5f692b90556377255ec849109e437441888030ad62af2583c6190ad62c1a0b2c16301c214fc31c856b0dba488c8e98849109e4374418880302ca2af4580c61d0c2e3fc255ec00d0812111c6908b011bb905968e9884f100635940b2486790ce40f415d8b8e90cf15ac433839f18c620cc3d890fd2222049c997829090cf4d745328be90f320a4c21082bb268d14fe31c856b19b214fc30c8b37096e4ae45b4829325320aac7dd46398ad6003c43386390c321c2c59b84b725722da4149929918de37bc0098b67157a2dba637cbed07de1394324925b111d2cde30c871f105e007c009922f1bdd) (ReplayFast.packedGroup 6 0x9c3a245fb804e196a14fc027053d17d601385fa871b009c1c64315804e0c522f3c4bf164515f625f915a8707009c5eb913486fb1d5419f881086eb106c460435f8ef220dc65784088623112c20241a785262eb20d2c241002644b20d1c569080d068646c81d111a903ee2878c16804f069c0d18a9f004d0196356867c805b1e345cc92c8804f00b402988891a12009a016c889034e068c0138065163e0d7a013c66b0c0e0c440138c97009e22240d381a11a65009e01680fb1a8201e4013857d19f5009e0138019005a222420d90fb1a7900b607d8d41034a325c0168cc90afa181a0d2c6070bce34e49b28cf0805b222420d802702c200b460e8d3c805b222421b8d4501f6350401381a70342068c1be85fd034a033c26b8d490e820dd463a802d14aa1c9c6a7437581f635040d281a3019e135c64e805316be069c579804481f7181c01381a103460e4c02980fb06ea325c09c8cc902c2256c00443758726009c30185f5070606841ba81a50bce34e440590de81f70e4c444840b0d4e03ec39690df192d1cb6029888908161a9c21b8393004e069c0d0837d06ea34ec3968c75005a103c664830b02c2294207dc8890816354c07d8c969aa72224205802700320f4427284ef226a34e269bc293179d34661ca88069a2b15bc9294cbf80ae32fa444c8890c0d32be044912c85671de41594c7b888e44ba03bc22500ed2a7627083b29113069c0d18a9c804f222401381a7034631ec54f8cae807307b41e980388afb06840d1857c9a1301945af457d8afa016409c4a9f953e181a67dc0271992325c9298cae99e318bc68a4c91801e06ea641c6210d0131ee0d381a316be01940384027804e0c440d081a3034a033c25680f6955b10bc5564c27897e34225a8d103001646321d8c3e315e90c3e1f183b0804f0c3c0d081a306fa0dd4013830d00b204da187c5f5061d2d361f18368916710041e8489b8836458a444c5f50bfa496418846778352453a335c5570621181e303835e804f17d41be85fd06ea0c342bf80268c0f01440d081a306fa0dd45a843879112087a1afc5f50bfa161418841bf802a22ca032c1bf00ca08ec1af8a8e837f01940df841b06fa0e1c11f84370cee19c444d41bf872e089420d85f50c0e17f41ff8445047619ac33b867100ca06fc1508b4d19f631ec6488473089649e46134c7b834e068463d4b4d8542069c0d08c83169a31ee12c809a969b181c1cb860307fa0ffc2fa84730d36191c007917c8623180c2fa81a106fa181c1ba802702a20c42150c1ab22e106fe2fe8607072e0ffc22286710cee19ac11d822508360dd40df81690d36111c5a68cf1054232425a6c383070e31ec10d800f080a20b440d91fd074506fe03281a70342027420d8065044a111c0df8b4c9a0344645ee4c7b844a320a44dc2251a02320c6808d19035645c463d83970c06181c1fe8d5307ae226c0f686469907069c0d28c829a3331ec6808383070e086c68c91fd1a6d4a9e08784db019d1fbe88990ef0fdd35ee94f8ba31af60e3294fc4d909ba0e3263fc19703d60d5418a4b8d98fe2e340e652778aae29fa8bac54f22e949ae2a584b098e71cec63991390e7d497e2a3854d09611a4630e8690a4b715042d5838ca4b301440298584a4ab0d4407c818ea49b0cc439e524981f20642923c6fd0ea148569088f852646427a908d1eb215e15bc7c351eb8ad615a47c743dd876e0f728f0c3b708a5472e90a8746a38f09dc02251a583560b52485c9091216002259ec34f1679254e4a889530011468631481c8929f25344a78008a32f0e6485b5179835e3b1a8a1c351261944e626784b29937014c5af838d14f2326a65bc2f5196d44368c691069597095c6524685872218740d486850c2922d645a8acaa1c716842e8838ca1a7395c757856f1d7d42de85b90c7a18e15ac2b6908aa18f424c2b79082a16f3e0c7bd85691ef13b1e5c48f531e9615a47a44b89971215bc2b68fe09aeb35d48198f5d0ade408a6bacd750ada15a47ad4d75a5d23d92563c601158d35ce2d1840b0b0935c67a687271e9d35ae17f80f49a9b148c2908543079934d604d91a5013d34be2ee8093031d1fde3fb88ca9a1b0d3c13d83149a17185c3568ca78cfe19ec19a85ab0e792b1e2a08ac6990f16842a085cd0719320624883cc96d32da40a24c6f892a190a631c60f091a311e247864297532ea436c4c0f82b216d208ac113022a302e3248c078c860a145d94ba186a20b5a5cec313171f0c345c1c34b02712de60028c0296d30ecc5f084b296cf183c17e83010c912d6e0a283af0a82301a5a9c60f1a6926a63a586fa934b04dc2e9813c92ff10c41d74659934a25fc32c89a8966f06ac0044b098ada494a583cabd160d25b61c9896c960f18bc968800d001e0aec06888bb1e8e37440a68aef15d208941248b1f016e399a45dc05308c30e4c23088bb0d4e0022159c4bf05652abe1128e4294d705345d54a0d955e05da404c33d10111f062e187c088c748f4231455f8eb6157a481c7571205220e30c8ca6904f186499b48158356477209dc47b027509ae30b826a8e631944398471f8ca62de2319c62d1fb918c60a681368c170bfc156416581d2059414645978af6106229fc39121bd12ae193830a88270f4c92a43a78ef60882171c141046107162258ba082c718ac7f240e78c56)))) (q (q (ReplayFast.packedGroup 6 0x131e3ff84c690e70c9c09e4029816a00a406a88538b42184c00286010ffe06ac26f84d1205e409c2b5893f120628f23ffc0b50356001430987ff20020a6c06a84d1096e18048168c6b20491ffe05a860f0c261ffc340822510a603540d585f90bda001430986011ffa2b1c2688ff91ffe474c432d13d1091214e11283228053131c0144805816a03523ffc0b50f7b16a406a44c7816a06ac00284c71ebe400443f83230b522192263c0b50bf217dc2f6860f03560014309875d00ea19ec112823d05020c8c7aa887f019a2b1c2d08ff9027204f41a58221062a437408681171de6466c6ef43238ffe0882014c5f70bda183c002861306461d7403a8225047a00a4662867a805302d42fc85ed0356001406680d509be2b1c25b85a120223d8409c813d001e0d2c11083150fd2045c3d587751bd600a41d24323816a06ac81a84df01a907564bd8605124902d60ac83230b4616d426389f1016a056419185a30b6a24b205ac00502b20c8c2d185b5027a1ef440281d50d7602d42fc85f70bda06a448189e7193608b476347bd8646168c0ac80b50f7916d600285b48f7b00144c285b5864a2e72191c1590b6907560ac81d503520c8c06782ff055a0c942da85a313cd16d605a8c9c8b17168c03a41d583aa184c26380b50c1e01920eac00503520c8c06782ff055a0c942ab813d0b6a24b44f182ff03520ab419284c713e217dc17f871903520ab41928557064612cc1bd836f016a17b40d58005130a162c090894f0322064c08580ed043627044b480e11d8e35d40d881d103aa44b22c5c1a90f7a1c6c6b889f30b161bc439389e509463e6240cc62f242916d60d48323019e0bfc15685b50646131c192877e8f7b06a47d1822d1ea51dfe4f889ef0d7a278a2dac1a90646033c17f82ad064a155c26385b506de17dc2f68753000a155c09e84b3019e1e0449680050242253c0c880ef01da1dfa3c0cf951f3615a47d3477f93e227bc4f189e51382128c17388728b1708b47cf452182720d2c09e44c78b5e02d42d98c9c886b010c5d940b5886a02d42d785b30e6632ba21ac3230352464417f8cdc816b0c8c2638557181e17dc2f681a9016a1d7442640b590320cb4307837304fe09f421a80b50c8d10d618688da816b0c8c19684c71032148413a827d086a097c1b9819b0b62155c25980050b162a143de8781061a27ac09e848919e202d22c5c3230aae12cc35d85f70bda162c5118a430eb612243bf8a2f10760f1c1c2851c9077184c34d45218bee17b43ae85b1103225044a18757064624e40d4860f0da60c0406784c70aae12cc35d85f70bda162c0d58005109a01ac21a837304ea09f44678929124a067c244877f12760e1416b8521125603bc0e88139196d20660d482810ce22132263c819098e16c42d1893e898f0c8c30786d30d76162c3098159195e24e449a86550cf618ec263893090330c8c30786d30d76162c3098141152e28f451185a3141232bc32a867b0c7627f4263c53307322064263885310752a5e0a0832d0bda00140d48903150a19543de884d0f0232bc1b9827f04ea0a042d188e9134228dc54b830d00f201fc09e819312b51dfe2dc84a30a561dfc42f4cb7900a06ac6ba432389be0c8a3ddc025020d0c8e0d480c90b4233a42d685ab0b52184c00286010c1e32dc340832d23222bcc1b882df06020bd466487bb06462276186890a8f770c344f743238a7a0c8c18689f0864717b42c5800506462a1444e87bb0f4a041406b830d027a064467889cf01b2256a678c1ab03523b1c6ba8ce583e625a2664c30d125932de2d685a9195f00140d4807125ca01d264ec00500e9325e1788706816709cc0594c8789aa009a642ca9b0d3d320689a91170b9e0e3202ec10b00ba011263fc10b00c2033263ac17b01ed307609c832906192ff61b187cb0a2222f42e78581222e15d41c64be185a6146c37fd135079e07ac0f486410d2a1bfa5ebc10b01ed081e101820706292e6670d8dd31c3a35446fa4b8d89162dae1f883ae8c1317541d7848b162d16062588b6b09690fa62698026811702940af84470bba024c2488d2f18ee064c900836f06e20dcc1a8834b01861fb408584e507d2017402d8053019a033c2c08473052612dc56385110a360f1c0f5804b03da1a44483808b0c122da67ad862d1f2d18263048f5f0c5a3e82304c609108f3d5c3168f808c134994423408b81164b7c3048847908e3fac3168fb2908f003c87584a7a19a18b4816408b970a129c42388450f161f340458c910c11022e7348fb10492022a304d0b717d6462467243e98922030c3048391151e0fa2304c4910186042c06b84730ca60e4c5b48009151e222406780d30c120ab42a286bb12161e0c4f743e982160fa40ac80cd019e137c1564b6994aa105c03480ce87d3042c282838d07d232045fe4839819a033c14984b710712d7e2258be6804f009c2584b5b8f9614441c14027804e2da259ec02716792c5e0138b5a958f009c94f4a9f804e496a53cc0271a1929c60138d7a94ab009c56348c1804e438a444c027190d20460138cb69017009c5c6476f804e31fa231c02708c51d760138b16858b009c162445b804e116a3a9c02714f11d160138c84846b009c11a472d804e29c2353c0271a3919ae0138be08cb7009c3b7402f804e00ba303c0270eb9180e01387528bfb) (q (ReplayFast.packedGroup 6 0x1c443a8822e90bf184c358869a86ef377c6f5829b1b9908be30986b10d2d02c638a83050e2243ac11780b1060a08bc4b787110e2a43ac1bb830711ee0674180896505f6259c01480050c2606a416f8381071a16dc6d6863b12ee1d6c23d913d01f225c467d85311a9e041c37687a10f4a25f43e1885f0ba2177c20c8973128a3ea42ae833d02e944f63098db18bae1a5a6d6c5b711ee259c025896b1b5a14ec2eb85d9021225f44a28db10f420cfc06c92090f8601e40bc422fa1d60c0418289650e2a183c17d830721c608ba875c37706020c144b2871505f60c1c2a2854f009636b2871c48d2137123c3234fa99e5a3bac14d8f089e7b127434b4db191a601144b788f712ce001407a8945013a03640408d869b5b23dc0d480f919f635266d18da7053636c21bbc71106ed1e5e309869686ef0c1418388f706ee352438b8715016311d430986b10d3625dc5a98b1b093601e446982731a2e222c3cb80b086ef1c5c180830512ca0c1c47b82fb12ce1c5401481ab03520e34117871106ee44d407c897119f6353c376897d0ba212d465b82bd1af73c1c2768f0a86ef1c5c38a8305060e0bec1808965045e00a41c685b711ee259c30985d90bae17344a2897d12e6036419e837712d635c631d869686ef1d544a2896f004a067430783d30a7600cc23c864711a62ad403c81790f8e1f0c3e488430eca23241bb855b08a108be014838d053e08bc47b8967005206a41c6829f0bba17544be80f519e225c46a9c6ed1a9f3c44777829b1e793526248848d11a63516019896a9a830afc15d8dec9a7b00d44864d3b806200dc46f4d399b6a36b44948da09a672c6c34d4d2f92860e3268ec3b7242934364b38037138534262ec851c99f7259c06e897099e333c44e580d912ad33c606d80dd1295337604a8b1a999306a44b389a122f2273a662c5d50bae1a7a65bcef71e0213b477d4a9791ee074447e49a19306019c495494183564c32176c6c105da1c1201dc03b08e218bc01d85dd0baa25044d08a9701fa0f9c1e78f28952f06ac16d80f713020be416b83471329250601d89410c5e2684650846b20ad2686124846b1d552506238803b996e25042ef89a10576184c01d869e934326844a08189152e44d44bd4941952e44d44d08005014626044a080051342028c1208ca1196f2a5c607d13519392a5e4d080050b9a17640518241152e32846378005027e303a650c2bb15d12a5e00289a10bb22a5c051494192823ca264ec62f20ad326e31790ac952f17642e6800518de04fc54b8f3f1f521434868856b13cd31be00283130692307254bc5d90b9a001409f89291dbe14344f385691f3926860d580050c2618bc4d085cd0bb2175c54b869704f6494412e8349027e31bc64d89291f1a145c76f4c9ba176145c79f4c6f800a04fc5ce8c0fa0ea24a47b94b9d8576270254bc9a10bae28f6309869e934318bc30991351d56092451e869f0ba242ec25a89a10ad242b251ec62f226a3aac82b81ab000a184c51e82db1e520aec54b85d10ba61a5c4a5827b02c209747c683490c612a5e25a89cf215a15a485d4a3d8356184c51e85df0316291e527869687d70fac1c64a43899612c251ec1ab0c2603dc4c080fd0d3e0be41a982d69447272c1db89c2941309dc12e49bf8a92150c258498f88b20e324c0c1ab01ee47ec07e43e783563c041f3897b8c5e3ca24a0c1ab0c5e3c0249fc4b10b9a12ca1f3c93f0052250479a894307ce0e324a1c509226a173c25a494183563c044a0801507de36ca4a0c93f00520f8c1f783e71e3a36cc1c6800d08d61de489a8b970bb217345bc8ede927f06ac780862f07d63ca249dc033006226c432089648f23003c3c881bc9273122c0394935892201c2498ca4714461b044df4853800a279c090894e903f183c2498c6e8f7b183c2a88303180d16b613e8bb28b5749540c940b586560c32014c00510a616a42d68029016a01d2014c85309a200a20f7c59106b2144c0c840b590a616b42d081ee8053184c00288530c0216b42d0802913ce00140d4813d1d8d00a605a8005035200a432a85ab045a260442985a90b5a01c413f89308b5702d43de8853126a00a432a8005035212dc2d6807500e209fc11f8327103e137c00285ad0b4204f42d5829b09ba426c4948f7e926b00a42d5829b0bf217b40d580050c26214c30084df126a2b1c8434935801e4a748134853816a32822d5c0b510a616ac2d980d48f7b16c43de4931847e0c9c4d749298ade279a429c0b51942214c2d085ad0b52184c0028601005217e42f684df158e13444948727141228f4498905b045a15b44c78f6b03de04f2498c4210ad24112494d04920be419c210856914092496007919890a700a430980050c0212dc2fc85ed158e418c826881f845a003c8cc913d103d20163f487b3024900a60ac80b5019a00a405a80d50b5219be181800500ea01c413e803d1765131e3078642805302d401485ab01a907c619a81a90cde0a0411f4029805220142d085a9193a07be19381d3800a2e72014c805005225a405a89af0b5216840f781f1098e001409e86130c0217b44f8892d13ce240c14d81d31ed63dd426885691ed9074e49680050242253c0c9885303a62652429c005012201c23ffc47708021142263c33913e221bc49641d587de0da2014c0b501aa00a4263885303a9) (ReplayFast.packedGroup 6 0xb3c11a485990b22312556c03505961bf254cc2d3031a480407e42cd994a0b341aa80f4811f042c25a8bd7011e174c2d54a978fa63242411c82301a52a0e09c87f1027929ee2ab8b2294ab0dec1c082ac948b02e403849d78aea33a24e2c41b2495270e4e18f2f0a2242924e1c50f0a263c824ddc0bb01390e0e1c184b4935744d488b829e934312d452a84b2932f09e464447db86b21f6a4c8c0ed032925de01f811c8e5f11e439747f7a2961fdc12649738606086a4a9c47b226d252619e85c902f124ee1ab87509243186c8878d67060a304460b47338c9e1ccc99649158a860e32489c32b06291d861ca838f0ec20352480c395072623f62e8857e8167345c54c80b291f717742ea80f691e3135c25845338a660e6453b43f387e62bd23c9c70f071915c62b8879291af4a041fe48b58a2212ba29ac6cb0e310bb629a82ec913b128c2dc8728911b0c1c2a9915e8fe30d2c0ca47df81da1f6e2ef81908fb316a43dfc49307191e9e2a983070e311cbe2e091e081671224059448781b6041a175c48705d648fa38bc50b09691c56192834906291aa687e9111115a0a3c25486c30e41196e3568a5886fb45a45a28d2e86ef2a44310872f0bf62ab218dc6530862196a0d0c617262d02c639182230e8609045544035860a0c0417d83070e2a02c401a81a10be217bc2e785dd0bb6175440484b506360df44828d0d0c760dda1bec70106fa33c447980e312310df60d4837d0d5200c448089231aa62462354c1a911e223946a988d686fb009401481a907023374061845b06fa07cc0e88eef13561bb44ce437d835606a465b8ee31de63bfc14d89b686ef00943098381120a00c446c8ac101850c6e0d0871505f600d42ed85d50e020c1c40485dd0c260c14180831b008a012c66e8bf8863706ac0d4831b03ea0ddc45a8da4863706a448289ad19e23522117c54f091a0e320fcd09b0719068601a80290c1e0c1438b90e3071904ee69d8d3d11990426309874b0d2d00d601a822f016200a4182830105f60c1c16f87170e220e340d088090d5204ec31d804b03ea24144d689c30a76033408481410f4e26843ed81af04d207e209dc6a9060e0bec11780290e2e0e344048711006a1c54180831b027607d60fa90d71b6504ee1c0822f03420c1c17d83010e2a02c401a87170e220c6c0618029071a0b7c48289ad138e274c09d809106f90c6e5a98029071a184c1fb86970bae227209dc9ad13a6264c138813b111622343df87df03f206bc4c1806b1342271418d859d15051aa601a80b10e2a06ac0d4830506020bec18382df0fe226b44e38377009618ec4e9827108f607dc3ec88850d511fc60d0822f00521c5c1c68711006a1c54309830506020bec18383810fe2012c1fb863b1b6200a41c686130d2e22762e884b509c6034a437c0051215202607a85d901f11fc60d580c31bbe35046d2818901e9068611780290e2e0e34388803501621c540d5800503520c1418082fb060e01140d08ddf06ee26b44b98d41163649746d241a1860e0c14022822f00521c5c1c68711006a001430982fb06f20dc40d0809d101217640c481830ba618ec89a830b083212d469c81f5138e270c4e58d1d139d07d60d58d41058637f20d0c0b105f62c6c0d082fb01622c6c0fa8307060a037402280350e2a06a418082df08fa20ec31d87f1135a264c0418d9b1b160a6c6c747f184de07444cb853b14f507d64e381d11335037654b8904806b08bc0588029060e1c5c1c681f501ba233401a890d0c761fc4404c0050c2602742ef86968fe3184c69940dd845e00a438b838d03ea245405887150c260bec1838d3b0e2218ec6d8803111b206ac00281a9226a03e447280dd1a9e1bb447885d10bbe12d404e8cb71636074447e47418a2a44d20fac005060e0de41b8889d070208bc01280c303ea1a8489e80b104e2245438a80290356001430981a9060a0bec16f837906e206741be85df0306174c048830b083212d439e831d0e821fc451287c1147d1fc66ba81f31d8d1d064ec899313ae33241a1886e86fb1a8489e80b104e21d6c2db80790e2a00a40028613060a0bec1bc83710d2e174439e830d083212d409f831d06fa271c4e5894b139e332423d85310fe10df63ad80051012253a18ec31d13e107d62db8381045e00940618079122a02c438a802903520c1417d830705be0de449d89051226247c4a489230eaa0cfc4a988f303321ab43a0823f124223ec18e81af04d20df440687d9236a1f0c0fa914d058605e24a9c1ab000a184c2ec81830ba6024420c84b5123a2a5c6ba493b8e220e041178025018624540588715060a0bec183819d006e24ec31d8d0d12a6037406c89f50bb225424a9c94914020cfc3aa83cd0b6e06ac00289530146265c2ec81890ba607444fa84b5196d254e03c8029000a06a416f83790702024435689530e8208fc0bc89fd130e1f0c18e82691019252600285df0d16028a49dc1ab0352274c89e913501f228a406e8d4f0dda29142e884b5196e07cc15e8ee4922b009411780b100520c0417d83070702240449d803711ae26c4061854f071a245431d89ba922b16dc4d98901135a184c350827108f644f44db80dd0d3601e404889490d520cf448a817892e7235c4d981ab000a264404f81d1010636324b2c60f0d62191a47ec8fd00622352117c5f106e2))) (q (ReplayFast.packedGroup 6 0x497622e838ca4b71d6c3ac8a40a4b30d1c16b481382be139467880e3120914ce2e585328d4b204c35252558b4617341c65253800e028c04e82790e2948fe7948f2f0896391a42cc6ed10b213aa537c04d0a7a04165378104974f2e9c147523b8b9a14942fb85849b5b15d426884ae97731de441488371b5a30f2167c2cf05920c5259acb3509612a4626b80d28e6318842178a910e622ee28ecc6f318c9474611783cea2ef1eac8898b2c97730ecc1d7848d158d0ee61dc8ef5071709b41fb8691042a0e2a1dcc3b9264a3bf21dcd1771df206a401c842107721a1477b801d21be38da1dccc5d177232b41dc91931ded45de0d480530072002262ec00f1dc600346d2869118ba47cc779514f884215f262ec00f1dc600346b18da4807318341c78ef500723174006800f1b4a47447714c5d87263be462e8efd071e3bd41ca8efb07223bdc91d914f22ee476291dc3911dee0e3c77a8c5d1dfa18ac78083931df200e41ca8efb0c1a4ae425b8b271e05317691f8eff071e3bd41ca8efb18ba00e41c88ef707263be4306862b1e021c2c95c81e3096e0f4c781923b074948fe1c78ef5072a3bec62e83911dee197625f922480730e5477d838f1dea0e4477b8039229e197477e8c5d244b45dc64ac77918793176006800f247e369232ec3951df600e477f838f1dea0e4c77c84210afa15a4781403980720aac771403985260e3c77a83911dee0e4c77c860d001e18ac780870b007212dc36987251de6197477e8421192919761ca839104d607b464682af0dfa1bec8798c5c80731c2c149838f1dea197477e81e3007209aa32ec38f1dea003c14983930cba3be23c8c00f0f2206f41dd87d322264892922c2ab01a948fe9928ee2a43f013c05b8d34a42f49140e651fd85020e128fdc14d163d4786085804690430274410809ea3ab0e5491843e98c4a0fa28e9c00b177d13ae37684eaa38317bc2fb9216a3373de47bb8f831ef6394422592f4956f170c55b519987220e4c0498472a31b20646ba517d800e26928bcc5cf0d3d456e007920a956f1d5455b46cd86621b328aac735062914ce23f85950a65453e8ea8efa89d70cfc275485990b213e2898c7550b861bb455b46678b5e199c39f46cd86021b3415650f38a8615140f14ddd8be217fc28f4ddb81860e8414181e69bb3186c6434dd7829a0332266c4b509661424266838c9a531084879840699f7123424d809c99931c2c37e85070a320e32663c61b19f5329631284d302890f161eb800d002e0f1420484e50aae0e9425b84ae9897042c07a4bab8af21c5a5c5c29b1775202e314834b10152df62a6838c8637014c18d498f88d6263a54cc5b1071929f601483cf222e29b41c643a189223322175c6190e1614dc37d849d06b20e3418a82a925a9065e27e838c81cf0b14175800d001e065c6ea80e700a236dc0298dd30742374427784ed1072368c6ed87e914a70b4c59f43a196ba373a175c00f001a039c0298dd300a236dc0cb8dd50ad62e1445f888f088e10844248dd721ba22ac0588ddc832f003c00680e7009e362c0298dd3032e37442258051000e06ac1cb82eb14a612c425a8807096e13442ab8dd708121084416881b07420eec62584450be24812529c00f001a039c0278d8b00a6374c0cb8dd100a236dc00381ab14a637643158ddb0a26201c6d18dd702c237742b7915494a729fc2e6862b1bb61614289879c85d7003c00681971ba2039c0288053009e2a642ea84730bf20bac6ec925914fd0bae0cb80e7001e013c029800d00a2374454c85d508e61244247848b091a11d48748d8b1ba6112c6db8007035618ac6ed875f0a26201c6d18ad322be375c0b08ac308422df453e8b8b14a620b41ea839d04e621a417586ab0d8d2a666c58dd3089636dc3158ddb096a155c2e78409153220cc6d187b124e1065e1c1851102471e741be40e7835644c4162800d001e373c6ea8cc71b46329414980d11b6e05340738c13032e048c5d54cc781ce329469481971596304c65e8314907315ac8779113243d039e00782c5001a0a846e8883905a6039a41ccca5055e003c162800d1b9e0a4c1508dd10356368c41c91311ba920e6006800f000203442778db7051a05343fd88392356331a652c00d001e0b141508dd10356373c6528db700120e4c1ca8dd31baa15ac0688da30c56376c0c6911d0482362c2259124994b06ac8ee800f058a00346ea800f058a003443f84b7029a0a846e881ab0e92374c652914f18ae37728a7c44b1b16096488e8cc322cd329600782c5001a0a840738dd084ab095465241e584ae079241ac407106a32ca89ec5cd0b0944de1a38351026d443e38a8355026d43ae6cb8d871b1e03446c450e98bfe4702699c20b1a65438e2e98fa90b06078402b80990b46105286bc275241e08fa7d4c5d3240136c60af84e501f936b61e284a30811359e2878382828f09a418c836c824304840a34997807e265a408c3251021354e2e7848b071935262a78718962f175458b4b8d8c361e7e5f68c45152634842a085a90baa2e341c641658f3e43f40b24d3d8a964d2a69dc431197d34ce1c783f704da012402f8b369a5f11041364d1d86de0dec12e4cfb982e308c1f1860899d312cc258857309fe0e3266ec16109de43a2664c09518e1322613b821b06e209725fcc2f505ae0dbc1564b538592) (q (ReplayFast.packedGroup 6 0xbfc52f4517879a44d428b87bea6b70f8c5a445678ace0bec6a483ce90d74ae44358826a4f7108433246ef8ad21bbc2b487a30dd62b3a083c2f3020d49a62a28642a3e315ac5bf84a4a35b015c65f80e108d2168c56280a30312160a8a4cfc11e923f840688eea8c0318042a4838c836f08b48a481b6a31712fc9ad51239a3a1a6a865c4bf24f543060f481ed21c93fbe15e85589627133c1c64925924a10845894683896212d41ca8619152a4acc38584c90d0623041fc86429e732a6c6339134898313041ea83a49d832ee41cc8c3c9afb4eac7608f3924d200747f78d7d001e35b440090c123e244b412081eb055e4eb2860d3a91e734eac76091232182183c30693af0032006c79c91f1081e2d6c8c591ad16ba432a9d7cfef1afa003c89691ad275e47c412081eb055e3fbc6be800f231d4ebe9d58ec11fde35f40079126a75b0a448d653ab8c1e183486f53a98c5e49a29d3c76d0ef220c48b7c82522dd4e962ec80ef03214e8e2a3925492270d244895131892e49524b1c52d226125864b1896100114e86181803d22bd2b8e1c88ae2a73f0154051539d8a86147a1bac66906ea1d8a9cbc373272d1d8e32786170ec518c60288630913701bc0388225113547b602891ec91fb164409b813f0b4e23f2233c46707194e6e2b487ef02e14e665ae8e68a72f0a0c69a538da71a4e2e00f938aa71b4e3471b80151b0d4e3600d8019271948e600f801b1c7d0f861f09238a72b151c3be539395a6063c2ee913498f30c0c63c5391a71e41ac2b7905aa71f15ac2b69062a71b00446d2538b8032004c6c653898ad61fba9c3c22d22511e6e3cd9152a70b460c1aa81eaa707002c6d44b8197024a229c0c62d20954dce15d937297770abc5dd537f88362fa29bec62901920a8c08e8144966b2cd406a45738ae60e329bdc51b149a2f5c085932b8bba16aa8e5c6b30c89235e8e588f887531f641d488d6a62b0b4c07e4ba78e4e2e9a952c70b0c320e14324849907f92bd626a8af48fef0d0c3fb510f86e6443a46bc5f111ad2276295889c82030b940805095804242525d4c4db175124463aa89109d9f4a9476748598b8621620a3c2e9028d342e3278d0aa54b035c95246bd896e1af22c9d32b262904862c981208e67185c39941ef8bbe07ba243c531090d4dbe1a2936ea38347046a951998bba46624c8c35113214b5630c92d48fbf0d443ef45358a9614d29bcc00f074935ce2e78d72a573186495c4d538b46354a3ecc5490fb14dde38586190da60cc495c510984fa4422020c49b00824c7a8d0c315046a083c8d05373857e404a585c7010df6100c6ee85d915fb15141c649238c56404a488c1990b962bf2486c355069e03d2479c60f0d1a190a299c9ad11e6243448b8b0b124614cc488422b84562baa402c8050445293e02388f6937b06ac1a48a4e935b06640ce88f28d7b26b449886bd1379304601a8c10941306ac5044f3d88ba3cf44cd4a09869228228b5c5410a8e033a4d6c6c31261260e4c181af135902ee05d916aa6e3123c263443b887601ca9b7c5cb02f14dae2a1849b07194d9e2a285470df603d46a653638576156292ec60f0b5a00d4321499b813a11c492e45038a060e32468c8d112aa238c03f899a929b253446d807f13294d8609680cea5e306ac978535f8d4e0bf406951ff88ba2082605c6f10a4923de3078b671815215e47b885712f1473e245869a90af14f408245bb85760af48ff45b98a7a16ec3ff458d87f20e32262ca3b1442163451685b909461312082c2f3020a19e2262c4f9098a473c42b4c078c1e301a924c3590aa61bcc924535d8aa6183c96b47bd82321ef29abc19f033a23329aac54b019d4d2e3be821a829311dc0a4534785764c5a8e1c0050c26094c8e1489d8b1a22726a2c60f01f229b42a98114974306ac5d048d38dba154c8fc89d8827704ec4698d4511ed4d160499208a67f183c324533b9af632da955c60f0356184c34c869708ba0d54246825d04ee191a8fcc1ab06a247e24ecc9d9255628b24ecc9d914661b8c4e5533986a22502537c2f314dd149e0188526a66f183c3235335835606a4141803d04350f7629683dca6670014039532f86064b3a993c49d264d4cb641f872ea6571ac430786450c8609dc246885ea65309dc34d53278c2612448b580910d3545ae0d5861309224bc434d4c19a2d6049a3ffc7ff0b1e3062991c45d000a184c04f849d0d3502f622e800504a602f404f5317a0ae13bc83453158d62183c0d581a90c8a190c1fc821aa61b031c03849bb9326038c4a348d5835600140d48277043626ec12e48d191aa251c04188d091ab022404088d4a617259c0718944a61306ac78082491c8d4c1e002809b0922028a97ec4950d354bee30786130916123c33d52f184f20972974c5530c1e046496b4cb7996e4ba480f84ef20614ba627884f7203135ee15e82c31af54b9601d8eb487cf0f9c7974f0b9e6a0af478552df806a4b660d487138a961c4c4114813902633c447952d78f7a1922967c60f0c9212644544ecf9d9e0af476f52b5818a031c36d52ad93e61b844f749d98dc21b9c4ec52ab94921bb44ea4c81879e153c64052a983523f1c307800f12fe412a495c0c712554a7e01d8f2ea503038c4f25279879e15446404bf397e603f2640c02919012fce5f9925983564962693c1a91a4d) (ReplayFast.packedGroup 6 0xe8c2e68027082a12f42a28752897b0c4c1fa83a3000a10043098027082a27bc25e881f24a912f601383f5074600142008613082a19ac1e680290b9a160c1898995035613fc280893b05b627cc4e086e3200a415c95480232259009e18983f5074600a42e68583095a278c3078027080206ac6b985fd08aa277c4ee838d073213f47fc84798c5e41021d1c3f5080200a430083a30b9e11542c18429a4d60e321d1c8b90c02184c6b8831313c200142008613082a279445c89f30b861d541fa8601190226541d1860f035606a44ee852d076e11e46958f691ff63efc11187e90f56444c21481450962278c82090e320a20e7425e894f225a0d14043801f101d10a620d84b70a9633fc4879051208210a421948b987ea18041898995080200a400286130ba21a542c184150962152c3a94601862626541fa84010052183c00286130c02174434a868b0b06105425887d90c85180618989e5132a0fd420080290df24ab430085cf08aa160c1c689bf11e518060d58c0f2009143624a869689870014309848d0c010fd6200800507ea118426143f5880212941d1831303560fd44f381ab0ada18bc7ff44c3880212941d183131ed241442b689e6894b001430989a088030e8c18984010a1a130c3cf84a50b0222e44948f68917312cc2a08029131d1efe01483ea8f3f00a48eb44c38a1a00a482784c3128616143df450d83561e7c2008029117216042ea85850a1922e60f0850d0985100620084a583c21294261c1e106263dac9c889e6894b0e8c189843b13cd10061d18313094a12cc26187bf13c2279c2b784011ed2277c4a187d907991efe18981ab1ffa413c3e588791e120b6c83082c313811e7e3178ffc8a1b0e8c18981ab12520fd2261c4a50626279c31783a303563ff42b78f54894b00a40d585850ba217344a184a51ffa18bc82744a58626279425283132566130c4f88313074627841df90550e4e196c82944c38052196c39c44a5862612944f081ab077e18b47fd44a5835600ec802445b8052183c0a283b30a861efa21dc5690ade3db21fac62f1ea90e8e0d48fc90746003c005904d1bfe06ac803860f0f3d0fb6014860f000a184c4bf84312482105c2fd83f5078d0e8e1f6907108760e8c90785cf04390e8e21d8f7509862a4c82681e1074606ac803862f24e641621d1d063272241ac27285d50bae17642528a11147e256c25c84bd122211dc22d882d103611e41d1443b8a1a3dd4261906b07da41c4549904d0356401c01480050eba160c1c6821d20c64e4450288b909ca12941cc89f926d6126421d88e9146e0894721921c894b06ac80384a5108a213c40d913b074a41641e991f08a1b130c83583ed20e22a4c8268f75005217bc2c1821d20c64e4428688b98356401c014862f07d64162286c4e50a8615044fc8a1f073232d2261c029098614342f785850966150425a450d898606ac8038029117214342c287cb2781143645c84c307da41c428684b50b02174432d48b9a41622e4549904d0356401c0028f130ef220948ff893f128612dc82c90f7074a0f5c20d83d31bfe02dc9868046a3ff00a4002838d017247fa905c4c320c622e4549904d1eea06ac80380291d2a09249e18f13252a058490590591286464c9c985850802256a9e1c4c320c622e49e189430a1a416425a844b0aae44ba9e1c4c30052161425a87cb0a264cf482c44c387da41c47ba81ab200e0014907821d086e111c2bb84c31d2a4a5478993bd17bb497c2808b6d8b5603da1f6ca93209a0fb483581a91f9208b40d5900716da418c5ee8e431d292f760d5900703523f245ee89bf24be1df49e14bdd8052001430983c7082a10642bb875296db06a47e4822d0356401c8b787d50ef62db487a8b9b17ba3c4c0f68dff1d2a042c6a548b98356401c01486130036008c00f8e9520b23c4c4a187cb117216121f6c1a91f9208b4549904d1eea06ac80386130942390c0df8e951bfe02dc9e28023003e416478988b907da418c9c881e1084228129e2c1ab200e06a47e4822d1c863a5400287750ef21fa441b821f21da09048318469013d2a4e7ba81ab200e06a47e4860f152641c411681bf1bfe1e7e3cf93c09527183c643906b0356401c00284410e6222dc83184b70c5e20bc82c8015152637fa9e1c1bf1bfd4f06317905888b7418c9c8840687db00a41f6845b0a2d4efe0d58a56a27f1aa489f51578ad20f8c1d783b119d3106c25b840722ae0ad2611cc171846320e272844717cd297e11d87628cff05fc1c644cd8ca2320a233c51b01f9115e24c838c87cb33a42bb84b2878f115c23343358cfe19ec19a816a875b13549df83ad07ca2d1426a85090a220eb41ef83c7099a0e342d38a5ea77f1354258437780a60dda9dec653082a105c22a8432895f168c2d484ae98e30e342a2926a9083125c638482b905621021c4c3890e7e0cc45d64c258126011a1b5c43906d514561ef83ad09163092281c5150a052c5658a80d4a7770f8c65253b98a0a0e3253dcab10a2612dc53d84b4a2df20dc8b753b78b122c2a1f5d11707d60f3a0dfc00b037d4ed63168f1ca76718b47054acf8ada2b3a9d8ced30032394274fc62d1d3d297e06a8a5f019d4ebe72b92ed1eb94eb63168ebc8ae71d4412e869e886715dc2b9442b886610ac1c653ab801e00346ea53a99b4a379c0688db894bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x279c2c7841b0d2a27cc1a285bf16360e74014827308ae497c2c084b3131e17f44ee855f11ae0f5429c871b1f1227bc4f88d0b0a6e14d232bc0290caa195c39f89f088af120418981210f3e279c2df884101ae05d45d787c6873b0484189860f08ae0e743cf83f513ce123424589dd075e277c3608853125a031c259919713c51b060908457073a0fd4247861318ee480434c439d88ae0484014839d24be11541c6439d88ae0c4c014860f0356160c11589e7071a14a42a3854d0aa2154c4f289e313ba05144f784a310b2214c49680c5135e1b643608ebb211e40bc1ce92ec90b3115c1898c77031e26444f980d710b1115e09084650626009c09085cf13ce2f942ed85d5095a115c494856d1d5e3fbc2ac8aed2179115e0908be5095a001418980270bba253c2e789e70baa22e407e82af0ab23adc2b590d287eb00a41c684730a8e15441e7431d8b9e0c72115c029000a184c2f885831b0904861fa80050c26048420a8419045610b418e422b824200143098419045610362e8869e863b00a42c1925f071908ae30980050242106420a83f5063a1a5c115849527450c7601485d10b06497c3a9422b862627940028613024210647d4894f033206a40d58d1d21ae261401389f310f21d541a289c10e0203f407186ed09d63c0477788cb044e0ac41154121862627841fa8029000a10344a781210b0a24fc93c85d113ca27cc18e887913821c0407e80e30dda48fa18ec121005216142e88a3c824310341fa802908ae151c09085d7071a0c74014854710be0e3218ec5d7163624ec1ab86f111aa4b3a090c3f50626279c4f08005081a253c2e480290356184c4f98a3d068a347458d88790d2e270450888c31192451c3e4890f11d212cc53f80c9018e1cf44d7892d063a0482508c31313ce009c0d5874722961c6c36e82bd0dc627c46ba89ef0a6a12ca487c0d716360c4c9b7808111b6265c55a933517a5115e20684b511d203f422b88791479115e48784b5081a23a407e860f03561bcc22b92511516472a22bc90f07ea0c4c4f089e5096a279c89a9215076e27742a880290c261a6c3a58456921f0fd420684b511d203f417c81ab13020b5c1a98a3c881b0c4c4f083f5004e281448784ad081a4e4c569918313ca0d444e093b7057635ec91f440d862628144f383f5121e31dc4f989e101de03b489a89e50e02270490a86ed143e284420690d0943f39742258f96942324a42b690bc921f243c07784b487eb184c1fa895b12ff25fc34f4a058052174c2c2497f8356184c4868a4692b731dc4a1c0f7153603d247bc69f10f306ac3098d1d163629e434b43f587ea0c4c01480050c2623dc250890f1216253c43c89e70b0a24fc2e889e513e6036c298869f1222216642c89c090f30c4c4f08005121e253c4a189950112155c25a895b12fe270406c887913f324a471f497f896a184c642495b93c2265404486131c92036464289c09287155c0028313121e253c30781ab0352090448889c101b221e44a18ef11e06392400d8c87225a003c78f4879804e06ac76b8ecf1c66112c43c8ed492870c4c30781ab035224a477c92391dd644b4643800f1e2d24460d58910927f00a489e491184a24942487ca7515a612d247bc3f50c2623a463b8ad1230523a625681e1004e0c4c00289e7129e210445c856f0ada3cac9b18eae917322e42b58ebf02c23cda45cceb702c23cc2420c31303c2279c256802710823b849b18e5e9083210472b93631db121062b48ed70cd74d8c72a44ad83c20c4c0d58d7513cd0fd6189802903560014309841907ea160c5ea85d10ba644d407b866b0e0212b42bbccb713c912b633584ad000a184c1fa8bd5083200a42c185d301ee009c25e85768cd7001430983f517aa106401485830ba603dc2e881ab04a2180e928869e8aef00143098bd5226a106401485830ba206ac51e8d1d16361a5c53c863b0e0227644bd44ad800a184c1fa84190052160c2e88697000a184c20a841900520fd42c184ad08622f542e980f7226a174401381ab0c7a1be416d89d90aee404c8188f0101a23d8a2bbc0f703560b6c013897b097b33c415d881315b912b6002861307ea106401485830ba2105402584ad108228f2256c04b000a184c1fa8bd5083200a42c185d301ee44d42e885570c1e04ec3248647006a12f44bf84ac897b009c18981ab21d64ea44688d1d14f21c040fa89c0895b009c0d58e011bc236a46a38e0487eb184c0028419082a15dc1fa860300520e3424b8047035212540d593371912217a200c13b1b0d0fd63098005082a26fc521916b0996034c2a28069149d0e8e51189c6804f00a4002861308020fd40138241074612b420a869b0d3e12542e8838d1486160a256c3a307ea100401480050b9e35cc2c18a432779102e521838c874710041fa84bd0816009c01485cd0b060e8c25682410c1e184c0d4869b0d3e12549d1925507ca1d441b7837101a60ab4369916b0cda0d9225ec40107ea00a42e68583004e12f41c6925f000a184c20a85fd074612b433588f701a519ae189840107ea00a42e68583095a009c25e83e503560e3428082db048232fc0c780050c26105430785fd0746190c344835b0d66192410c83150c03055c8b544bd800a184c22a8414874700142a293bd005217342a2838d0482184c20592fc804f0fd420080050c26) (ReplayFast.packedGroup 6 0xc44ca80a3260e1a6423484710f3e0e344f3871b13e207c44c28261049a03c44f280f70aa64ab2078c029006611c41c6831308d21e7c4f3846f0a022062018c0050626253c01980790356037c08089c105b6035c9b787c50f4a1f241a2875503320d3c4c082d7128203c401a82f512d2242c4f789af0a7a041c0a38a8100622614496806711b504060028313129e0d142e58743006601e401380290c260afc37686e326de27944f787c90a8a00d4464810113363cf404a838d0b9a35dc50840df800a0c4c4a783450b9600cc03c8027005206ac0d4914b11921f249b780d705b6270406c82bb01be4a044848fb90a8e04044cd8241274244b44b481b1036644a20a1c75905360a5c0a1414583562fd416d412183560b6c3ed83510df200d416a41018052001405193070baa0e32045c0d7004e0c4c01481ab0a52141428385010a8215142a1858308b627bc4ee89e70dc6022c09081011f0242742b6909082433e3485d856d2159040617283d70b75022e080901307ae407a019c313032e048401485fd0baa00cc22a838d0a8a022c479899481170c4c0cb8029024217540198455071a15044f185450c1e17f458b800508c20514485808b15a6253c11589c101b2277401381ab0736148c98484a5057a35cc77a839913bd0e6e4f786dd0df61a244f5826707e908ae0a28313000a242c0908029032e17f44ee853b01162b4c4a785d5006606ac54d891105b61bd44f989950dba27bc1a185cb05e611548a5838d118a15045ca89e30e0a0bb435d877f249a26ba0cbc033024211940458033028a048401383130c1e06ac00285ab135a065c11584a1094a12c42ab8d7309860ebc48589e5129e277c06d89dd0a62171423f839b1da63bd471d8cb1049220147f7839c8737022c1cd81ab077638f49768ef6873b167439440db800a036c485422b811604840a28029006608ac1c6839d07aa183c0d583db0df21a243a682d5084f0bdc32243f5890a1aaa1edc1a9006a152c386882287ab1c3c37e439d8052160c0cb81450b56022c013831303560b6c18e89e7138227947678cb71e160af42b68f3e863b33c44098918832f11b4019408b828a04841fa81210052022c2fe860f2136022c09085d5028a0e7407a819306e60dc401485fd071a4d142a2831c811704842ea8145073a03d40c9837306e200a42fe81970352469c0458046873b048401485fd006605141ce8491091e08ac0238513266e0bdc5d9837312810e7609085d5005217f41c68bdd0a0e15141ce82f7267d0e760198613000a04842ea80290b06105c1c685450bfa06ac16b8373063a01a48b5431d828a183c0d581a9008e086c324419780660514090802903562c6c22a890d08ca064c1c680f701ea141c16b4033828a048418e81970be24804019839d01ed00ce090879f028a065c2468491008e0c740d481ab191204ec0198313035637bc6dc89291bc90e7658d81ab121a03d416b86f518c500ce090831d032e1234248879f028a009c1898911173a00ca0cbc31d02421a34014860f032e17f42ea92690719065e0cb84ad02420c7434a8145004e0c4c1ce85dd01ee244425e870110964a7a1cec197095a048418e8695028a009c01481ab08e60f6c2d583cf13020b6c11784bd13b20f9a18ec145024200a418e8197095a0e741ea83f5a65603da1eac5d5277211ca0cbc12100522f942c0819708e50e761ce831d02420514013831307aa0aec0d580051216270416d83db0baa177406dc9e501b6253a1edc02908e6140c8e886f887ab04843cf8313132a279c1248e3f1c6615bc724439d863a04843cf8145062600a4002829f18ee256c8748cf7096612b41ce894f132a279c42088b9049227e21cec1210f3e00a418e829f21d233dc25984ad004e0c4c15d839d153627021cec1210bb61efa18ec1210f3e051401380290be217fc248848d063a0e744ad898f07aa47640198c0b0b0212f42564033808e0c4c0028d391216277401988da87ab318c090439d8242123c3098698863b0484247861318ee1a620a2c1210c260f542ee8c77240205141fa818f891e1a620a2c3d518ee04842ee818f01de26443808a7d073a00a430780050c26115418e838d082e15342a888d30226106c0a28f8d1f0232646e443d587b60f5409080290c1e11543468465071a15442a9864287b70f541ce8121084e0c4c01481ab132a25341248491063a119425289e7071a3d742a3854d07b5109e1ce8121062600a42328455063a0e3425289e70a8e153472b83db93ca128c4f143d5873a04841898029000a1e7c1ea894f13ce26540cc85bf0682115c72a8e5f02ee323c2b4855b0f86434c5f28581084e0fd42fe8e5308ea124424789dd0eca236c4f583db0165115e1ea8313132a04844a68249092212b45f283f4884f11ac22c83f487ab06ac090868d0d2a34743cf8313000a253c4f389f313d606641a283d50abe163c240865708ae236c47c888b107a109a2afc31302421e7c4f389df09160fd45f2846b0a6b206425643d586260484002894f04820e74223802707aa277c24583f50baa2f94256884101fa214415785591ca90f5618981210d2a27cc1a281990d1a27ac3cf89e70b1e120422b83d511b5115e34a89f303562c6c68e8491132e2cf41fa89dd138217544b189e487ab0c4c0d58d1d02421a344f586570f3e)) (q (ReplayFast.packedGroup 6 0xc52077c1ab03ea35046d240e3a67e15140fc40e181be0d1c8d240df86e20de418640db988e0e32052c3030869022e30786130d2e190c3878750809b1544324403389362592018c6131721009e019831300520014018808b009a1d2c3a680db26460e3401389eb0d12028c3ed85072492491a013c3130062022c014804d0e9600cc06d9323071a34f44f185291382265419d86dd00f2009c00286130d42099c34d84690f3e279c25984ad057607444b480a511b6024c141894f0b7e05e406f87c5006a0bf45ca89ef05da26ba052c31301162704013803301b6184c350869b08d200c4014804d0e964c8c1c68d3d0f3e12cc25682bb13ce1d6c4f1874d0dba0014052819f091234d444e850713c9036e1898033009a1a2c4f580db0122236c03c921b1a2d036e189804d0d2a278406d89e50b8200c43a5808b0e9a491c4e0803300f200a4002894f067a038c0bc87c710861cbc4ee854f19f60e3206dc313009a1a544f0868b13d611ec3ad80310e96022c4e086dd006601e401480050de227bc17380db129e02740cc85c9067a4dac4ee816d0a722264451883f0f8621b4228817707fe15742c289e681b70c4c018804d0d2a1d2c0198029000a184c3ed81ef2542160c5ea853513cd0136189808b138200c436e8033000a184c4f987010df61d54026833f006a2654129825b062a0c5c06d8091274a026446d890b13c21a5c8a6863d12d24d5c17288cb04de2baa06dc31313e601344ca808b00621bec380854513820cfc36e803300f2009c01480050c26253c4cd8f3d0b9602541c6914b13c2142c4648bd50f9212b415d8948811700c436e803300f20c4c0d5800501b60d8404589ef01c22a6c2f489f3129e01342e589952296096c46288c90f924dbc06b82d505f247dc485408b80620c4c379808b13e5038606d803106261c0c37c80e10d2a1a244ca826713d5038601887030df21d3406d8033062606ac00280e102420b5405182f70d1625a413889ea81c30c4c4f080310e061be43a589e50a5e036c36e803300f200a400280d70202277407780e101ee33ec2a8838c81df184c4ca869b04c618fc4b440e180660c4c345809113d609cc46d40db80621b74189800501c227cc54d86f313ca27bc06d87df0fb6242c16580f105e606743ed80d70eb214bc018874d0e961b740198079062600a44ca9323071a03bc4f091c30b820c5418b810113ba26fc2a48583235a278c4f384ad094613e41238aeb10b904062e083b70e5e216c27d40ef833a1f6c06b875900621b74019831308d21a24049879f13d6236c4f3848907ea22744ee854913c5036e189803101c227cc37989ef1536279429780330e9a001406d91a501ee03bc051809b0d124cd445440ef80621b740198313000a1a5434589e1013a27ac99a847b12d2193464b40db800a0c4c4a7803101c227cc37989ef1536279436e803300f20b7c17c890b01b603bc1a0899501e31a5434589e113d611ec35540ef8b8a05e43e287a510c5038601886dd006601e40138313035600143a18755009a265412d808b13de1be42f4894f0332172c1a2914b118a23248da8b950f924dbc06b82d505be0be417a880d121626bc14c8678811700cc189804d132a096c01886dd00f2001401a86f5234a279406b85c3011606244a783450f09022e3a1803300520014309808b096a12c42c2854b078e10542868432811700cc5728313005206ac2c189e701c24632026c74300621b7401983130052184c120834326461a7c23484710f3e0e344f385bd229623145ca870f062600cc0148471071a00c436e800513de1be42a3804d121500c60198027062600a430981a9006216444f9808b132a2e44991869f06860e3423480930a521e7c46d89e7033e099407789c10bd22e844f2858105be00d417a8ec713de4ab40a189ae81df0c4c018859113e6184c045869f006611a43cf89e70b7a26540148b9126460e3429483430d32009c07782bd056207448a58969118a18f45ca870713dd03be18980310b2227cc309808b0d3e00cc234879f13ce16f44ca809311b609949918b9100f200a43fb84ad0dc631c44f7408b806200cc013831303560d5404580d705b606444e085d90ba60aec4f28ae5096a32da045c313006200cc04c89e10122236c23e8079000a022c8fc8ba12672242c01a896913de09bc293408b862600c4019809913c202442c889f300f200a400289c101e22084080838d14da277404589e509d64834397408b862600c42c889f3067e0014077808b1215040618980310b2227cc19f80330132278404888db08fa067c2e386130d2e1d5403c8005093212544ee841513be28144f3858f0ffe258c29d89e501de2422078c313006216444f98033035600142ec85d30312279457284b51aee1bb494f8cb68063009c1898029035600144a7803113e603c434a893b06ae17bc2eb85d1135627940a28981096a35dc4e08cb701c60af494f40f1862600c44f98005129e00cc01489950146026c983846908e21a2414f879f18ca1d444f5852913ce27041b8837304ce16fc06f80d92502151c48440df862627044ca8341006601e40138005035205e43e287c70f4a1fd412682b103a225a499a91a70f76242a018c0050626253c0198079005206ac30987430b960d1406f810113820b6c06b936f0f8e1f243fa88c90e8e) (q (ReplayFast.packedGroup 6 0x15442a48a6d18ea03dc0be80a505ee250402086dd0df21a24082d25b26ae009c0d480cf104604b435d8141020a246448f891d122e04cc4664141a4b628b45108a41147623b4099c489113902960218027005217f42a880f702fa29b42a4852901ae183c0d581a9014a0bd416b86dd0df21a2431a8315055a097c06786bb0ce604b442b83650caa13141788705020a2284352891e82430c9418640a58a92154406940698d7a24c435f8a20808700a402181ab05b601a42fe80e1028e08bc37c8353234a183c3448426808700a403485fd00861c0437e85db045d010e03480290bfa183c02181ed014a04842a789d90d121912090c0a500d2123401485fd0c260a7c1c689d90b9e065a052c043024200a403485fd014a04cc2f789bf033e0fec0ce4133805201a4246838d0bba009c2e78b78814b0484034848d004e00a400280a503660e342e785dd17ca051c09989cf027231bc4a5803f0282264c04d88d902f201fc2518ebc83670fec03440a580860484034848d005217f40528133071a15240ce88131382009c09580ce833b06ac0d48f011dde07cc6d94133805201a42fe85cf0bba051c18e8c6f033a264a052c069091a00a42a8811d071a037c0a3404380d2123401485fd014a259c32081b313b20744099838d0bba051c18e80df00860472099c02900d217f405289670c8206cc4ec81d1024227542f785510266241440981950126026446c899304ca18fc4e984890d5506ce24680290bb60a7c0998750814b0484034848d005217f405285dd0b220e340d981d1137e00a40cfc3eb032306ac9a38cb6814b048401480690bfa02940cf86950366074418e81912615074601480690bfa06ac78083e712f600a422f83ea833f009c08f800512c226ec4a386410b8a0cf40ba89a70f8a14bc17386e706fd0296090802900d217f40138005033e173c2ed814702720ca41868373014a06740d9c9d90dda19044be40a5863a0294985419f824201a424680290bfa08bc1c68551102606744ec86e70ea204cc4bc419d80d24c2423483e6826706ac0d4837106e60672090c069091a00a42fe81ab0352048451985db053e08bc923868906e20dcc0998971033b0fec10d41338c1e2afa090c02900d217f43098743024204cc4ec822f032f18ec2ee814718de1a62099c02900d217f4099897102421d0c38089cb091a06ac002819702da15441c681470bba037c637895712ee2674472809b03a201fc7414197944a009c00281a9027a16d40e989b7064e0cac4c58a2f035e1c6c7fb4133824200a403485fd0e8604cc32089d902da06462a88043246505b64f28a250b7a272c19f8027023e04ac18e89570fae05d2099c48d004e00a40d58005035204f40e9813901be0dec2ee821b07f60e32090c02900d217f424685cf071a15442a480cf004e04cc4f24069804e00a40cb848b00d20e346a9812080d301a40c8816c832f01a40b68027029a19ba0c8c5530f7905e649589c882db4cfc03480e3004e00a4446804909220e342e781218bba2de2071c553267d037617c91a480d3038c0bc81910922037403485db069a065a04ac1ab02d901a606e80e101c604842ee831d0b9e31bc002802702721c040c880950356184c03484170d3218f44ec816da53e3c02090c0dd01c2038c38081ab02f202540d481910506086c24881ed079e00a4309838d02421fc42398a09063a4b6434c86ad07da276479d8f1d1a363bba090c1ab02f202540d4819105064d2a06ec1ab02f202540d481910506086c24880dd01c600a40a3838d033a2a3416d819f02da051c14181ab032a0974090419f86de00a40c88491028e0e340bc80e3033e155426d802703520ab46eb419f805206442488147071a05e496c419d805206442488147071a05e40d4860f0d121c4c321419783560b5492381970ea106460bc8095008e16b48fd802682f3025417e8dd7004d05b60a3802700520014612817881bb183c06e8c4701c62f94014840a81bb02540718005006a06742458491008e16b4039409581ba02540b680e30c1e06443248035033a46941a79306832302540d5816d004e183c0c840dd812a03840d5816d004e183c06e86750323060416a80350c9103760b6809501c2051c01480dc82f304fc06ec4690afd0256071816d02f2024c18e89ad012a124403c804b079e009c08f860f035606a432481970322041c0ce8037196e03747858d7b05ca14c465c8f291e223bbc27482b703e625ac4a283d90bc6203a01bc971123200dc4fa419d80522f942144191863a06ac6d58da5032203720cbc0290e021c3c14f419183563694013811f01de36cc4b389931396252c27982ef048e2834243417982da183c00286490c8e05e4346809a82f3123c01a8027005206a40c1818882db012c0b6813b01c60f3c30781ab266e123c0bc864903220c746d5862f1b49064601a8029035217740c4c713071905e699b848f0356038c01482db01c2051c1c68689151905de070870082db038c01481ab0c2612441d080c3156a0dcc1bd8251061a051c1c6869907aa1d420a3c027000a173c2ee813e81c700a430785d501c6175401481470a8e0e34013814d091619ba0a3c5d50052051c1c6848f09161244023925d2665051e0138541181104860138005026e0d6c07841079a1a2412077c1ab03ea03bc6ef40f182a6) (ReplayFast.packedGroup 6 0x6a40d58bf90526009c0148005055a349c1b7813d248e155c2bf89d90456038c78891151e69038e02181ab01c6412c83f93730745038e00280430c26105420d80e320d241cc82b92a92441038e02182bb160e0e8c85640b5835229540d586dd0df234f41a9881105ea0b5406b886f14de27ba045c0270052001404580e3016a03cc0b6838d0ea2041409b819d019a1b44067419d8356151c37e82f901da0b52082c02901c603cc0b6838d0116183c19b873d020a153406286d8820b022c01480e301e605b41c68365033a022c01480e301e605b41c68751066e1cf41b285290c1e1b6487986dd0086009c0d586130dfa0bd416a831501ae31d407b86af0d364bc4082419d8a92078a0b6c5df0ba20672079c08b0086009c0148613036603cc0fa816d0bb20e342a381ef02f625fa0f7c0430bb21bec0138d4d26c212ca0b6c1f5011603cc37d81b301c602d425889d903f208ac0b680a5048e4a7a0b6c1f901e6022c4ec81f50962010c89a86fb0366038c05a80270052183c0028613071a07bc2aa824d0db20944096841907ce05b40c889c082db05b45194251805218d439f8043004e0014309813d0afe10543368a58849b00a492680d283f303cc0d98027005205fc6a2838c83eb03cc0d98027005207e40fa817f16fa03e20fac0f3011606cc0fc89d9008644d436886fb01c602d40d4824d1e5227944f089af076e353c4ee81f5014a0f9a126c0f3011606cc0fc89d90da21bec07180b50052091c1c681f50a9a1cf419b80cc848f009c05285d3030612d411592e5007608be9b190608457010c89a81ab0aed07d6014860f17520e32079c1b301c6022c0138029035603cc17b81f503f21be416d817f071a152499f41f98bb22a7a079c1ab05ae469407986f883eb00a4307837905ea1b6439e41b381c602d404580270052183c0d58005026e0cdc39e81b3071a07d454f86d903f20bd416b8507234907e60148005004e02d409b83370e7a07d422d85470a8607e411589ef0dc627ca115c0b5138107e607a86fb0052001401380b5026e0cdc39e8043079a06742ab822b03f22702115c60f035606a478090051f7240fc80f90130042003c951877083f3010c1e68c9d057625ea0fac6bb0086009c08f81ab000a1be40a280fd13b207bc18e8f111e0227bc48489e51382253c4f086790b820adc452817483df154497441b38052001401380e3016a04dc19b873d033a022c30785cd03a6031406386d8833b009c0028139027e0cdc18640e38116010c0138029000a0dbc1b883730e7e038c0ce81b3071a07c40f781d3835603dc37c82db03a507c601380050ba20d3409f41ef8b9a04fc4898aa883a726a440480a5063a276404a41d1869a28f20d9c1b300520dbc26d873c8367038c6048026833f096c9cf419d80520dbc39f804306b20d5455440e380520dc40458027033a06141c685510232301c071419d8116067c014836f0e7e0dcc1b88043004e00140638137122606720cfc02906de1cf439f83710086009c30780050db203148878137033b0d345544179804e00140628137027220440bc4197804e05fc0d58005061a0b5c09f81798b9a03f2084c0430211051e1688314814b010c01380050c26165a045c08b0d9606a436680a4822b010c1e680ef074636aa081c043004e001406dc1830139024e2f583148117010c0138029000a184c39e873906de0cdc1958137027a174c1c6854f0a8a152c258857f082a19b4045404381b605e40cb8093006a010c014810301b60452081c38d0a8a03dc07c870f1741036e0498029028e17542a2838d08b200a40a385d5012615141c6860f01b61824021819d0196040c1b2819f1822144c271419f89ae220c28e419d804e036c0cb8029028e17540498545071a1244023848f006a010c30781ab0352208c3238537176614741b984b305ae04b407a4147832e024c01a8043004e00a4002861301ee03e40bf812d1742051c6c28792828f024c01a80db032e010c01380f701f22e84379817f18ea0f3c239848f2555036e04980290bfa08bc0a380db065205e20cbc0930aa600a40d48197014a1b340628179071a122c97d8cae82f3010c013800502f1065e04985530086009c0148005018e04541c6817982fe173c09c4115800a122c49a41038916123c049860f0c264bec3658ca681b7010c013817f028e03f41a3830c814b21fc0134093822a0294049804b0432036c0218093014a012c0bc8197050e009c081817d02f61a2418a8153033a45ac07c40698d7a01a44da419d97b61be499c410380860294049804b01b6009429480d7004e001407b80f50a82141c2808a9b1282496419c813f2382034c013811f035606a45fc86bb0a66040c3c187a11492257c3e185cb02e9024e0cb8179014a010c55a809301ea4cfc17b8c06832f036c05281970a8e1504023819d180e2d9c069419d814a4cfa0cbc179014a010c307811501ee03e434486f92672192208ac0db014a010c307811482f302942634133983a04fa06dc0430c1e02940148027026605fc06d4133814a00a409980df028e4dc41c64133814a00a43078133028e036a099c0a50052183c09985d501b505061b9837b061904ce021802901fa496437c8593053d02960218027005217f424680a5053e0e3437c817f17e6051a052c0290bfa010c06b80270a52)))) (q (q (ReplayFast.packedGroup 6 0x9c307861301ba1c042f086970af226f407180c5018e1b6c3d389d900d208ac01d90c4806300a4026803702320e340218027000a184c06f8031081a04e2018c029009a00dc08c80310719038615e82bb1e5d037e014804d006e04641c681170116009c30780c5029e031c36d80df0256177c0d985d30f4e03ca06fc0430c261a7c06ec027000a07c42e88410816b00fc021861311ee00dc17c804d004e00a40d5800506a60b5408980ed071a174409f8139028217ca026c095006e02d4026888d0df21bf41a980dc809b02d40218095007e009c01480050c262ab402680df071a06cc07e813f0ba223da06fc0370c1e154c2a892d6809b00dc014860f035606a40a0897301be0e342a9804c81bf050406f8095016a2ab401b81b301fa05e42f980d481bf025405a8aad008600fc01b8027005206ac00286130a9a0e3406381b301c604e407e81410ba2180a05ac095006e009c01480b50a9a0e3406f817f01fa0be492c80c701c5037e2a680c722be037c07140b5806e038405a915f023a4d7205ac60f011600dc070888d0da606ac16d809503520dc406f82ff060602d403489d91c5a3fcc672903a81c3025425880370086009c01480050c2603842a8838d014a05fc4c080fd05f2496447e869e81c300dc014860f01c20dcc1bd8381032e0e342a992d681c3025401f80430c2603844c080fd0d3e0d4c0a240e18086009c0d5861302fe05f42b94095806e010c0138029000a184c2a3838d0bb217342eb813f18de1a7a01fc0370086009c0148005007e151c1c685d90b9a4e7c048cc6f027d00fe01b8043004e00a40029135012215441c6818302064e7c01f8279012a2b344c08aad167a05e4318814d01aa0c9c0978074812b009c8af80df0c61024601b808b004e00a430780050122025401a8553071a16dc0718183020604fc99a85d101c24ad43d340e18086009c9cf806700f206ac36e8701069e2cf416a8317065e035c077875701ee040406589dc812b024401b8043004e06ac00280950dfa1be417c835305aa05ec5628ae7026e054c59e40958086009c00280e1012a0604051409581c20d3c1ab809481c3024401b80b5012a0be45d08144812b276404a40b5804e00142c887510ba204fa04ac09113ca009c5668091008644d401b8029000a06a4974838d014a038c0c18103012a019c062813f274215e4985819113064712048c0b50086009c30980f101c21bf4083869f06920c3419483270212024458f4109808602d406f80370c1e001404e93350c91041e02180270b22120c637939e81e302d406f8043006e009c307817b158a260457386f9266a1a2c32340b58282037c03c80370116010c013811f0052154c1c685b7033e060c31e939f06921a2c38a830d062e0c9c05a80e124b2035c36e80ef0eae03dc08080cb13622544500896b01e2261a080c043004e047c50d8955136625bc078898881ef009c08f8957146626dc4c5897101e306640b9834505d209a460f40ef8086285c4fe8a2f019714b408040b5804e00dc5668bd9111900de01481a9016a00d407880370c7a032c0cf8188819702d401b80f1008618f43098a090d3500de05a802903a206140258043079a03c405a80350c1e184c06592591012191c01b89bd156a04ec07789c711b2264c0418d93198a0e8a01bc0f1016a00d40659259101202940c2804b00860f3401380290356060c9cf8c6f03de15e418e8115012a00dc99d8106819703c405a80350086009c01481b301964e7c0cf8c6f0d1607bc07b8176819702d401a81b3030a012c07880cb008604244de8ab5027623443858d9a830b03c405a80290a9e0e3431d8185033f010c01380050c26060c04e939f18de17445604185816a03c431d80430356184c0c29123061906160788043069a0d2451e40f1816a009c0148005033e04fc0e981f9071a177c078804b0c7607d2078c0b5033e074c0fc8035004e001409f8029071a061409e821701e107e60138005027e010c309854f00961c3c31e85910d2d074e05a803503a618f45d98277008620ea0e9c027000a067c09f80b5006a00a40e9838d02fe06140c185df036646940fa863b156a04ec07789c083eb010c3cb41d3a5be02d20cfc027033e04b405a80290ba64d541c6419f816a00d40218027000a184c09b819f03a6174434f869704f603c20e9c029016a074601a92d90719067e0138043033e0dcc01480b503de03dc021861303a217441a98357071a0c742a7869b0c7a482402588d1080107461b98029016a07bc07b80430c2607441a781d30d2d07be2e68afc83a702d431e8701063a18ec904804b027604520e8c0431479067691b884e819702d401a8029033a152c1c686bb0e3206cc01380cb019a053c021800503a604fc63781d10619074e01480b5033a152c1c686bb006a1c640d98043035622242e880f70e020b541a78a3c8367074c02187410366009a065c0cb1a4e038a0e9cbab004d06ce0bf8185030646949db419d8d7602d401a81a9104505b62b492190dde088c2038723068611dc55b40b5804e053405a41058b9a2452079c1ab05b6009c002813f0c26010c20c85d913b2091c04a40b5804e00a406680b5071a038c09085b5069a06142e681d281c7009c00289a4816b033c25b80cd035606a42f7916b19ee152426d84cb09b202d45fc8d4516ce) (q (ReplayFast.packedGroup 6 0x474c736409f9f2e3d247c98101013e3704021809504160fbc0d0409f81163e5425f81031f263e5c007809f1f0a476c32786ad22ee1f4c44990f5044a1d8c33e841b0e4a0d9c37286c4821308943b14107897e003c14d8b31152d04067c981011f2d040e7c98f97012a07b408081a104d645d40f44101800a193c30f862b15123e1207bc187013503ce15580bb89c24ae204acf5b012a331c05d40e9800a0e3c2708a950796209c9bb866680bf017c8f040bb9eb603a45b480bb0d0a025205dcf4901760252078c7ed09ca312c07883d307f233b466484b7104e16cc57f40f18fda1764283810b0a6e2f4c023828504320baa05dcf791ed6001404580f11f2a003c8b8803f1dae007c94c8779052602ec43a40f1800a003c0459171007e432c76b40ef8526299a074cf791eb603a47ca8dc1001a005404a926d011503a67b58b691ef237047ad800d002a0254385918f055e0aec37e851b1dad038e25b82ab2571037e1bc9166817712dc95c409f87ae462a026c0050099022e04582c5013d025e55882d3096a023e38085d12409022e7a48f6b1f2202ec04b84b501d2037c7ca829b01163e146ec8f79001e023c76b802101c63d6c5dd8c8a811f001425884cb0b420e540048bd70216023c2e9858d008d03a66e08f91017612c425b80971ed63e447a480bb01163e144788dd91f2a3de414d8ab3018d038e045809481bf0014341405b800a042c00487ed008a2fe402d80cc81bb174c5eb40c787ae4de205dc09f058a3d247c88097017637647bc40bb8176027c7b58f910a263b5c0458f8500420b2437a850b09fe031c0e784e5001e0374012820b17c6037c7ca829b16420a3464682690ff620048d587ab01d2130417781f714161f7206fc619070a192453c83f916264dda06ec00f072e02ec7b58f910a263b5c0458f850042031c06e8b8b1f29037604f8f9109fe022c9528205059e135c9bb40978116025c7c240bb813e031c6458f6b1b82002c05d8f9505362f1c64640bb9f22186405d8c871ef1031e063809f055e479a063c0c71ef237647c840c79e920abc7b5809f01763e5414d808b1f0a322c6e08017001e430205dc09f19160e5c0458f851f2218ac7cb84ff254a07b405d8293017b135c95c40bb9916370400b800f21c902d62d38584813f022c9a68f8481173dac0458f49013e0b147ad409f9f222ff476b862d1f2e143c572866a81173e4404f808b1ef202961f18af4811713f42878f970a1200141ca9169100e0e347c9808b1aa244e47ca409f87063e4204bc62b1f2d02563178f848127004c5de409180961e9c324408b8c5a3d6c0f08cf30b4201a4258850f1f2e37042888ed7057e4c3c1484069800a34845f18b550d26013630c8a88808718ac7c2403f8a3629349bd809717ad00ee1518210806f322c7a191e317c500d6010801700463b346db8d051e8100ce225911d1c9500c61c6898f16e900a6002896c804f02fc1018044800b184c021803108ea17c42ff80370066009401d8493092a125c1e68029004e01e4002869703c6302c02680b30d46237c47188e5265a2202013c033006200ec2498497009212540218613265200c401d8027006a00cc2498497008e012418180430125009e01a8033006200ec24984970092009c0d491fb04fa08fa014c033006200ec24984970092125401f80290caa001401a873f00d209dc13e865880d300a432a8005006a1cfc01980310076124c24b804700920c0c24a803f0086184c0d48315047e207432c4035807606ac68e8034800b00cc018803b0926125c02380370bfe01241818043079a125401285f1004e047c01480050c2601e404f809d04ee0d5418a8697103e0c5c0a7893b18161c2c02687390eb602cc46f88e311de233c472859f033615c201dc069008600ec309869b0d2e0d5c01980bb006101a6021803b006600c41fc849e809b00cc01883f9004a11d402189fb142a28a4397882b07b900d60218031092a20ea019c0310d6200c42f884750086009c30781ab000a184c0d4869b0d2e24ec36e8033191209dc0268079176600d440f8643093633ec9ab84e700e24424096865500d2022c351921d110a23348fb88ec8117496c01884750086247c50a8a410b7228da034ca07243a2382019c031006606ac02186130d2e1a6c1ab806902d200c401393370926139a034c031266e124c01880bd0086184c34d869706ae183c0028645006a0ccc18a403f848200fa026c037006217fc8af888d265d00de01886b1006e00c42f88043004e06ac30986970d3624ec1ab804d02f6097413b806901f21bc49674069806217c48ec92ce809b250c01bc03700771ac40184037807600dc01885f10086009c01480050c261a5c34d83570ea2144c0268ae7092e10542bf8090809b010c30986970d360d5c01885f10ea21bc458d8592807700dc07e803b008600c400286b5093a02740d59251007f00c4021885e807700dc07e82f90062010c2f886130d2e47642c940378062009c0bd817d006e1ad40188043004e06ac30993270d3605a48fd40378086009c0be817b006206ac12e885e8063009c0148037012a013405a803101fa044c33f4031809a00fc01b8043005206ac309811702320e340188d1d0076177c1aa869704f60c5201dc1ab007e00c468e8029009a00dc08c838d014a02d404a808b0086) (ReplayFast.packedGroup 6 0x4547ce41f39f024a347d040939e8a3d447a58093028a04047a2812d16aa039c6db80431e9a10847a8837d03e6465476641f388422d14655851106261c642578c310dca30b20f2cc5b0c9e1ab430b8cab1596144418a84af0e6e19ea049cf4b1ea2024c0a2412995b21022049cf5102022ff476683830a122d1430c9169071a133c89c85a50db601a47a182931b6e039c0494103872a4efa080c0430202040c09481e51eca3d046118f5901d23d941188f5f1ec23d5414d81f3161e002c25b8c451b710b2611082c1a45232ca118c1f3001634bc6dc41f38ad207cc25b8c45079636e420d801721f507ce15a8c57269e213a0f2c129020637647ae412982063d047ab800f00863d9408081e5094215a40f081f31eb204a47b084bf0bce2c9c20d8f5f250e1ab43278d0b0ec619ec112823d0e7a16cc118879082533d047ab8f650ad2074c7af8313025107ce7b2800f03e631a47b041f3872207ca0f2c1031eba0e540818f4105823d847aa8d5103c90b0608181011e823d5c021839503e7074c0f2c2471ebd041e22088b6816b13548a08ab109622cd428580b48207040c0f2862f008607cc30d838f020e47ac7c782511f1208b40df8dbf05333114674826c820f040c0f2862f008607cc1c7861b171a455c6e58251020e06fa0f9c61b00863d4c8ab8f4683cb040c30d838f0c5e37647a58f87171a0f8c6e18b4903e6002c72b82511f3208b468081b882770fdc5e9412b89a6329441383f1199a12cc2d28104820f08b47d141038256010c0818f451f0604ec1c882471efa08b40df8dbd1a42320c5f6410382560404081804305ba0a64160800f020e15a417281e505920b7a14cc28d053215a43178f691f160b9e14d84bf22290b960078a4d06d2111c1e992a1081220b441b881b249e4a6c72d4107801e3dd47d3829b25323b8428d8bed25c6041a16ec1030942078402182dd0582010c007804d03a60b7e7b792d11db501360268a4d0a361a3c95942dd86260b742b489e9048d0b76317828d1f1d0b2621085e6850f0eac15a41038942010c76381031ea63d0c1c8824703673d34210857d1e9e481c203883322223104951412b820204ac7bd8287027504ae021812b020206cc7a58f99045a06ac7cd8d511ed906ce0958101008606cc6b382c18c5e0a7e7c48f69045a35440d58f8a836706cc02142998c5e3e3a095c28d0c2e09bc095428d8722091a143c50f0b0235e213cc22d1db50016002915c84e7001490b426f800a4752134c0050c7104c6002813084cf00143a44263800a14fa130c00522e1097e0028a6284a30014918424d800a437a123c005100d08ae00291dc842300145814205800a0b02101c005113d07e60028a9483ef001420741f5800a2bea004c005001107c6002861483cb003c7cf8bef1db9074e11681aa83a307640ef8c8c835308b412481a883673d3408184210a1e2fb4949800d1b6d06ae210800f10d612dc49288610e4a0a4c44141a9a51244645cd4199845a06fa09dc62f1eed040e3178f468203040c7b1813b033236e45c681008333040c7b18f410276010c0d48f5d1eca35d408083e300162d240cc8e4c8353376409d41038c5a04ec6638102833f0eb426a82dd0a2a2d14284925519ea0e3209dc84702763d447b181031ec6001400792ed0a7e397209dc13b008618b47b286ef1ea906665c980111b722fb41f784e516fe48620cbc66918ce241a0c4c00514ad04ee09d8f511ec63e740c481028323003c8b7418980863d8c0c4812d1f4106260078421045a3dcc96891631dbe155c3e5418583da08940bcc1a108261d8a0bbc4b3247612c20b9c421062102560028094829f001486f8e32828b18ac7a3413b808618b47a08f5d025a3d7c210822d1eaa35448b192771ec104be1118221048208941ba412d800a3462095c62f1f0d0466530928315c104563158f86820718bc7c641018c563d62077c3d30e06078a04ad0df1c9d022e27287ec8087010c162809480873d240218f9501163e4c6a88f6a8117022c05dc005071e186c91840439e92022c04a8d331b82002c021809f1f262bdc14980ba813f00141c78a5680873e5c0218cc701173d2404a8f79013e04047c980ef1f2a022c76b8c4d05a6082c08a8dc0811704647c2808b09de31247b540ef9ef203bc7c2812d02023e4c04a800f01161c2c0978209040a040c3ea8c3d096e4ddc09d40ef9ef204b404a800f01162f84385923d0ebe04ac105820522be04ec9bb84b716621f4c0778c9082770b3c18a8cc103d504b600781ed025a3e14097c095189a3b5c04583850e16186432483d317f612dc9bb92b9054a1acc16781e5062904b604a81ed0257079c1c286870099040604a808b020207b40958f95025a3e141058dc1184e0a6c7b5412d8116041c7b5412b800a040404a861f023a1c2c1058209040a295c32786ad03c6335c3968315025e1cd433d411d800a187c1c8923082030254007808b189a3b5c0808f95097e04647c28bfb07a6068208cc08b012a003c8bb87d3100231847b541018d5a0e1204fcf491f2e027c0808f950c563e1404a800f011645dc73641019f2e04040218095011612847b581191b82082c1f791508233040c3e890fd15b6045627a8094820708b487a41018d7602540f681011b82079c3158f8523920fbc9098d20820307b404a8b611caa))) (q (ReplayFast.packedGroup 6 0xc5e2b58d8285e720bc25b83b308362dc2178c3e3170d0bbe25b937e857318bc7eb429f9f96034477442978836205a113c8bb1fad052600d8d8a825722ec7334101896e128c58a4095802a364a01bc4312482205c30d85fb075d00d631690ac8067003c17940318062040402180370066025401a82270256052469982970ad20a7c01084ef18a62d7c3d1800b21fe362214fcd331b7e004c5a880e91f150a5e69981491b96002c61087d3100203a46308fa682933b540a48d331b4104ae14b8d33025600846ec8dc316a203a47cd412b9f0e36fc095801316a23e2a14bced91daa34cc0958da11dba005c5a84227806a010c04a80330202089c2508ed11eea3da421d802109de314c5f3800b088e112c6dd8b2f1c9d089e0188dd91ed905be3e987e9170102560198037006204040218ecd1e863d4c18980951e960784763816f1e8e0f841cb9275230e0e345388159087e46046bf8321185d05be27787a316be0abc6098e4a812b37640184033806e00c40808043031a025c1208145006602540b78227029234cc0c682411b964bd4225911d1b11089e7c791eb04461fa43f391130d520ad47c584b703e71894951416f9f0e05246998dc2812b00cc7b680951a6636ea04ac2d309ea3dbc7ba8569028a3da40c68241223a393c2258095070d00ce0a2818d04823d4c7a58f4700664bd20a2c18d05a6293423385dd24050456005829e806f00c40808035022a3d447c68f73029200da08ac035008605bc018861b006a04540a2862b1ed23e1c7c584d51aa20ecc2208f88822b00d4021811502df18ac7b486ef1f1d053e00b84ed07a10456018803507d204520a4c00b002e4c0a04ac225012711043b140379a66372201accc7006300dc04980350202010c7b380311eee3e0c04a8ed309de2d7c3d190ff1ca1025625082d3031a0904609919a806300d401b8f6700863d1404984a10202078485b8f83062600c47be917f0fde1fa2018cbe11da60e447a28ccb04c639449c993b116e62e4c0b7800b24ea06246de8f7f19aa00c414d86a90eba05648949115106630bc59984bb0292102201bc037001e025401a80930202089c007911d04b207cc5f18021029d089e113831703e71d7c62d81f3059e334c18a4227989a06346558acb04ee082c18a81f3002e00746c441f38ef230f425b84bf26ee4c0c7b841b3803a05962b4912e806f025401a84a10202010c0f08ec7006e3d4c7a1831313d206247a786a910661f9c0974037806e3d3205ec15700dd025601a80430366025405e8f8926863e3a05ec043012a040401a8093017a06ca04ac101006a024c0d984a103c2010c04a91eb06263da44f482e703123e2a04ac043001e12845f08095250a047476e8781172600641318e5a812b0e440078f751da215a45c98019012902f60078be105de0bc496580bd00321de48c98b930eea1dc443a8421083a107c2b087d3100212dc25c84a319be336c4368c5f02ca0a5c14a82af05720db411387e4836700d404984a10202010c7a38be103c23d4c7638f4303663d0c7a9839106263344725939316e606247a784bf0d52315c3f380890445024e01a81f301260c7c3158f80863f0404021831f0c563e840078421193237241058e6d16c235b472e424f849e316218fc62b001e010c18f83411b92082c5b081a11cba0f4c00e8bb88683005c1eb8bb883e700d4021809303e63e3c7c686ef1ed107ce01a804303e60d021a1c01117250d067c08f830dde3d9a18ec01100164c0a118c443034907ce01a8101051a010c178823103e61bbc02142efa51a3b6a05ed28d1cb1024e01a8f5100863d0c3778f52806b040404980351ef63d2c021800f1eda02f47c3831d05de3e6218ecd5103a63e6a177c2ef1db2008498142ef85a6063488e87e50482395c112844b05dd02f67b68391251a06ec7cc829b03123e6a01ac03501263d141ca8f67048e3df49c38d51052602f47bf429f80264c0a0a7c0171b4100d604981010086025c01a829f001e0e540a78021274e4c0c1238f6e829f003c1ca814f062e4e9c1238eda829f01e40a7429f9ace010c1ca8247053d00d60808d6700863d1c01a8f43063a0cf667580e6863b0e549d382471e990c5e010801d1c650b763588472812f144c04b4037884200dc64c8db684634a347d14119963a39b2049c1190462046404982dd1f01024e08c809300860c740968fa1084208b47b98d51062e3e9219cccab15961d143b1431f888e0c7c50f431d808604b43158f691f123544210822d1f160c5e93b91628233024c080804302323dec18b928d1f310c5e7ce8f6d062e3b646279153261e370a18bcf6d062e3ce40dd829b1f3622f4356864f120e1a5c1208447131e214420d8732862f003c0f587e50482089411182ed21b506964c785168233040404981191f02003c0d241bb801e0c5c157828b0ff21ff43e690dd03762c14111431783d207ac0f682411922446411141a597fa3b7c7b981a5055e2ba48c7824100262f8c6e441a5991607ac0d28dc88233024c08c828d1efa2ff47698f67057e4b4a179c00b1b7909e60088b5082330404049828d0086003c5fe82f104f24a340078edb22a62bbc8c78801044a004c00c811884f30abc15f82790fc90bc69468f6e85df2144176c41b0ec50bae1c8825085cb089416fc78706f90b763158f768463) (q (ReplayFast.packedGroup 6 0x20cfcfbd001637c203bcbff040d0006663819f0d0a067c0008077058a104474f800d06d910466c6800d1ced067e208819f000201dc20b84131656003c74f441780d21042209ce61001e39da208c00100ee02940a1c1431b16003c6c8414380160034732400180021a140a180770822331c3168f1d001a36ca208c1430002331c03b82c5061f317477a414380021a140a1800100ee10446ff800d209a13541874411998e10440a180770c5a412c0068dfc8823050c663807707fe103c073822b1ece4e4c0b0856f0f3a0c4c6798b72881f377c0068ff882874d8c663800102861a1403b840f058a4052207c00d01ce37ba0a1c0010d0a000403b8143081e382c0738dec881f01dc1ff800d0f3a08ac9c98f8119e60c4c0b0928e82870afc0758143081e08ac6de440f80ee039c1158db8828701dc006822b058a3d5a000c0770002050c772800f00163c140cf8da68287050c20b800b082218b42074411801e4ed20a1c1431dc6331c6758b9e881f067c6d941438286002c0078ef500d236a2161cd251fa1095e1158030840f46747d640018002050e9dd81428003000410393632701081e00081cf05b601dc1ff8391001e081c7e382c30825081e007841081d70584207400180ee00040758ff91f7a002c0348df081d7003c0068fab00d2373a000c0770722109c2178001031203ac15782bf03d207ac7e8909704ae002c9c38e0b0526081c26b815701a903ae1ff822b0062058493b910a80030ffc0008fd1213a4264881880104561ecc018856f24e1000611582bf00ee00041ff803106264e4c0b0915316ca1fec79c856723562dec5bb86e101d510be1ff839105b64dcc209442780ee003c213842980d2039a213c3ff07220b6c7dc82bf082707dc9c98031062605845b2440f8ade442a03bcd6700ee103c5ad84131c7101de6b38077003e103c31692971d25107e22383f0883b276c7c0441985462be220bc62d1ddd104e03b862d25a2391a208c62d26c63bba207d2ed00ed1006393927a8287050c49043f58bba2b2c0c943f18ade2b2441990fd115a2a1a1b3c0e50061069e0fb803080bb01740e4412f90021fa4110828f044a069a03bc077058a0d9c0978cc71ff10d9e03b868507e22d6c1b343f180ee0fc45ad83f51df90fc603b868527162f240978401200104be03b82c500ee04bc1f88685198e303473b43f187e204bc3bc8837081e249c1b183ef07c6111c7ab8ac92029103e6638ef4825f01dc342812f271a249c1b183d3088e1034342938d06c6111c1f7840f08263a142088e4c882700446f78db9082315bc933931d0251103e6f480111cfd04be5e483f10ef22094097892706c60f4c223912f0aae4a4445a412f8eda43743bc8837025e3bf2206c4211855102e2238ac887e301dc342938b07e2359c6639373231d0fc603b8685271610045e483f0880301dc1fac61d05d50fc6980918f057e359c81b416f845a05ba1f6c34906190f9e13b939687530144535427184e22bc21c4c4911bb50df61b8910e86bb16bc1c442958a920ea2145c42f09990826248919883cb17bc9b341bb897e1e420cdc61d06b9050e1f186b1182e142430340fb96762b22072cac924ce20cc041c24121fa467a03bcb5b00ee0ffc1f3803107da4e4c18980e5010638d49818ce30022082c6d1408381064c0c67180130416362a041c019248634540b08775225a20dc3f48801048201a462d91690442454c06182251fee29441ba80fb01063fc45618fd281cb2d149c980e5198e050c71d8ce30376082410582930536457c5488e4482872d14981831d19c607b410581e506fa4a342f680a91b5e1d7408440e58626039466383f11d424a347628143002601a46cf4143872a2c649df8ec881cb00643ba81610ed244b44008aa323560904125824522a6066c0f381eb055e4b2414580e509ca14c414a83cf028619045bb43f187fe345408a8ce3041636440dd82930536366c6518cf314fd0fb603b83ff07ce00c41f68e611f76345477143ed87da4e345f68d210a1e111c1f88f031c6e3c042b7926702520214375910a87e300647428e83255e2b221f6c76d0f5e0fb47818e370ade0d7e1af812687db1dd43f48221044a45fc89682410ef220dc1ba90391a2a39fa0f2cc551b51056e2ba913880ef0fb428880771f562d1460b83cf226a3ef41e98447185610847e281e5131d01de1f683ff07e200c4288892706c60f4c22383f50a22445c1b18bed1bb632ac2888b45088e316c565898f062a12bc268815b116a155c204807716190fd68038c170ade499c7fc8d290252090498d900087e30fb41f7c3630a222d146d6898e87db0ffc1f3803107da048e034812287db39d47798d15200d0fae1f58d8f0032369a1f5c011002638e21f3c37d07c301442f681550aea2a0a1eec56b15d2225c60d910a87b70154002403f807e09821ecc21918510f5602a814d24c10f36131904e830b1de441290e1030a43921ddc39504990ede3ba912d100249f20e8cb19053607421d7d0dd07550eb620d83ab8cd22d0c3b143a3842e47f21d0c62f26610e7610880308737080c018438790fe375c22091a28707122c239437f98f634821b6c62d1b390d9e9c693a686cb18b479743618a222f5a1a2cb8d07ee1cac855405f84da0fdc02f42ef84da0bbc6224341a1ba35fa18fd0ef1801) (ReplayFast.packedGroup 6 0x169c2bf4457982a0a4222ad3751fa511465d5838c888710e45b5443fa62a03e463c876e885f057c98a442b900222bc14892c50e450afe15f90948853044c2838c74884f20a441b8825078910563158e7087eb144c0c683cd1f524c521f7c62f1f590f3e24b8d5315cd0f3628984b4878f007400b8d8a87370abc6d8437f84461aa43f343658ad644921b1c0530e61020e3f4822301061dc21b0c4d50c36446a16fc433059b132c1f240578ca2015c1e3842b08290986028843f257908be0c48de883ff2d8c18641fb998e07ec07d862d03fe003c117801525f218b400a800f037e464c112841b08421d8c86a422f87fe00fc13192ed1b3907fe0fd862d01f60ffc01f84271c16427400a92f883f70ffc01f81d500ee03ec1ff803f03f607fc81f85690686098c74141ff87fe00fc0fd826303fe1bbc74241ff87fe00041c8834303ee35d20fdcded0dde37ba0efcb97034d075607d83ff072207465ae81a68357455411841a58afe169c09b4167834a1d8a07dc20307fe00fc00081d501f637547d98167000200346638fce82cf00041ff803f1baa005497692d1221a39ac77692a11fd503ee1ff803103aa06ac0b380fb001600041f181d1253a4bb40ff84a683a340b46a8872b205d03ee1ff803f0002379c71380fb106620dc87e877b25dd06ae0ea81ab03a2002c0ef8015076d077e00081d5035607440ef82631cf9077e005800107224bb40088b19031240ba0e8c3ff007e00041c88de71c0a4eac0e881891c4906ae00083ff007e07540ef800b000207ec0d5902d25da07fa0d5cd51045a4a7481781ab201907fe000902d1d724b449508f3283f70004253917f253a1fa4941900c83bf379c7028e2327564a720eaccc707fe00fc00081d51baa3f3c00681df1fd24c446688e6a83bf10845ab90db257d07561ff803f03aa4a340b881df07fe07540b88001007e4eac530841b19c607b408480a883bf000471191d325963ae20eac3ff007e000470281c7211a07546688e9a83ab00041ff803f063a38120e3d2d3055e13d20a2c72112060492034c05504c101360fb8042807f00fc342839a807f2e34026803f076a01a41e68e8a80d3013401f80691ffa05143428fc0828b006c1249043001e44b2034c04d007e05147e081c700d10516026803f00d2047c0a28f0903f6410c931800f1612418a034c03f009a418403491a881170abc04540a7855e312a026c03f009a029c0ef862d03fe1a1401f811f000207548a441ff8d0a3f920efc04d007e08ba053c04d007e01a40ff404d814e01340eec00f033b0edc091c1df03ba2ba2026c1fb007e422c5f684e5009a348c0ce9086809b00fc053804d25623a62026c1231fde3c5c0269088814f07ec16682df001e029a16fc2df007e0d84034902686c300fc0fd804d00d240a45f684e520561e643758ace85bf07ec068803f1df24c147988a5b1a450b3601f8069201508be3428fcc83ff1a147d841fb971a000401f905b210601a481181fb0d0a3f820fdc001001e18b485e92d103aa3caa01fcb8d007d07a602785a30b4e498201fd2b10d0a00fa0e3c1ff03f607a41678b53054e071a01fc001059a00fc9c88069245e00047e18fff1d1a003c1b1403f859a01a4917811f00020b7c7d98e6b1fda08bc7768fef007e3faa16fc00f05be0d842b78365149a146c2238c33081220cc3d890fd115a049488189030e410d96007800106ca39f49688e4086cb15bc00780011a2a3bec1b1c01b06fd0d8600780011d7e4bb481942df80020b7c1b093ad1cf90d862b7800f000234842238409225e20cc00d90fd115a4c4c81842e5a5ba3c2c77d42df800240cc31690d084631d141188680859b01a4917811f0002424c74d9045201a18b4848822f007e3c62117c2bb01d508361668027062900061318000814b08340e4408595ae19f203ec22d1bf1016e63c915e800322ec00080a500fa0294000805b058a0212052c0a500020b7c1178b5b1ace0d92117c2df0002359c316822e85bf000402d82c505be2d6c77c42df80b60b140008ffd20161a146f2800d25c2359c8144123a6c6410a042c62d1cf5016e66380011176016c0428d6720c1021602d8001117646a400088bb00b63a2c5ad88bb1e123f04821800f00321dd43f48e6d04420b9482e407d9ace3ad202dcb5b000222ec02d8d671d6a39a471f88bb00020afc57792d3044a0b7c758405b91760004217805b1dd60fbc00088bb1ace3f9422188bb000214449398b6d06c610a41fa9121055e0a4440087750022042c6e9405b840610bc45d8001076a016c03e8b5b1df2006c3ba8801220e440c4e188f11e5901f6217805b0626048c2888363079e0fd489082af05222ba440082410eea079c042807d0082294202dc8bb0002003c0058f171c0600fc1b1805b07ea0d82217c22b000222ec21784511f62359c7f78fe488a322ec00c84290eea4b844008fe50522143c15786fe885322ec2148fcc885f4d8c45d80310002359c00c842f0eea1144913442f917610bc007800b00d2380a228c0190ee21ec445d82bf24e22c642ab8a7f2189110e3168fb0886b00346e9442f9f62003c805436b87be0daa213c00b2765105e31682c288233c740078eee86db398c0078e86840f4e0c5cf40019ace000202dc51107220d843f688f12286016a0cfc19f001e00346e7400196b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2482c8f690ade07446f9800b002205b20e8c00300263a24014904f20b23da42b78d332082003c68a8f07041a0b1c0858a670552208c19684b71646106c210876320a5021e21b876280c73024305887e804f000c00990510052413c0138063001e084482040638026000c82c8e8903a237cc2b48063208205340438f0702160b1c1068aff1bae0aa425b9191138a2d62043c01924864b049a9883720ae414c20382371389018e74481d107cd009e82c8e8920a2413c0e88df3004e003c0434027a0b2413c2b48e891ed205b468a8f0702162b2c1638027062a055c57f84b700c6315a0e8c569001600445df8779225e1fa4457884f106e111c15a8407096e106c1e59041084202c4829416d84b23da201bc653006d021e699904080c7021c8c440138006018c756816d072a20540148e531d4615bc0b887b321de049c09286d51592172423b80131d5212bc0c48ea6802715bc00987b7150905b6675816c838f1ec487e84bc82db000c0318ea51d5a364c0b68ea30ad2077c7528ea30ad200c417381d11d2e034471e81c702e21ecc88981250736240c9b441d185ce3aa404f81c71d4d05b60018063072607dc0b641ab8a3e1bf20b6cd930016014c38f8ccf1d4e087490784370b9e1ea40ac858280c733ac031822b02d9018e001802902da07440d5803103aa127c1f484d5020e018a12cc7710f620d7a0eac56f03a908c60fb8051029a08c4453917d0afe17e42d187a884632d8c186832706f60ea20efc14d1afe4374418822102de101a075c1e100620c4c07541d5a60605c43d990ef095905be20d8b3881d7035c0758161055e4e145b9416d99d6000c0b6831d1c1d05b60ea8003005206ac0b6800b093e06ac3778e15071e15a40fb803102e22d043d984e524e2049c2178daa82db15a40b78011177e1de43b6912f07a21fa4457884f106e111c15a84070a561654058816d0642355a0b7c6ef1c2a15a4981816f003238446d5818d04824bd43f584470e86196a0eac00303a30c7470b41ab863a38320a2c76d0f5e15b4497810107a1045611f884d01bd020e1c08a5522cd01ee11691e880c7129413c4013a6d2440a001c0010026000c74a8e8d117600fc7458d8f00164be41f58c23117a32ac743928d18d23a3c748926f00f5000e00988bb00060004663806320b64a3414690648007004c45d8cc700c600fc0cf8083022a0044000839123a6000c3b6877926a622bc40d87af109e2cb40fb80312722051208ac0131176331c0418011007e067c3bc90630722077a041c0131176331c031803f033e37fc6fa928d1bf2185c97c8c6907d637ec45e8cab00f7316c565864f0355018e01f819f000241346f8904500224be482140138002018c00980fb11763aba009c063117600fc663814300f64a140418391002604545f081d11c7d04560fd8e3f1d6622f4655861918b62b2c0e383151d62193c39a823081070e440e88d9480f73a646c881fb022a2f8471d4013802630840414063800222ec01f806301f60c7470c4063863a22ec031803f03aa003c01f8001072245a462d81f70186078401883130ada05c452e87b300f61dd20ead39b198e380a031c03f00020e4412c81d5001e130400891d326a61de43e9880110ea317c25b829303a2430c15080d500c601843b141d5998e0752260c39103a2388225ed111073715b469182910736049a03dc07b024d12be1f484af1d2d0b9e14d8d510ad631ac75382e7096e041c74b4279a16209e470844bb8b52111225cc14d15fd12be8bf877b032105be116816f0fca474c93f8e1505a636aa256c127010e1022253c87f0a9a375a02cc05907262cda252cd5122fe384c8e987e889472d4485842b387d63c3c1598f04893f003c0058e0085530aa4533420d82160b1c106449d917600fa24dd23504dd12461ca81f887bb15bc1ee448d82f604da244c3bb00b50b3e00782ce890f08b433242cf8016381211bc225046e08f416787e4890b1dd40b7447f802e11ee5b78475877e2f0a233c00f0016380a205c41b1539075684581d520990f9e6998df28653219467f405ba596016a12cd0bf01f641aa02dc32926ca016c018848503c20c4c23a824d001e09644f4856f242a4e440b8862b1a8642f488e8f2a84b3003c5b081ed04b242fc83580a91a360894867817121de0dd21eec40b01610ca6965805b26ca07841898329242a11fa194d36500b600c418981e1065215b423f432988f61214007936500b600c45b081ed1826096466183dd26924474027921f07ce0ca4167815725b6459a1eecc13055e013c23383dd267912169b2805b1d8e0c4c0f0847e890720e4400447f809e27a4004447b80b64d9423ac31303c2013c0fa8009216e27a2233c62b2191116e0f089e884ab13bc772424f88b63f0a0ffd1251fcd016e8db81ff269207dc0a68393223a016c23a41ff84b2330c127846702f607fc12a8b290c620c548e08327249511d60a688a716c611a2237c0d50b421d8202dc46922fa15fc2fb85a100b63022236c1830afd11ae2d1807088d30c3419280de88cf07ac6618bb10f2a0d443184465852220043fe90ef21ba22ac2048407088e0c840588fd888c343bc0b8445f907205c20a7d38f20c2053c6fa41ff82f601540ff8ade8653005c0108db483ff04e419481fe8293052400880151cc1116e07d8fe088b3) (q (ReplayFast.packedGroup 6 0xb401b80030232112c0098ef119522f9c2b492f5081204a41228833106e43f43bd8291051e088418c87c08027112c27781c517be00c42ab8051029a004c4534119805a000c7f38eeb19ba08c401840339fca3bac3cd82be805b05e408c8033005a34cc1b64119805a003c019800302f2075408c80eb00a6410c22588151ece41340f5d13324cd0466016800f02f20754822802d001e05e40ea8033000600a4821844b0c56412c6828f0509de2f9c826405989de348a016c059072a00b40ea81791d0e00a47458119048e3a3a02cc02d0066000c10381791d1a3a5402c8e8b0ad218ac6aa81eb1d25081e0168033000605e47468e4f00523a2c3158e93180a07ae6828e3882f333ac019402d805a0e540f5402d806600b40b88003003a075410381792089081e0198171005a000c00e81d5040e05e400e8779106e410c22584090ad241320bcc779104a082c6458be304d605e41a782fb0e89081e1c9824683d7091c01641e7889600743bc8ec11a3d00b60b881e700060074019802903d64174225912f0aae205401884b509ca18ac016906f07ea3c320f3c17103aa00cc001802903ce4114832905b045a112c5868ac283cf00a4103801d0ef220dc9a981e720b9081e82381eb845a35b43f49133043d079e2258ec106210756699803283a3110468588b6806700cc1158033005208c20d9c44b0365037e356864f0ec619f45888ad7066e037a0b5c01707ae2ee464c83bf1165025e30c84d70e161b4c9bb8c728067000c0198097033e002c0b5862b01d237f20b5c033012e002c6dd8d8f033e000c6fd80291bea05ac6fb84d5020e37e41168dff0ade0b220b5c44b038a18ac6d38dfd031a09049338dfe829f15b4164410385be268204bc033012e00c46dd816d1c9e000c00e8779104a00c47b881031ece07540638f6d096e18ac38f83e51ee5040e01b8030812f00cc001809702d6363c0a78e8b03a23a3400b876d21ba079c7438c990842040c74741d188fe363a0b5c0970066000c0b5814f1a0e35b441b87e922fe040c0e8416b8006025c019814f03d605ac30f831303c24e44384414f82da025e0198003012e053c7458d8f002e11ec7468779104a081c8e68e8714e604b474742078eda43740f3d17f01763a3a0a7c0970066000c0f38207029d087622583d70819081e6838829106e209410e8207089600141e2904c840f08746b687e90fa6341c43e8825003a34b482f90431932031c103849b20b9087668388371bea00146ff41e7812e00cc0018d071ada20dc3f4917f0176074682e800520e1053e04b80330006341c6b6884f0fd24e446c1905b029e1b7c1118d811e1105ae82e831720c9025e0198003012e363c0b58e87002e1db464c90dd083608848bf82250ec63a3a0b5c01700f6074204bc0970066000c0b5823303ce341c41282370ca2185c0efc21d086e077a11bd047018e1c7c31584b707ca41ba119c1eb0005079e0f38df9010f35b43f48221044a021a0f3c22d003a47a20b5c361012f00cc001803702d6363c7488e8d239a3a1c00b809682d700cc01b800303ce41146fb83d720ce34c400e8d071ada32b4412887d0fa61fa420d80c70ca6081c8328053043a1c7c3d481570d5a185c0b5867a840f08b46219289084a06e4174829d0d860914125914483cf341c41281e703d6194c1038053043a10dc2ab8d5506720aca103d04703aa41b20f5c01d0909079e6fd865d1be107461bb8e8e812f2fdc92740338006025c005803303ce050c0e88d9503d6366c04f83e91b32365c8bf88390fd107ae6a891031b322004083883909aa365a0e8c14300160ddc6cc8d5103a2366a019c097001600cc0188377086237146a881c11b8d079e04b800b001e000c01481e703d60fa42338a7f0896155c89287730c5609040b08e0b031a081a0f5c1eb059e117c23341eb813e002c119844b03d61894116840b22c908ce0058e1b09c208b4894862b05264ae470f41e78016003c0f382331c1235440968e06846737640f3420d89aa041a0f3c00b001e079c10682cf08ce38242419102841b110445b84b7041a389470c8e2722062244002420d841a112c6358c57053638ba106ce2114d238720f3c1e7173207ae22f8e2283cf19546a8917f173238943f4844b063d025e0b88097006205b40188e5b1aa239643288377086e0874728823303bf1ab419a416d8726077a04bc171000600a40b68097260505b698180171b2e117c6ca40978042005c6c3809702d9077e32981f882e305c400141d5897e031a0e8c4e10c4a446a0b8cd6d02e105b63158d9c800b112c5644003800605b40028ceb1f7d03ae1ca8b36800b00140b680031ba203ac00682111f9503ae001816d1f7e374464f9302800b000c0b68fbf1e8e3f7c6e88c9f260600347e580eb1fae00141f484d500a63f6c0838fd51fb215bc2328cb3055e22c43bd8b3e81d7000c0b68fbf1e8e3f7c73384a10ada00dc7ea846501d62d041578ee909ca07ac07e824102be3064111416d872207dc0b6800300023f0c7e488bb1f8215a4731803f1b9e00c40f08313170e2e5c1a187b50ef6067c093822307be01fc1208a5d263e079a0b6c49d072207dc00080031176093c0189399000622ec0188001049e331c5ae8dd31f9a0044013c0e72605004e09c834b08d1000e013839503ee000c0098029209e) (ReplayFast.packedGroup 6 0x15a43178fbf1fb61aa423287e703b6088a0bac62f1fa903ce3178fde806b01e401a8036816318bc851408d862630fa01ac0350caa05c466380b101e618b4046417189c21cac8df81c1055619041ae86d6811b18bc046831b213d023612482230fce43f49b18629051e2ba414982b7039a0894046831b2145023612482230fce22b43f088770fc61e2c00d872702ce1c7433286610ac615b48a58481118e232442187c9089e05d404640f38c5e0c6c82740b18c5e00d4663831b214d00d631780b1198e00d431780b1198e03cc124856903fe18b4976812f1ac2357c0b390ef222605c20ffc62f0162331c99840f38c5a42ea058c12b0c5e092407981ff0162331c82890ab0446059c3f38557242243f4147829300a2229c0a6880b027102c60ff862f215e0f8c1d884d909ba0dac05841ff81e618bc12481ff184615a410392ed025e059c87791131aba356c0b8420782ce41520ffc38f198e41640fd81f71f1d07f60e4820f075107ee31491bc8277085409d41f38bfe0f3a0f5c5f904c107560018412831b000c644405580aa47ba0c2c1ad03f5058e02d8fb282b31224001414987fe00fa095c2130831016e02d80028253168c073c58304ce15fa058c98f0a060f2201bc037000639840588e6b000218da058c003006e39840588636806712dc01940b1806e0ed40738037016239cc0018e6107fe15a401f814302922e4a073c12b1cd102c601b8e731176308c734403781ce00dc0588fe10252089a058c03701ce04a47eb83ff049d00de01b800302523ebc05881591f7633bc1ff856902c63eac01f80771b9a00445df877123d244b43bc918f100222bc8888837051e1c8415a81fd080d058e2b48625038213847d5841b080e4a8c41940b1806e000c0948faf0162056645d8fb0816300dc0018fbb0ad23edc0ac8fad097e15f415a8c57084221242238fb521ba22ac05841598252000c01b8faf18463eea08cc62102c500de0948159006e3f7c67c8cfd0d760924976912b0fd243bc889811902e315a497a8407056a486422684490b2a14ac1cf8a7682b322ec07381591fce080c0188ec722561fa43f387b3222643f467f84b700663f020acc8bb01ce061410180311d8e00fc0b8819f082e11540ac851b083e29320c2c8bb0036039c1018ec7172505c601b83e30e5505660cf936d173d00de094803702b23f6c7ef856902e23f2c25f857d056a315c20d84211092111c1d78fd882f315a414c4171825205647ed8fdf006e15a40e88fd902cf0b048954159806e331c316816702b23f447f984bf18d2315c44382c282b30ffc00d803f02b205c40cf9363173d05661ff803f0ad2080c5268b9308c600c4223819f02b230044188d7e82e315a400d8b9282cf00dc6638ff51fa612fc1c881671fe22c041284167a4ca3f4a0b1c43d09ba0eca01bc129006e3efc45d8fc0806f04a401b80291faa3f3401f843525d900de3168129006e3f547f29363169a3baa094c0e700063b0c31780031f763eac0b1844b0ad2102441980030c5e18ac7dc812916be06cc62b84e509de12dc1f88ee31e8207cc25c807682c7000c317812902da3ec2094c0e700063b0c0b18003005204a20b1c0e700063b0c0b18003006e18bc7dd8fb71f62112c2b4913e825318bc1f781291f763ec425f844b18ad058e00190d8825318bc7db4125958e0fcc1c640e79bb200042508003024a04b40948faf1f963f64124801b00523f547df93a7001a3744650855901ce0abc28987ec8253000c317812900523ec2094c003025a18bc7da8fad1f7604941ca8173106643bc4568fab02523edc659856f03ee3d02094c70b24ee10aa092c00101fe18cc7d740ff8c5e03fa08cc0291fa903ae12393a71fb1039e77680011dd1039605f91fa805b1e1c45e8166804f003c0c240138ba60652001c003005a004c731802701ca00a47e0844b0232039c0758051006207ac7e44119805a004c0148fc101ca009c73180031f92112c08c8dcf17c6090493388151e85046610e812d1f890396016801301ca000c0138fbd1a6608ac31580b51f8d03960168013006e3ef2013c003005a004c7318fc3004e3ef40148fc108963f243158fc701ca039c5f38d0504a90396009802d1f8600a47e080271f7a000c0f38e62804f00b40098e631f86000c01b8fc108963f242b4862b17ce10247e384ef106e3b943bd8a52802733ac016801300060f1c0134013802600b47328d33002600b40728e650052000c11580b50829039601680131cd6004c0168e65071e00a4734800303ee00c42b58b4109ca13b42778e711c6a0b4c0c6843f0482055c1a08222802705c4001802d00260464014833d1fa63f3422580e504ad046608c833d02e10466016801300063f4c7e780291f9a112c5af862b0ad213bc7e884091dce33840c64033824a0b8c14740139a660464009838f005a000c01981f700620fd40b1862b1fee11840024033802608ac01681190026000c018803309aa02d43158eef1fee0f2c0b0856f25fd00ce05a803282330d84009c38f000600b40098fed006e3f8422581f706cd004e1c78003005a00dc0fb803103c20c4c7638013089630043b98c3510660e243d890fd222229740928291051e12a403f859905c207fc354876a802700dc0168003071e004c0fb8ec71fce18ac7f2818d01d209041bf8fe28027))) (q (ReplayFast.packedGroup 6 0x66c087907520de02149a09060821f00ac11d82ab0336358c317862d044a00d4087811d039e06749a0800d1c51073e71890bb001a098c7218eca823b18bc316802b0476089435d81ad006a425c84e907f0ad2090c8b18aef0846076c158876b100a1072087d089214a387c131800d25da3ad2046d0d1011a42ba058d091011a41e2042c62720960214820408d823a066a042c2eb033500b630e808d005a021431790ab007e098c71282131d750216058802d03fa089c087862f20a2021439d90650e4e080c0f08313087630fa087c08d03fa00b4058813b0c5e089c06f810f048a155c0b78203215105be2108834821f073c7c3803f04c6370c00693ae81bf18bc8dd856f21de06742038409001a10842238e231a4242a2058c02d011a18bc84f803f1c32098c00a800d224e3aba016c1fd044e0234058802d010a037a079c73d0cf9037e06f906d0842068c316862f105a20dc839905510361a141318dfb1d220034539924307a60da478740df8ad218bc0ce800d01be03cc0a68d7f21ba20c4110816f034503ce6e3849d1f15037e8d991bb073e43bc0d1402d8ad2037c11d862f005a492c20d857c805b08ec25f826101e600fc01640f39ed20bb48ac40df897e09842b4914f0c5e414c3428df9002a003414340b1811a07f407985e50526037c82f828f0ffa43748958eb304c602c206fc5e5052608ec25f810f0c5e037c827410f844e4adc13c911481e7023431780f321461a141318e1d04263aca079c62f03fa023425f810f209e1a14131824b01e63a2c006892f0466010a087c08d097e07f41138035256e010c12285570d5244546b787e705261c9c89581cd021e3ac20fec08d03fa087a042c23b0ec61ab43278084843f18bc857868504c6389c1098ebe83fb023414881fd047618bc141821f01be42e2141c23b01be416210fc23b18a2052c1138867043e0534028924b23f6106c141857d062a155c290421f8476037c7c741fd811a0a4431781fd21721a141318e2f1d92084e00692ec83fb18bc0fe907120b2453c911868504c6155c7ba8213114e05340288b8283fb18bc1138867043e089414c8fa3216a1a1413181fc8533453c2ab8245229e12fc9329214843f18bc14c90b50d0a098c715821f1d890a668a78557048a18bc90a868504c6372c10f8e5e852318bc853868504c6388475b80f3001a449a13cc04304b3155c12240df8d2200b601680de848b05340288b8f114d089e15382390399023609d82590c5e18b4122803504f2423c846909120f21c9c11382a70e76080c85b81e10119089e09581cb039a089411a82c90e9a089c85b42798c5e00d40d6856904f20a4c1219047209241043f788af196509e62b48035039a0894148904705924122113c279044d0a462b4862f0c5a2bbc11081db05761f9c97a86a9088e426483e8a4d1e350966317862d048a00d484e908104c600d48268ea10492276c85b825925764492121c569051e44a440087fd21de437445581a30812088c3908477048646ba09dc23b02761792113c22710fd09e628d836905a24bca122c035210e18bc83b904304c63a649b182791e2e09148424279a116059c4ed90b6821f21fc6eb814d009e04ac6b182350302459c08784e30b4204e2136c56f22c509862b482b50d52213c3f3880325dd03ce00d80f3007e3a8a09dc64f027509667508f1f26da3e0a12bc77b22dd09562ab83cc849f135c922424b807e37d2122c23b005908de01a847884672abc0fe42319176420a019cb97236615ac3da8803006508a611a81c881ef096c07b4227842a45b46eb421f801a390a109c12b0c3a08d40fe420b809e10e452242078c52138439591bf055647920f5c44114bd0706604937d10fd06663148c8680db31f431481cd00da44020bac6d511220a3a0b8c4d5188900d66ec803482771ab458840ff8046007c9ac40f3803600546ca40958036025201ac0bb01e606b401a813a81e700a466380f301fe18bc0b890b5214205e4854417182e241446a8834482e30fdc395817081ff331c079862d0c5e05d407f90531c2203a400a84a282eb08b40ba81c101d2106c85d90a5258642b20bac1991c2635446f9405f871e017c004417184da106c1c7824d045a05c475190a721464a2c393876682e30bbc1ce413b863604ec663817507b605c209dccc7027618bc7538f2526c6414a09dccc7027605d631790a8827704ec66381718c5e42847c481fb20a504ee1c5812b0c5207f411a8373071618a40a6805103fa07ac0be82250272155c2bf82210be243740618d7f1136417207fc62d0c5e42ca079c1f5006d00d601a80f30caa05c418d813b198e03fc105862f213e42ac8288f230e4e04bc15d90ef05222bbc3fc87fd045221dc43488ab23be1c84202865f0aca254a07fccc7027605d4317820707b64854109904f214603fc7904213842607ec76a80ff1f15084e82a8f6919662f44457420fa1de444c2038bcb0569081e1c58206827704ec663838f049a2152105c62f215d025601180948277331c1c7813b02ea18bc12682078c52073c7518ea91d1215a439381fb1ade394c25b91f5029a07f40e180d483ff18b461d4175998e0e3c0ba82050c5e429c7c781fb20b105d63178eac81ff0aec22b8cb281e703cc69d803681e7331c07980e9039e18b407f8fdc81e7331c07982b902ea) (q (ReplayFast.packedGroup 6 0xd4404d413ba2ca3ec43dc900a8213344c818405f8c1a166c02d40419d0a095c02f8e77005239ec0208391031206ea020ce79053239f473a805f1cee18ac7418109096e12fc141804123e64ae2020c05f1cee0a6473e8109097e0a0c25b8e79005239ec73a862b1d06095c95c870b0526078c13587630082106c8fd81751c99042614c8e7d1cf200a473d862b1d06095c02f8e77056a211440d86ad02120a0c29b83d3074a4c840ea410984ae185c73a805f1cee00a473d86bb027600dc14d810884af39fc12b82991cfa0acc01b805f1cee00a473d93431d090ace02f8e77005239ec15b8e7905663a1215bc05f1cee00a473d8421193235a46c642579cfe0a6473e805f1cee00a473d8283229e15a4742405f998e017c35d8e7904ae2d2a02fc2830052017a12bc0e90505017e66382991cfa39e41c78e7b1cea017c12b8d8d056e00dc0058c0503ee393212bc2991cfa13bc1c58c4507ee00dc25b829b19261ddc42288690d8e3a14381872703c639fa02fce3700be39ec12b8d8c856f0adc73d42579cea0a6473e861b1d0a095c107803684af331c12b82991cfa002c17982111c990ade14c8e7d041e3a120ddc28303763a12159c1bb05060a6473e82ab0056179411293411cfd06ee14c8e7d0ad212fc8a7857d1cfe106c0dd80370bca08ec14982991cfa492c73a8a651c9906ee007829918d239f2084c2991cfa15a42be841b229e39fc08481ba855f155c157428385660a0c00180351d010ace01682c51d010a0e74e82831d0200b401b82b1801e06760ce801e855f089c1224299800239e414c8b4a85430e5414ec189012d0a6614c8d8d1bb239dc00680011cf2005c1ca82471cfe00a49d38e7a8533037471b8299006e1a441128d63052644a473a4299825a39fc1168dd91cee003c0008e79004247a212bc01704ad0a4613f8bb4850f0bd46b54283858a000a13cc70b2572220c29b89a90dfa0fe454f41e9806a38020a8c021003239e206dc0b7009e05ec57380db133611740f4815084c3019456b876284b32d1c8bd8bac841f04bc2b4820e84af004473c424b801e095a11ec62b200902ae11e8ef7049609841878ef707fe02ac311814904c64e3404240ab9dee3be41308ef500023bec77e84211e0615a412c80ab1dfd09867718f031dea3bdc0008efb007222ec77c82591dfe06249a18efc84b33bdc12c823d847a3bda12cc30f18d23bd211ec23d049722ec77c423d9e0600046118efa846f007464a4019803a006477b421f87ca0b34268838d08661c5a0ecc00101f6408a0dfc0171bd5067e4919008828f18ac81f407da5d63a1200fc62d028e007c00088bb00fa067c834906120ea002c00a8165037e08b4837419f828e01f40058015003e22ec0ec87750fd2067c8958e8a83b3098c00f419f803e051c03e819f001600545c981bf0ad2089411690710f0e118a0cfc001072206fc116824720c901f600f88bb007e051c6ff80011bee092c2b4862d1bfa00b40ec821f1b1e308c0cf816500fa390a0ecc001117600fc6fb802d15ca4d6c95084e5033e4bdc6d341d389c630220a3c01f005a02a61318036803f007c1c9862f04b208dc007824720a608b405481d923d1007e3178259046e00b48278261074208f482c870b03a6414c135800f02ca005400f8df3021603c410c82170552051a11ed0590ad2415425f857d229e106c82987631a16089411e832900c63da2130c62f209e096411b9051072a09841d0818903a6414a130c62f20a20e54827825920b208dc0079055048e414c1168401163a21ea12cc02d0c5e3efa12bc24d006d03ae00a8395005a03aa0d1c00f17e1040e90f90e707aa21fc22e84ba80a7014c081416582ca1de43ba81a2849f02cc51c41a3888e20dc3f481a30755090e0f081e901b615fa081c653020508ce1a78cc081b7014405b847101b5087e00d931884270a4c20d817483fb013c69f40238046006c75341f18c5a18bc83f41cf8c4604ea0d1c41b034504d686e883111560f72098c349014b0c5411a80a481bf0a4c5dd408f838e1dc2016c02d000200d4047862f01be187409840dd80520372098c62f0c5a023c0168001026a416482b81db04de1a443299053044a413c06e842104da04c47b441358162023a098c215044e0e54126803b012a0f8412281310af21ac41c684ff14850176004821500b904c632286471a920fe41fd89d708a103761ca8009079a144c06e813517ad03761e68ab10a26037490241038e3e040a087c39503e1023e0168395049a18740168001006a023c316862f1d2e4204820907f26c602541378f1520fa41ec08783cc812b04c404a408f805a0004047862f1be63a240ed826f0ca644ac006905304ae413a04aca7f11e2093c2e685a7157a1612047c1cf0c5e18b40168001012a46ec3ba800d1c2a364c9b181db0ab236ac32982af0a262ac404783cc83b70e5433b41cf845600b20cdc00104de3c92098c39514fe04c41274167803600546cf411d86b604fc09b874f08b1007e011801f1e0d043e2ab816681bf4104058c61d05b100b655e802c811b0e4c63f8008810b1dc49a8876c805b00b4155802b04760214316808d033641a2046c035005a0aac042862d0c5e02c4015823b0c4e089c112819b011a42f486680df08423e7412c9162810b00b4316862f005608ec11282ab006a) (ReplayFast.packedGroup 6 0x3b402240d38c22026434b80b7014e2a9c37d40b387260e54308868b21c635d412740af8132439c12d8007016e0274053839500be0e4409982d51616094c3ed40a7813201941ca805f072200940538079016e439c069852305b632dc50789cd11ce11f4057878f236a20fc07c8a350d1602cc51540f98b8e0cfc8a6862b08a5034e06980a6819b0d4c06680fd02262aea066c35906a603d2053c103014e0264308810b022e1a6c35980cd06b20d4c62540cd82160e5402f8391019a012c1fd8abb01f22f5c16b82f51bae31da066c39500be0e4410c80cd062a180455d4045808e18fc0224117872a017c1ab825d017e471a081c0a700ca0e5402f804101320e442918cb70b12283c4ac80890102267c4738357017e0972053c065072a017c0208099072218441c9869f0d2e09ec928825d06920d543188c4b006200e42918cb702c2256204cc09900ca0e5402f8393072a078418980a681c3042c5b640db9aea2572062c1e1072a0e4c06d40a79aea27a204cc099018a082405340ad872a0e442918cb711ce273413280ad06761fcc3c740c58132001c062809b030247ec0708745022e07546eb40e1818a0f5420d91fb044a0264003809b03022ed42238065072a017c1c7839302060a4c2fa8bd907a604ea062c0990722001c3088393029a029c0388b91070502f60248303008d029e0a68391072604742e780a701822662053c391000e01c404d87ac8133111c1ca805f04821a3404c80c500f202dc238825b014e0f54094811c814f01941ca805f071e001c1c9803101c2029c0c984ab017a0c2a053c39500be0e4c8118ffd01a22ba4053803883270e4c1c7839500be038446e89ed10a2108490e40e1a01a0d9480540c5872a017c04c844701c2097405f80c481c301941ca805f008200dc120838f07220e4c1a78349189618c401c80310f1a095c007900b038a4022062c037072a017c032800704ba05a413b91fb00de011406280e081330e44003839306aa082404c85dd02d224e4239411d800e300a082c93712062862070c395072607846ba81ae81b735d4020803923063562032c10500ca03841ca83910726090c06d8313103227a206dc42901b5041603280d301c103ce1ca8391000e027407e85d50a39034e05b839500be0e44003810b1a961df406685431a12147447d809c80cb01941c883a1006e0774032838f072207c2066c7ed22862f5a032c0e100ca0dbc1b882d1019a0ab46258359258d0336070806505a20dbc066870b11064ae496a82790dfa26a454f86b70e7d033603280e105a20e541c7810b01a6033469e8c6c80cb0384079810501e6038408e8315065a019208ec0f301c2001c16581110e220a1c17e80f9135223d40c986a70d5a055442680750242168c09e4063820a019418a82cb0e220a1c15283d91352064c03187d924950196085838f0c1a001c308839306f20aa40ab8331104601bc03a80c10b52019422241058216299c18a82cb0e220c22079c11d074602fc0798217020a012208ec0bf06f603cc1c7860d000e18441c9811d04fa0a14039806f0b622b5c33e91cf0889047605f8bc101c104161c7800707260a24039806f093216c435c844481e70e3c30680070c220e4c082837b017e09d413b827b009201cc03785b109260e140798444820b0e5402f825c81c318bc070811d03460be417b804b07f604cc0d182f905ee0114060804b05ea1c4401b81050df20114060839507220e4c55c8dd7019a23040d94105872200dc1ca8393080604146eb80cd0367485403381ae83471c441ca83910dfa26a4201851f0a8e15049af4133872a0e4409981e30dfa26a428f939d272904ce18283071a950476316839112f60e5402f82db0722148c070862f20ae3f7415d89cd03fa086408b8d4a81c30e5402f8391023a0b6c070862d0346326c1ca8391072618bc82b90bb214a0aec2b4824313a103861ca811d00be0b6c1c88523006e03844e6826b026606cc27b84f120a106ce1c881b284d718b40fec391072a068c64d838f072213bc83f8eab001e49fc4008d6483470e444bd40e1872a0e441c981a303fa0af407082bb05ca3ca47238b5f1e7d07f61c883a0836718ac78341a3872a0e3c1c883931af604cc07082bb05ca3ca47238f3f082206ca099c39507224c5c788411d84d6068c1ca805f000e047405b809b03020b5415981fd016e0e5402f82d50566091208ec26b03460e5402f80070c220e4c08e82d5226e0d4c1a3835102aa04fc8bc857e823b09ac1ca8391000e4edc08e8153062a02fc09982b3800e0acc0aa846a85670e541c982b282a70e54003839302a604dc09c832700ea168c159c57f12021734380411d872a0e449db826b0346001c1c9836f023a0d3437d87010a8a48ac1224299872a0e4400380b7243e026c0ba87db161509ae1c9839503c20c4c13589e884a7094c1ca805f01ca34741f6426b872a0e441c98818834709041ca805f04d634741f681a301cb0e5402f829904ba05a40724299872a0e44003834f0e9a0d541198701027e1514915426b8482068c129c395000e0e4c129825b04860c540fec15310e607f20d1c2230fd20e4c0188395071e0e440f0831313d22e2486381a3242906be4dc8975035e263212bd00d2032456c81141e385f20bdc6a541d585fe0bf46a541bb865e07f20bac007069e)))) (q (q (ReplayFast.packedGroup 6 0x46c402c40739df20b4428c818b01f901ae0f590251bb2408c02490270c3a3ff48158727256e35bc15780428097012c8138095204635a402590271ffa06b46f28073001a405c131806a80cb01fc80b404b835a0194025902280cb1aec03f8065202d012602380e9009102066a8902480ff12fc01f8de5001a21d45e2806e80cf34dc0a24063802201ba022cffd00ce408c01f9017008a018c77c404580be003c02287790c5630f481484b701e2037c95c4067807e405c02f800f00fe3be40108067092101d6000901700ea017a03fc05f11e2144c024407b800e07da02fc05f204e003c32e9023045a04b4812405f9ffa409c14d9027001e06f43e987d10f5621c402f861704de408c25f924f01de1b1a02fc00f037a1f3c4559027204a01ec02f902a80f7409400781bd0fa221c481386c90e4e40aa03ac62b20521864013902304de025a013cad51bca0034039862b205219743bc9027104a009c06340739f6201cc813804b00ca408a039c075104a01ca03acde5001a2b543bc40739bca18ac81483d7001a038c1d2404b9f6240ac02592e703b5019681384bf00c9018e01c806280df098c020406b80823ec4012806b009a402a035c0110eea04ba026cde500820044006804d1f62189c042404d9bca003402080110ef2013480b862b187a40a4013c4b725720a4c01390e1045a4092026c011001a1dc40268ef90406010c0e3902a809b0e44068804c80cf193c03d902480cb1974007800d1f6237940038ffd03ee010c30e92b72055018e80b804100ca018c44a8de480cb12fc81384b70c5640a40328d6d10024ae4149828f1ff90196007800d1f6235a46f24063808208dc0078fb101623ff202fc4b7097e408c25985571965012e30e8001202e3ff46ec900b00960a4c0e68d63044a379456a800d23d1012e5d384b70966155c61c40498c5640a2023ccc7202d011656a803d803a00ee0208039800e0932004c0070011004e09e8013026d001e306803900760e443088393008a011c03980070b120d5403285dd0095001e01c802d072a017c0398041072201140318cb70a46011c1dc838f0c1a001c4ac816100de283c0448081133e239c024834f139a036448d8977007a27dc0e581c90192019c0358a1d026e280c1cc8f5680df00e40398391072601bc2398d0f01822a82037c391072601cc1ca804500c6148c02f8039005a32dc4ac8041008e0ee430680070b9e289c0378049068e267c4e6807f01b2239c48d8977007a46fc0484073808e096c05b804702ea01e41c88045072a017c01c802d00c632dc2918025015a267a031c047008a001c03180b700e6026c0c0829880e7018c12d804680c7011c1ca805f007200b40228391000e0e4c039804906ae0d54119834f0e02377420181ef00c501ce023874d000e00e4016839500be011c308839107261a7c34c848f08e633145c885cf0e020d1c031c06f13d1012e0c78472808f18340318038808b183401c8063008a012c023817d03160d541ac80e10c22344434f4047808a0e541c880cd00e6011c625836f0c222cf434f4073808a012c6888bd6808f00e4016839500be011402580410722001c3088393008e03f41a78353068e019434c848f08e6173c03789a312ba01fc47540658c221a7a023c04500ca044c2a1804680cb344401c802d072a017c0208391000e18441c9851d0b9a01940378049198901be09f8d7480cb284c4ae808111d5012e05b818702ea03f4079854701e901160038045016e03dc01c860d046a02940dd81cc808b00e430680450096018e10a822880970e44308839305a21d34380869f0d32331416e404580720e5402f860d1a3a02941aa80448093183401c839500be3474098404585a2312a01cc39500be184404c809d00f2011434f869704f6097492883551896026402280a7072a017c04e80790c221a7c34b827b24a21c0412e835503ca0d240328391072600e4072922b0062058406d4045813a01e40538065072a017c3a6874b008a02fc0248063062a01bc16a804a80df042c024404b8b12054c0254063872a0e44088811b0e220be40d54049814e1d2c3a6809d00f201941ca805f000e0e4c0318379061a012416585890096069409f404b872a0e4c06280308093029c3a6806306f20c3438880490096011405f8611013201cc34d874b013a01e41ca8391000e1bf49ce936b01ea1ab463b823f02aa162c09e40638092012c02280bf014e1d2c3a68007062a0aa40ab8a67019e46443ec80748093011405f80c10c220264039869b014e1d341c783930d5a086418a80490bee1114003815714ce17d403a4049814e1d3402280bf04321d2c04e8079072a017c03182d50dee01245b64063814e1d3402280bf0e96184404c80730d3618f404e80790dfa2b8c07a8c770093018c2fa8dd6808b184404c80730d36012405780448093184404c80730d36029c3a6838f000e0e4c91680bd00920c5419986b10d5a11140ae85a900de17d406a40af8c220264039869b014e1d2c00385510d5a1acc8b98499071a001c3ec85b100de08fc19680d480e7029c3a5874d013a01e41ca805f000e097413b8275022e02fc024806f00e615442498a98813b0264032839500be001c3088393004a010405b90e7013a02bc57380d30166438c6ba88ea81a702bc04c8007016e0274308869701a6) (q (ReplayFast.packedGroup 6 0xd8c0138aab1ff5012e0b180011f5d011e1628158805f007c7fd401380a20534115801323f6492c0348047005e01ec318813923820504061804b0692028a025c04710fe004c925807b23f6012c028814d005e04e489880690c620504061829500f216a41c6857b0456470402a805b023e0c3423483790656035c0fa8acd040a111427182d70caa1aec36e810500ae032c49e86051461015e499860513fd011e025801300d2492c8fd822b029a014402385a323820e342e9863102420dcc1be807b0146030a025c22b0026492c2f784a70252011e4538325048900be0098069249647ec43f8dd7094e16a403d838d030605fc061838122bd004e009836f048a0154009836f06e608fc01785d30b9e17443188349008e19c434e4047802600bc2e986310692173c2f88051029a028c025402f80260534028802f0bee17e42d085a310fe0df4023807b029a01443c48ac50f51011e028814d00aa004c1b78373047e00bc08c85f90bee099c1b8822b00b6011c131803907fa086c0d040478bf21ea424e8472805f099c009836f00ad004e0a68051005e011c02c8012809701ec3d44047805e08ac0a6805100f6011c0bf805f064e012c4538ce701cd017e03d8055005e08ac02d814d00a201940e1805f0702043418082a5047e30241088ce709c617fc2a4806b0f51017e02a8065008e05341568315254e017c0bf875300da0e342d1824480db17e402bc22b00ad0196023817f00f608ac02a805b005e05a40a6805110fe375c2538ce7021a0e3418a81f700be0a0430891ce80af15fc122404780b218c2017c051008e0cb402b817b050e0c54017829080af053402b803908d218c202bc22b00aa016c01c804703860cb4131814d0306015c2fb85f900e6019402f8ac7062a0ff40fb830100e901ae338864a80af060c1158047065a039c1224047807201540a6887f094e011c26f806b22ce0e041bc823f061a18c403f818300ad01ae0a68051091a0166193830c808f01640bd804680b300e402a822b029a01ac02c8073070d01661088051029a01c405c8dd70072223443f916d094e098c1fe807503ed015602c82670106021c03685ed0ba6173c3188055249646140e68c5124a6093202ac06d0ba618c42e785cd0aae020c01c802d029a0144112823b04720c341b8913700aa2b348b382930556012411080810fcd01b62ab8267010600e4016814d0112492c11d8239012217dc2d08c0910fe2a943c482ff05260aac102806d02f608d49298b63088e009c02484091066020687e88ad01010246133822b0afd0226133822b0b4615fa043c083007208ac0a680510bf217fc10580b900e207cc2458789010e138c6eb916d237d021e0a68b1f01060144151823503020df40504083845605340288083163e01c411c8245010e168c2f8842d0afd021e028814d010601c458f8239048a168c11d821100521112041c267010601642d18497042211140a5807b263d020e115924b00be08e4122807b018617e42f880e681030a3c8008cb3200d01fe11588a70c62168423640758c1a1922039c5f70b521e22036c05f00f608ac0a680510c6212340be87a9062a17e42ff810d054a074a035c083022901a68fd8497249501960ca80390f11017e0a6805100e209fc925405980a209141bc836f046a0a9c139404b82ae2bfc65e80d4808b1084804822d07220ffc0d68045034d012680180491f6e187402f804b2022019480e81491bd6003402c8041177e46ea02cc0491f6e1874032901d00b240bc801805f15ca01a42728f612362223a032c065206a400c02f8059205e01247db806b207a02c40df816480d7012c80880491f6e00349928dea80cb400c02f804b202201247db8421193202c46f5405fa00601247db861d004e22ec80e804b202201247db805f1bd6003400b808480bf012416c8fb680b3012c8088059001a37ac0248fb70162400a02cc001203a016400e83bb008101663bc805900964044137810f206a45bc9664059809218747db404d801a0872025c04b1ec20e3c02488ff1f6d012e0248fb700960c6c013404b80923edc314804b205e2f448dd9002809740f4014802700923edc63e806d0426400a024c04d202201240258deb00160164013805f051a407202fc655002e0f5c64c87751afa106c3f4826f075640bc2238bb880b3012432786551afa077a026c0bb0091012e024804b001e34bc808404b8096009c45d901d0092097c0438040809701243278655009640bc6be810e8097012c80881792079012e0a4901d03ce00ea024c049203a22ec0139035009640442108001205e003c1c8822d009a4a0c0fb87d310f63d8488f90f50cc615ac17482711a510136000902f2022098c02088bb004e40d4210801116e2080c7b0404b8092331c80e4049805201247b08027206a08b411087e90ef620e48178dd903224042024d035045a01ec6f5800b002e47a2023c24d029a11bc08e4045874e2e5a021cb97004f009c81180431bb2402a021c047004e408c0228074804f012481380431f623ff4013900b071e091c0404049804e0124805404780863ec2013c0431f62009c813805f00c9009e7fe80431f620114013901704c60132021c0430096402a021c0471bb2408c30e838b088604ac1138ffd234201ac25b8ba507e60e34315902900e6035c0e080432056) (ReplayFast.packedGroup 6 0x112c026912e8077011c016803b00f6014c013407b802e0f342ab802d008e0eec020800100f6402422584090c3a43bc8dd407b802e0f342ab8ab1096e00b4023809500922c94026c00d00f500ee0168047012a01241dd8041025a00047fc8ffb00a6009c0b9804d105a21dc3488225007501b6023806c80d3011c09680010142406a028c047047a0292025c02d2002161c6fc4025803e3d52010c0391bd9000e0fa800280370c44877812e803306647d54017802e0b1400b8395049a000a00bc0290042000400d80171f5e004c00c806920410066010801b00023d6480d80171f5e009c02f9020802f006c0108001072a06b400b824b20120fa402880491aa2406a00bc01b0042000400b8de30072006c0008019013a027a00bc01b003230844009103002e012200dc0210032009400d82bb005a00041ca824b001607a401c80350002028a012c02d00420e54012824b00950096000802d004200dc01c8dd11faa03ac02540218c5e006400b80251bb201241ca80211f5a091c6a8900e8043009c01080798112003c01b4021809200845e7829b00f1009600b8049004e00940cc807b8c3a00240588de104de37a4009805982de15bc6dc4025802e006403d802500420164039c61d0109016600c807b004a0664006802d0092004c7ab861d0012073c2b7900f0592089402c40258c5e0094010807300f2376403b4079872a091c7da877922de37647d640738c5e01240108b5080330064039802900f60ef40ac4073800200640148f20803301e400c861d003200b403f8c5d00e646ec042812d21de0f045618efc80ff01e400c802d03323bd203cc2c5003301cc317807902b200041ca807f014e093400c40a798ba0ffc04fc0171632012203cc07900e605643178c871de901e60ac80790c363bd203cc62f00e7000403c81590c3a01ca03cc0ab013e00b41ca824b033901ce0008073077638f2039c00107fe01e40cd80171e4e354401b802d23ea0804039404b8002128402580351f9501367fd8ddf009a4002050c62b206d005e1ca8247014229fc2bc88f109ae056c0008619012e14942a2801714961b4a00cc01901fe0102052c001005d028e80480991d2d0286000839509ae0a740bb409f806a3c52046c0011d11022601c8076810f15ac0438b8507820f42043c3c308e9013e02a80272446015c80d403b8802002200bc4c90db21514258400980123eec00b901500fa0004014804f004d00268038017202a003c03e8001204200a401380090ef22c648b78d7d04de40e200bc01700fa000481080290076009a00bc07d0052009c00090211bde005c80a808700820e541028029004e01f400090211bde005c80a80b5028d01f603e8089198e4082044c07d0052009c04381f5008101f680a9033013e3eec014802700fa004c81080890119027e009800f206600a40138f6500fa408418b80410072023600b8dee81133d940468089009102360148f65004e456421093252071022601582ab200e03447818089011a009a041c16d009101f624e808304c601f204ec0ff02a101f60b3807c8137000411840998ab2007a00dd2d1003d006600d8018812300340b5403b810e00ea00bc00d07ae005c3ba87790fd2209453990390122111c1d68c988123005c006877907ae109c5dc9032810f3764315903f01d2012404380911f75021e819808700263d92048c013003a02440058def1eca05c4177903281232c648034089811248bc1318def172e01f461b40898c3212841ff811f03c215ac81088390fd20c4c02782211f7627a411682512071021e0fd9006809f013c20d842114be40e2027d0210c3a013c6f79325007240e4020817321de46ec803404f99324082004c01d0012013c0204009802e00246f74083810e020c80a4087893a401c30d826300263d946f780012066021c0058037117607ec013408785e601c2041c49d1bde0034000903300263d94021c779008502067eb802d203101fe0ac8ee280f718bc0134075803e3bca039c0ab1de5011602280719176009a022c0451f5a3fe40398071009101ce2b68cb3271222ba038c6270ada1fbc8dd40459ff222ec022802680db00040cf40439176010a035cd511ff10186014802680670ffc01f8dcd006637840fd80131b7100ce1cb83ff007e37840308de90c460ffc01f839111fe00cc6dc40618722499425b84bf009200ac1558a8f00c20352022c3ff007e2ffc0c283b5008a08b4036928300d63782036c7d310f606e40de866303da0a6c3508385009101ae0c283b521de308420292bb015501a63118f591ff60c4c8dd91f50f66179414982ab054e2bcc14780490ffa43744558223048201ac09387210e46057c392874300d2405c145806d2012406425f92b680db0aac15382a30c4619445888681050a125418a821f032e0d6a035c6230ade405c328826080d3017c80d85e505263fec14781350ff9017e02f901d012a406403287e922c200aa032d0ef222643b45e6900880bf15bc65988af21de444c203841b0842402463e8bcd2031016601581cd00920a4c61c405780263d6402b861f04d2062401390210ad21284009831308b5015e0289009009212fc014802717d2106c0289009009200a4013856b097e495c42488310812111c1d7405183d63ebc1069019013e0124028805580263d62028c107096e))) (q (ReplayFast.packedGroup 5 0x12011cabd0031008632e804905564ae425b9224803b006430e800d0016004c010801d0002187400682d9275100861c98007004e36e441c91ba803b1874005805d1b72006e8dd883904d2009a00cc0010016000c00c80131ffe3fe40128079010e19740418026803300a400080270016000c0098031003201dc04480790082403422581c50ad62f7c44b808b1de90066000808702c6005c8f48779225a0894116883704820dd48164017800200f4737400b80064024017800b1f5e00a400b400b805200040098f592032009c00580570092406c31380652375005e0009019004e004c02b8f59203615ac681400b800240240279018800b008402040038002005c0fa8037000600d40208005002600a400480e91aea0744013803100920064177801b05e2406c6f4800b062d006e116814e8033000481682c9000243e40b1400583ea0004002841b0032024c00b8003006a00a40138013006200dc0048d7500021b5441b877b106622b48bf8723205a40dc37488be800b005c00180350052009c0098031220a006c1e584b724ae212441890dd0032024c00481f5008200dc002917f2035006611280bb000200d400b80030012186c00980290062009c6ba80190766106c13640198002005c0018035096e13840248329059240b200bc2c50c5200642f681eb002600d4103804904b2005c004401b8002042200cc443024a2b1c5d1401786360004189802703c235d400b8001041e30fc393902c802f00046ba81e1062630fc39390008003006c317801d0776006c00c812d0002005c0468d510506025c0ff40178036006400e81ad00020e5400f81a9045a18b400b8e43049607a401a80dd20fd00761dd801b003206b40968001072a008c00e8ea7049244b4125803520f50076317801b8036011c01d8019035a004c01880270776010400e800922fe43c4002401d803208b4023803b035a004c01880271bb20004804842104da002200dc069008e04b402683bb0082000480d801d0076009c00c8dd9201e003c225801b2001013602382a1009200ec01383bb00820064026800f084245bc53d8017248601d2026cdd90032011c035403b80a601a400c822d008e194c248804900121c9c8bf87e1059221dc2ab8297090d006e00b8255225d00661dd8037005a011c0308047077600dc016803b001231f420d8041025a000400c801b2036017c02a403b802600b40238095009200ec03d802700a2005c02683bb008200041ca806d0c3a0174367800900e6003402c407b8ca6076a026c03b005a01a201dc047005a0254024812d07760104000803b2036403c00e9001002e0f342ab8053004e) (q (ReplayFast.packedGroup 4 0x188c04240158842002c0a48cd9009200ac1128015264237a200ac01123d1002e00081491ffe379c006826300820044039400981520012003c00900063fe400080050012000c45d80270292001c03e8de104c6010400880131eae0114033900f00ee4c840e7400980060014016800911763f3401f846725da098c74c4009800200141ff803f000600b400982630062431c18981e1033a050c124809917d6075c0c68bb6800f0004806802d003e03ec04d4005800a00b43178009000e3efc317802d00063f7c01680371f96004c01c8f471ba20a7c00a800d011d001e00480050c5e000c00b8225000e00bc005908120fa08b4881829b20f6200400986170d5a193c3d991131eee2c44691810114c9001e00b800500060674317800f000e06c40da8189036e41ea00bc005001218bc001800b208207c4840801720ee0c8c83e856922520a4c95c8883096e1c946b74007800e127a00bd0410726194c0fc832320f9002e158800480130004002862f010200043178003056241e2002c0010016000c00c80051ff2004c8068f570c3a006a002c0010032002c3158003000a40147ff8013004a0084207800d042a1a4499291bf044a012c004814f0091001600080190016001400b861d016246e404240058032002c315801d0046009c04881e70042) (ReplayFast.packedGroup 3 0x2000c162805a80070014001802d0152000c00f8123000e003c00183b7003d000e00080070006003c002801300123ffc0128263093a01046ef80110085002600980070006003c0d680050722098c24e80410052009c01881d919b215ac5a7804908420d0c1174003800a01c40098003000a001c004800b001a00540a480171bbe00940318b70802f000c00280070012002c0068015072200cc54791931976004425f91ed009222fc5cb82ab0f6a0402006c149001a00cc2074015802600140378007084200140048149002a3d546dc8f5f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40941 : (runProg 6 (evenMask 217) (s40941,get4 s40941 0) p40941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h29 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h119 h121 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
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
  have good : Claims4 f s40941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R Z7583 u89 89),(R u1 Z3 1)⟩,⟨(R u116 Z1019 116),Z4586,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1873,(R Z5603 u29 29),Z1873,Z1873⟩,⟨(R u112 Z2482 112),Z6839,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z309,Z3826,(R Z7740 u125 125),Z309⟩,⟨(R u96 Z1242 96),Z4930,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6012,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2785,Z7104,Z2785,Z2785⟩⟩,⟨⟨(R Z586 u10 10),Z4070,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1452 96),Z5034,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2219,Z6370,Z2219,Z2219⟩,⟨(R (R Z3051 u115 115) u121 121),Z7330,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z764,Z4318,Z764,Z764⟩,⟨(R u96 Z1652 96),Z5270,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2343,(R Z6686 u125 125),Z2343,Z2343⟩,⟨Z3335,Z7451,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R Z7604 u125 125),(R u1 Z103 1)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),Z4662,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z1930,Z5706,Z1930,Z1930⟩,⟨(R u113 Z2554 113),(R Z6862 u125 125),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3862,Z7771,(R Z351 u67 67)⟩,⟨(R Z1333 u10 10),Z4946,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨Z2840,(R Z7136 u125 125),Z2840,Z2840⟩⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,⟨(R u32 Z1534 32),Z5087,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2238,Z6440,Z2238,Z2238⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),Z7362,(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4402,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5347,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6764,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3432,Z7481,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z186,Z3683,(R Z7688 u89 89),Z186⟩,⟨Z1148,Z4710,Z1148,Z1148⟩,⟨(R u70 Z1969 70),(R Z5746 u29 29),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u116 Z2674 116),Z7061,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u70 Z392 70),Z3881,Z7809,(R u70 Z392 70)⟩,⟨Z1379,Z4973,Z1379,Z1379⟩,⟨Z2150,Z6294,Z2150,Z2150⟩,⟨Z2962,Z7164,Z2962,Z2962⟩⟩,⟨⟨Z671,Z4174,Z671,Z671⟩,⟨(R u32 Z1580 32),Z5195,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2269 112),Z6542,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3210,Z7398,Z3210,Z3210⟩⟩,⟨⟨Z922,(R Z4470 u29 29),Z922,Z922⟩,⟨(R u51 Z1784 51),Z5377,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2406 48),Z6785,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3458,(R Z7514 u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3733,(R Z7710 u89 89),(R u70 Z281 70)⟩,⟨(R u32 Z1203 32),(R Z4858 u29 29),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2015 119),Z5845,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7082,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z530,Z4014,Z530,Z530⟩,⟨(R u32 Z1414 32),Z4999,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2182 74),Z6332,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3005,(R Z7306 u125 125),Z3005,Z3005⟩⟩,⟨⟨Z735,Z4258,Z735,Z735⟩,⟨(R u32 Z1629 32),Z5237,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2306,Z6595,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7420,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z957 u17 17),(R Z4522 u29 29),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1846,Z5486,Z1846,Z1846⟩,⟨Z2453,Z6808,Z2453,Z2453⟩,⟨Z3517,Z7539,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3572,Z7588,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u116 Z1024 116),Z4614,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5653 u29 29),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),Z6845,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3830,Z7746,Z320⟩,⟨Z1250,Z4934,Z1250,Z1250⟩,⟨(R u48 Z2050 48),Z6024,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2821 119),(R Z7119 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z591 u10 10),(R Z4078 u29 29),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1463,Z5046,Z1463,Z1463⟩,⟨Z2226,Z6392,Z2226,Z2226⟩,⟨(R Z3078 u52 52),(R Z7345 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z768,Z4338,Z768,Z768⟩,⟨(R u96 Z1656 96),Z5275,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2347 u125 125),Z6733,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,Z7456,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z151,Z3651,Z7610,Z151⟩,⟨(R u21 Z1099 21),Z4678,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1951,(R Z5712 u29 29),Z1951,Z1951⟩,⟨(R u113 Z2558 113),Z6876,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z360,Z3868,Z7777,Z360⟩,⟨(R u74 Z1352 74),Z4951,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6237,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7142,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z646,Z4134,Z646,Z646⟩,⟨(R u96 Z1548 96),Z5137,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2242,(R Z6496 u89 89),Z2242,Z2242⟩,⟨Z3167,Z7368,Z3167,Z3167⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5358,Z1749,Z1749⟩,⟨(R u112 Z2385 112),Z6769,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,(R Z7488 u125 125),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3701,(R Z7694 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R u21 Z1160 21),Z4726,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1981,Z5777,Z1981,Z1981⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7067 u125 125),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3885,(R Z7817 u125 125),(R u74 Z501 74)⟩,⟨Z1395,Z4978,Z1395,Z1395⟩,⟨Z2165,Z6310,Z2165,Z2165⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7171 u125 125),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z695 u6 6),Z4202,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1600 96),Z5205,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2279 112),Z6558,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3236 u55 55),Z7403,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z932 u66 66),Z4486,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1812 u115 115),Z5403,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2410 48),Z6791,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3465,(R (R Z7521 u89 89) u125 125),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3760,(R Z7716 u89 89),(R u70 Z288 70)⟩,⟨(R u32 Z1212 32),Z4905,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2019 119),Z5934,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2769,Z7087,Z2769,Z2769⟩⟩,⟨⟨(R Z536 u9 9),Z4030,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1424 32),(R Z5004 u29 29),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2200,Z6344,Z2200,Z2200⟩,⟨(R u51 Z3016 51),Z7311,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z739,(R Z4270 u29 29),Z739,Z739⟩,⟨(R u32 Z1636 32),(R Z5258 u29 29),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2312,Z6618,Z2312,Z2312⟩,⟨Z3319,(R Z7435 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z4536 u29 29),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1851,Z5511,Z1851,Z1851⟩,⟨(R u48 Z2464 48),Z6813,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3524,Z7547,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3616,Z7594,(R u1 Z89 1)⟩,⟨Z1029,Z4630,Z1029,Z1029⟩,⟨Z1912,Z5666,Z1912,Z1912⟩,⟨(R u113 Z2516 113),Z6851,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z3847,Z7752,Z334⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z4938,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R u112 Z2065 112),Z6114,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2828 119),(R Z7125 u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z599,Z4086,Z599,Z599⟩,⟨(R (R Z1516 u85 85) u125 125),Z5063,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2230,(R Z6400 u125 125),Z2230,Z2230⟩,⟨(R u116 Z3087 116),(R Z7351 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z773,Z4370,Z773,Z773⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5308,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2351 48),Z6738,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,Z7461,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z158,Z3665,Z7616,Z158⟩,⟨Z1113,Z4688,Z1113,Z1113⟩,⟨(R u70 Z1957 70),(R Z5722 u29 29),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R Z6883 u125 125),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨(R Z377 u6 6),Z3872,Z7788,(R Z377 u6 6)⟩,⟨Z1362,Z4960,Z1362,Z1362⟩,⟨(R (R Z2133 u73 73) u121 121),Z6255,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7147,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z653,Z4150,Z653,Z653⟩,⟨(R u96 Z1558 96),(R Z5142 u29 29),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2249 48),(R Z6505 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,(R Z7376 u125 125),Z3184,Z3184⟩⟩,⟨⟨Z895,Z4430,Z895,Z895⟩,⟨(R Z1762 u66 66),(R Z5365 u29 29),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2389 112),Z6776,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3446,Z7493,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3708,(R Z7698 u89 89),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u119 Z1181 119),(R Z4773 u29 29),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2001 u55 55),Z5809,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u113 Z2713 113),Z7072,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3982,(R Z7832 u125 125),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1405,Z4985,Z1405,Z1405⟩,⟨(R u74 Z2169 74),Z6316,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2991,(R Z7296 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z704 74),Z4214,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1604 96),Z5218,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2286 112),(R Z6568 u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3260 u125 125),Z7409,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z941,Z4496,Z941,Z941⟩,⟨(R (R Z1817 u67 67) u115 115),Z5453,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2430 112),Z6797,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3493,Z7529,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3764,(R (R Z7726 u89 89) u125 125),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u32 Z1219 32),Z4922,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2023 119),Z5970,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2776,Z7093,Z2776,Z2776⟩⟩,⟨⟨Z548,Z4046,Z548,Z548⟩,⟨(R u32 Z1431 32),Z5014,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,Z6350,Z2205,Z2205⟩,⟨Z3031,(R Z7319 u125 125),Z3031,Z3031⟩⟩,⟨⟨Z743,Z4290,Z743,Z743⟩,⟨(R u96 Z1644 96),(R Z5262 u29 29),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2318,(R Z6625 u125 125),Z2318,Z2318⟩,⟨Z3323,(R Z7441 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z991,(R Z4546 u29 29),Z991,Z991⟩,⟨(R u116 Z1856 116),Z5542,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2474 112),(R Z6829 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3533,(R Z7560 u125 125),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3620,Z7598,(R u1 Z99 1)⟩,⟨(R u116 Z1035 116),Z4644,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1923,Z5692,Z1923,Z1923⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6856,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z346,Z3858,Z7766,Z346⟩,⟨Z1314,Z4942,Z1314,Z1314⟩,⟨(R u112 Z2073 112),Z6134,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7129,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R u74 Z606 74),Z4098,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1530 32),(R Z5077 u29 29),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2234,Z6418,Z2234,Z2234⟩,⟨Z3101,Z7355,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4384,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z5340,Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z6743,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,Z7469,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z164,Z3672,(R Z7626 u125 125),Z164⟩,⟨(R u70 Z1138 70),Z4696,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1963 70),(R Z5738 u29 29),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u116 Z2670 116),(R Z7057 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u70 Z383 70),Z3876,(R Z7795 u125 125),(R u70 Z383 70)⟩,⟨Z1372,Z4969,Z1372,Z1372⟩,⟨Z2138,Z6287,Z2138,Z2138⟩,⟨(R u116 Z2879 116),Z7153,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R Z666 u73 73),Z4162,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1572,(R Z5146 u29 29),Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z6534,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3205 u125 125),Z7389,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4452,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u51 Z1771 51),Z5373,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2402 48),Z6780,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,Z7499,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,(R (R Z7704 u89 89) u125 125),(R u65 Z238 65)⟩,⟨(R u119 Z1193 119),Z4848,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2009 119),Z5815,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2749,Z7077,Z2749,Z2749⟩⟩,⟨⟨Z518,Z4002,Z518,Z518⟩,⟨(R Z1409 u89 89),Z4994,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u74 Z2177 74),Z6324,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z2996 u121 121),Z7300,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4232,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u96 Z1608 96),Z5231,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2302,Z6584,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7414,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u51 Z946 51),Z4510,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1825,Z5476,Z1825,Z1825⟩,⟨(R u112 Z2434 112),Z6803,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3510,Z7534,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z300,Z3813,Z7734,Z300⟩,⟨(R u96 Z1235 96),(R Z4926 u29 29),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z5996,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,Z7098,Z2780,Z2780⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4060,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z5028,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2212,Z6365,Z2212,Z2212⟩,⟨(R (R Z3046 u115 115) u121 121),Z7324,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z749,Z4302,Z749,Z749⟩,⟨(R u96 Z1648 96),(R Z5266 u29 29),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2334,Z6636,Z2334,Z2334⟩,⟨Z3327,Z7445,Z3327,Z3327⟩⟩,⟨⟨(R Z1015 u52 52),Z4570,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1863 116),Z5546,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2478 112),(R Z6834 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3553,(R Z7578 u89 89),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3561,(R Z7585 u89 89),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1021,Z4600,Z1021,Z1021⟩,⟨(R (R Z1892 u33 33) u53 53),Z5624,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2483 112),Z6840,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z310,Z3827,Z7741,Z310⟩,⟨(R u96 Z1244 96),Z4931,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6018,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2815 119),Z7105,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z587 u10 10),Z4072,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1456 96),Z5036,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2223,Z6372,Z2223,Z2223⟩,⟨Z3052,(R Z7331 u125 125),Z3052,Z3052⟩⟩,⟨⟨Z765,Z4322,Z765,Z765⟩,⟨(R u96 Z1653 96),Z5271,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2344 u125 125),(R Z6688 u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,(R Z7452 u125 125),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7605,(R u1 Z104 1)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),Z4666,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨Z1932,Z5707,Z1932,Z1932⟩,⟨(R u113 Z2555 113),Z6864,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3863,Z7773,(R Z352 u67 67)⟩,⟨(R u74 Z1347 74),Z4947,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2084,(R Z6166 u125 125),Z2084,Z2084⟩,⟨(R (R Z2861 u52 52) u55 55),Z7137,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u29 29),Z4118,(R (R (R Z639 u5 5) u9 9) u29 29),(R (R (R Z639 u5 5) u9 9) u29 29)⟩,⟨(R u32 Z1535 32),(R Z5091 u29 29),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2239,Z6444,Z2239,Z2239⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),Z7363,(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4404,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5349,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6765,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,(R Z7482 u125 125),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z187,Z3684,(R Z7689 u89 89),Z187⟩,⟨(R u21 Z1149 21),Z4714,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u70 Z1970 70),(R Z5752 u29 29),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7063,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z404,Z3882,(R Z7811 u125 125),Z404⟩,⟨Z1380,Z4974,Z1380,Z1380⟩,⟨(R Z2158 u10 10),Z6296,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2965,Z7165,Z2965,Z2965⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4182,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1581 32),Z5196,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2273 112),Z6544,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R Z7400 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z924,Z4474,Z924,Z924⟩,⟨(R u51 Z1785 51),Z5379,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2407 48),Z6786,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,(R Z7515 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3756,(R (R Z7711 u89 89) u125 125),(R u70 Z282 70)⟩,⟨(R u32 Z1206 32),Z4875,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,Z5860,Z2016,Z2016⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7084 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z531,Z4018,Z531,Z531⟩,⟨(R u32 Z1418 32),Z5000,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2183,Z6338,Z2183,Z2183⟩,⟨Z3006,Z7307,Z3006,Z3006⟩⟩,⟨⟨Z736,Z4260,Z736,Z736⟩,⟨(R u32 Z1632 32),Z5241,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2307,(R Z6598 u125 125),Z2307,Z2307⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7421,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z967,(R Z4526 u29 29),Z967,Z967⟩,⟨(R u116 Z1847 116),Z5487,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2456 48),Z6809,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3519,Z7543,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3613,Z7589,(R u1 Z38 1)⟩,⟨(R u116 Z1025 116),Z4618,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,(R Z5658 u29 29),Z1899,Z1899⟩,⟨(R u113 Z2507 113),Z6846,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z324 u5 5),Z3831,(R Z7747 u125 125),(R Z324 u5 5)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z4935,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨(R u112 Z2058 112),(R Z6026 u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2822 119),(R Z7120 u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4080 u29 29),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5055,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2227,Z6394,Z2227,Z2227⟩,⟨(R u116 Z3080 116),(R Z7346 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z769,Z4346,Z769,Z769⟩,⟨(R u96 Z1657 96),Z5281,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2348,Z6734,Z2348,Z2348⟩,⟨Z3384,Z7458,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z152,Z3654,(R Z7611 u125 125),Z152⟩,⟨(R u21 Z1100 21),Z4680,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1953,(R Z5714 u29 29),Z1953,Z1953⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6877 u125 125),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z372,Z3869,Z7779,Z372⟩,⟨(R u74 Z1353 74),Z4952,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6244,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2866 u52 52),Z7143,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z647,Z4142,Z647,Z647⟩,⟨(R u96 Z1549 96),(R Z5138 u29 29),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2243 48),(R Z6497 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3176,Z7370,Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4418,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,Z5360,Z1752,Z1752⟩,⟨(R u112 Z2386 112),Z6770,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3439,(R Z7490 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3703,(R Z7695 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u21 Z1162 21),Z4730,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1990,Z5790,Z1990,Z1990⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7068,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3886,Z7824,(R u74 Z504 74)⟩,⟨Z1396,Z4979,Z1396,Z1396⟩,⟨(R u74 Z2166 74),Z6311,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2984,(R Z7172 u125 125),Z2984,Z2984⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4206,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1601 96),(R Z5211 u29 29),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2280 112),Z6560,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3254 119),Z7404,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z933 u66 66),Z4490,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1813 u67 67),Z5405,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2411 48),(R Z6792 u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3467,Z7522,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3761,(R (R Z7717 u89 89) u125 125),(R u70 Z289 70)⟩,⟨(R u32 Z1215 32),(R Z4910 u29 29),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2020 119),Z5943,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2770,Z7088,Z2770,Z2770⟩⟩,⟨⟨(R Z538 u9 9),Z4032,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1425 32),(R Z5006 u29 29),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,(R Z6346 u125 125),Z2202,Z2202⟩,⟨(R u51 Z3017 51),Z7312,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z740,Z4274,Z740,Z740⟩,⟨(R u32 Z1638 32),(R Z5259 u29 29),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2313,Z6619,Z2313,Z2313⟩,⟨Z3320,(R Z7436 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z4538 u29 29),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u116 Z1852 116),(R Z5537 u29 29),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2471 48),Z6815,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3525,Z7550,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3617,Z7595,(R u1 Z90 1)⟩,⟨(R u116 Z1030 116),Z4632,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1919,Z5671,Z1919,Z1919⟩,⟨(R u113 Z2517 113),Z6853,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3848,(R Z7753 u125 125),Z335⟩,⟨Z1307,Z4939,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6116,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2829 119),(R Z7126 u89 89),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z600,Z4090,Z600,Z600⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5074,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2231,(R Z6408 u89 89),Z2231,Z2231⟩,⟨(R u116 Z3092 116),(R (R Z7352 u89 89) u125 125),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z774,Z4374,Z774,Z774⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5327,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2352 48),Z6739,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,Z7463,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z159,Z3666,(R Z7617 u125 125),Z159⟩,⟨(R Z1121 u6 6),Z4690,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1958,(R Z5723 u29 29),Z1958,Z1958⟩,⟨(R u116 Z2666 116),Z7053,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z378,Z3873,Z7789,Z378⟩,⟨Z1363,Z4966,Z1363,Z1363⟩,⟨(R (R Z2134 u73 73) u121 121),Z6274,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7149,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z654,Z4152,Z654,Z654⟩,⟨(R u96 Z1559 96),(R Z5143 u29 29),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2253 48),(R Z6516 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3201,Z7378,Z3201,Z3201⟩⟩,⟨⟨Z897,Z4438,Z897,Z897⟩,⟨(R Z1763 u66 66),(R Z5366 u29 29),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2390 112),Z6777,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3447,Z7494,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3710,(R Z7700 u89 89),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u119 Z1184 119),Z4775,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2002 u55 55),Z5812,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7073,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3986,(R Z7847 u125 125),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1406,(R Z4991 u29 29),Z1406,Z1406⟩,⟨Z2170,Z6318,Z2170,Z2170⟩,⟨(R Z2993 u121 121),Z7297,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u70 Z705 70),Z4216,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1605 96),Z5220,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2287 112),Z6570,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,(R Z7410 u125 125),Z3264,Z3264⟩⟩,⟨⟨(R u51 Z943 51),Z4498,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1818,(R Z5454 u29 29),Z1818,Z1818⟩,⟨(R u112 Z2431 112),Z6798,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3495,(R Z7530 u125 125),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3784,(R Z7730 u89 89),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u32 Z1221 32),Z4923,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,Z5976,Z2025,Z2025⟩,⟨Z2777,(R Z7094 u125 125),Z2777,Z2777⟩⟩,⟨⟨Z557,Z4054,Z557,Z557⟩,⟨(R u32 Z1432 32),Z5018,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2206,Z6352,Z2206,Z2206⟩,⟨Z3032,(R Z7321 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z746,Z4294,Z746,Z746⟩,⟨(R u96 Z1645 96),(R Z5263 u29 29),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2326,(R Z6626 u125 125),Z2326,Z2326⟩,⟨Z3324,(R Z7442 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z992,(R Z4550 u29 29),Z992,Z992⟩,⟨(R u116 Z1858 116),Z5543,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2475 112),(R Z6830 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3536,Z7564,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3632,Z7600,(R u1 Z100 1)⟩,⟨Z1036,Z4646,Z1036,Z1036⟩,⟨Z1924,Z5697,Z1924,Z1924⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6858,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3859,(R Z7767 u125 125),(R Z347 u67 67)⟩,⟨Z1316,Z4943,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z6142,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7130,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z611,Z4100,Z611,Z611⟩,⟨(R u32 Z1531 32),Z5078,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2235,Z6420,Z2235,Z2235⟩,⟨Z3108,Z7359,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4390,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1725,Z5342,Z1725,Z1725⟩,⟨(R u48 Z2362 48),Z6745,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,Z7471,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z165,Z3674,Z7630,Z165⟩,⟨(R u70 Z1140 70),Z4698,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1966 70),(R Z5743 u29 29),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u116 Z2671 116),Z7058,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z386,Z3878,(R Z7796 u125 125),Z386⟩,⟨Z1374,Z4970,Z1374,Z1374⟩,⟨Z2139,Z6288,Z2139,Z2139⟩,⟨Z2946,Z7155,Z2946,Z2946⟩⟩,⟨⟨(R Z667 u73 73),Z4166,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1577 32),(R Z5147 u29 29),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),Z6536,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3206 u125 125),Z7390,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4454,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u51 Z1773 51),Z5374,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2403 48),(R Z6782 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3454,(R Z7500 u125 125),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3721,(R Z7705 u89 89),(R u70 Z275 70)⟩,⟨(R u119 Z1194 119),(R Z4850 u29 29),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2010,Z5816,Z2010,Z2010⟩,⟨Z2750,Z7079,Z2750,Z2750⟩⟩,⟨⟨Z519,(R Z4006 u29 29),Z519,Z519⟩,⟨(R Z1410 u89 89),Z4995,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u74 Z2178 74),Z6329,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2997 u121 121),Z7302,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4234,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1624,Z5233,Z1624,Z1624⟩,⟨Z2303,Z6589,Z2303,Z2303⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7415,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u51 Z954 51),Z4512,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1827,Z5479,Z1827,Z1827⟩,⟨(R u112 Z2435 112),Z6804,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3512,Z7536,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z305,Z3816,Z7736,Z305⟩,⟨(R u96 Z1236 96),Z4927,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z5998,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,Z7099,Z2781,Z2781⟩⟩,⟨⟨(R Z563 u67 67),Z4062,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1446 96),Z5029,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,Z6366,Z2214,Z2214⟩,⟨(R (R Z3047 u115 115) u121 121),Z7325,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z761,Z4306,Z761,Z761⟩,⟨(R u96 Z1649 96),(R Z5267 u29 29),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,(R Z6652 u125 125),Z2336,Z2336⟩,⟨Z3328,Z7446,Z3328,Z3328⟩⟩,⟨⟨Z1016,Z4574,Z1016,Z1016⟩,⟨(R u116 Z1864 116),Z5548,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2479 112),(R Z6836 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3555,(R Z7579 u89 89),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7586 u89 89),(R u65 Z29 65)⟩,⟨(R u116 Z1022 116),Z4602,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5641,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2484 112),Z6841,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z317,Z3828,Z7743,Z317⟩,⟨(R u96 Z1245 96),Z4932,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6020,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2816 119),(R Z7106 u125 125),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R Z588 u10 10),Z4074,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1457 96),Z5044,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2224,Z6376,Z2224,Z2224⟩,⟨Z3075,(R Z7343 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z766,(R Z4326 u29 29),Z766,Z766⟩,⟨(R u96 Z1654 96),Z5272,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2345 u125 125),(R Z6712 u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,Z7453,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7607,Z141⟩,⟨Z1095,Z4674,Z1095,Z1095⟩,⟨Z1936,(R Z5710 u29 29),Z1936,Z1936⟩,⟨(R u113 Z2556 113),Z6866,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3864,Z7774,Z353⟩,⟨(R u74 Z1349 74),Z4949,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6168 u125 125),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7138,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u29 29),Z4126,(R (R (R Z643 u5 5) u9 9) u29 29),(R (R (R Z643 u5 5) u9 9) u29 29)⟩,⟨(R u96 Z1546 96),(R Z5104 u29 29),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2240,(R Z6446 u125 125),Z2240,Z2240⟩,⟨Z3158,Z7365,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4406,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5351,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6766,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,Z7486,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3697,(R Z7690 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R u21 Z1151 21),Z4718,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1971,Z5760,Z1971,Z1971⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7065,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3883,Z7815,(R u74 Z497 74)⟩,⟨Z1385,Z4976,Z1385,Z1385⟩,⟨(R Z2159 u10 10),Z6298,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7166 u125 125),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4190,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1582 32),(R Z5197 u29 29),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2274 112),Z6550,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,Z7401,Z3234,Z3234⟩⟩,⟨⟨Z927,Z4478,Z927,Z927⟩,⟨(R Z1787 u33 33),Z5380,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2408 48),Z6788,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3463,(R Z7517 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3758,(R Z7713 u89 89),(R u70 Z283 70)⟩,⟨(R u32 Z1209 32),Z4881,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2017 119),Z5864,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7085,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z533 u9 9),Z4026,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1419 32),Z5001,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,Z6340,Z2189,Z2189⟩,⟨(R u51 Z3007 51),(R Z7309 u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z737,Z4262,Z737,Z737⟩,⟨(R u32 Z1633 32),(R Z5247 u29 29),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2309,(R Z6600 u125 125),Z2309,Z2309⟩,⟨Z3317,(R Z7422 u125 125),Z3317,Z3317⟩⟩,⟨⟨(R Z984 u115 115),(R Z4530 u29 29),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1848,Z5501,Z1848,Z1848⟩,⟨(R u48 Z2458 48),Z6810,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3521,Z7544,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3614,Z7590,(R u1 Z39 1)⟩,⟨Z1027,Z4620,Z1027,Z1027⟩,⟨Z1901,(R Z5661 u29 29),Z1901,Z1901⟩,⟨(R u113 Z2509 113),Z6848,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z326 u5 5),Z3832,Z7749,(R Z326 u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4936,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6110,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2823 119),(R Z7121 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u74 Z594 74),Z4082,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5057,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2228,Z6396,Z2228,Z2228⟩,⟨Z3081,(R Z7348 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z771,Z4352,Z771,Z771⟩,⟨(R u96 Z1658 96),Z5283,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),Z6735,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,Z7459,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z153,Z3661,Z7613,Z153⟩,⟨(R u21 Z1102 21),Z4682,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u70 Z1954 70),(R Z5719 u29 29),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6881,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z374 u6 6),Z3870,Z7780,(R Z374 u6 6)⟩,⟨(R Z1355 u89 89),Z4956,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2110,(R Z6252 u89 89),Z2110,Z2110⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7144 u125 125),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z648,(R Z4146 u29 29),Z648,Z648⟩,⟨(R u96 Z1556 96),(R Z5139 u29 29),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2247 48),(R Z6501 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3181,Z7374,Z3181,Z3181⟩⟩,⟨⟨Z883,Z4422,Z883,Z883⟩,⟨(R Z1760 u66 66),Z5362,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2387 112),Z6771,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3443,Z7491,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3704,(R (R Z7696 u89 89) u125 125),(R Z192 u67 67)⟩,⟨(R Z1173 u55 55),Z4732,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1992,Z5801,Z1992,Z1992⟩,⟨(R u116 Z2680 116),Z7069,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3974,Z7825,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1403,Z4981,Z1403,Z1403⟩,⟨Z2167,Z6312,Z2167,Z2167⟩,⟨Z2985,Z7293,Z2985,Z2985⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z4210 u29 29),(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u96 Z1602 96),Z5212,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2281 112),Z6564,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3255 119),Z7406,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z934 u66 66),Z4492,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5416,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),Z6793,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3488,Z7523,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3762,(R Z7724 u89 89),(R u70 Z293 70)⟩,⟨(R u32 Z1216 32),Z4911,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,(R Z5951 u125 125),Z2021,Z2021⟩,⟨Z2774,Z7090,Z2774,Z2774⟩⟩,⟨⟨Z544,Z4038,Z544,Z544⟩,⟨(R u32 Z1426 32),(R Z5007 u29 29),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,(R Z6348 u125 125),Z2203,Z2203⟩,⟨Z3018,Z7313,Z3018,Z3018⟩⟩,⟨⟨Z741,Z4276,Z741,Z741⟩,⟨(R u32 Z1642 32),(R Z5260 u29 29),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2314,Z6620,Z2314,Z2314⟩,⟨Z3321,(R Z7437 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z989,(R Z4540 u29 29),Z989,Z989⟩,⟨Z1853,(R Z5540 u29 29),Z1853,Z1853⟩,⟨(R u112 Z2472 112),Z6816,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3528,(R Z7551 u125 125),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7596 u125 125),(R u1 Z91 1)⟩,⟨(R u116 Z1031 116),Z4634,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1920,Z5679,Z1920,Z1920⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6854,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩⟩,⟨⟨Z336,Z3849,Z7760,Z336⟩,⟨Z1309,Z4940,Z1309,Z1309⟩,⟨(R u112 Z2070 112),Z6118,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2833 119),(R (R Z7127 u89 89) u125 125),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z601,Z4092,Z601,Z601⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5075,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2232,Z6410,Z2232,Z2232⟩,⟨(R u116 Z3093 116),Z7353,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z775,(R Z4378 u29 29),Z775,Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5328,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),Z6740,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,Z7465,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z160,Z3668,Z7624,Z160⟩,⟨(R u70 Z1133 70),Z4692,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1959 70),(R Z5727 u29 29),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u116 Z2668 116),Z7054,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R Z379 u6 6),Z3874,(R Z7790 u125 125),(R Z379 u6 6)⟩,⟨Z1370,Z4967,Z1370,Z1370⟩,⟨(R (R Z2135 u73 73) u121 121),Z6276,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u119 Z2876 119),Z7150,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z659,Z4154,Z659,Z659⟩,⟨(R u96 Z1560 96),(R Z5144 u29 29),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2254 48),(R Z6528 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3202,Z7381,Z3202,Z3202⟩⟩,⟨⟨Z900,Z4442,Z900,Z900⟩,⟨Z1765,(R Z5367 u29 29),Z1765,Z1765⟩,⟨Z2399,(R Z6778 u125 125),Z2399,Z2399⟩,⟨Z3449,Z7496,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3716,(R Z7702 u89 89),(R u65 Z231 65)⟩,⟨Z1191,Z4782,Z1191,Z1191⟩,⟨(R u119 Z2006 119),Z5813,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2734,Z7074,Z2734,Z2734⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3994,(R Z7848 u125 125),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1407 u89 89),Z4992,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u74 Z2171 74),Z6320,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2994 u121 121),Z7298,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u70 Z706 70),Z4222,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1606 96),(R Z5224 u29 29),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2292,Z6572,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7412 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z944,Z4502,Z944,Z944⟩,⟨Z1820,(R Z5455 u29 29),Z1820,Z1820⟩,⟨(R u112 Z2432 112),Z6799,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3496,Z7531,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3787,(R (R Z7732 u89 89) u125 125),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u96 Z1229 96),Z4924,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,Z5990,Z2030,Z2030⟩,⟨Z2778,(R Z7096 u89 89),Z2778,Z2778⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4056,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5019,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2208,Z6362,Z2208,Z2208⟩,⟨Z3035,Z7322,Z3035,Z3035⟩⟩,⟨⟨Z747,Z4296,Z747,Z747⟩,⟨(R u96 Z1646 96),(R Z5264 u29 29),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2328,(R Z6627 u125 125),Z2328,Z2328⟩,⟨Z3325,(R (R Z7443 u89 89) u125 125),Z3325,Z3325⟩⟩,⟨⟨(R Z1011 u52 52),Z4566,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1859,Z5544,Z1859,Z1859⟩,⟨(R u112 Z2476 112),(R Z6831 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3540,(R Z7565 u125 125),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3633,Z7602,(R u1 Z101 1)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),Z4652,(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨Z1925,Z5699,Z1925,Z1925⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6860,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3860,(R Z7768 u125 125),(R Z348 u67 67)⟩,⟨Z1325,Z4944,Z1325,Z1325⟩,⟨(R u112 Z2076 112),Z6150,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7134,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z616,Z4102,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5080,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,Z6424,Z2236,Z2236⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),Z7360,(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4398,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1727,Z5344,Z1727,Z1727⟩,⟨(R u48 Z2363 48),Z6746,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3425,Z7472,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z184,Z3677,(R Z7631 u125 125),Z184⟩,⟨(R u70 Z1141 70),Z4702,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1967,(R Z5744 u29 29),Z1967,Z1967⟩,⟨(R u116 Z2672 116),Z7059,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z389,Z3879,Z7801,Z389⟩,⟨Z1375,Z4971,Z1375,Z1375⟩,⟨Z2141,(R Z6290 u125 125),Z2141,Z2141⟩,⟨Z2958,Z7156,Z2958,Z2958⟩⟩,⟨⟨(R Z669 u73 73),Z4168,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1578 32),Z5164,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),Z6538,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3207 u125 125),Z7395,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4458,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u51 Z1775 51),Z5375,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2404 48),Z6783,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3455,(R Z7512 u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3724,(R Z7707 u89 89),(R u70 Z276 70)⟩,⟨(R Z1195 u85 85),(R Z4854 u29 29),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2013 119),Z5841,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2754,Z7080,Z2754,Z2754⟩⟩,⟨⟨Z522,(R Z4008 u29 29),Z522,Z522⟩,⟨(R Z1412 u89 89),Z4996,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u74 Z2180 74),Z6330,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2999,Z7304,Z2999,Z2999⟩⟩,⟨⟨(R u70 Z717 70),Z4236,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u32 Z1627 32),Z5235,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2304,Z6591,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7416,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u51 Z955 51),(R Z4514 u29 29),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1843 u52 52),Z5480,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2436 112),(R Z6805 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3514,Z7537,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z306,Z3817,Z7738,Z306⟩,⟨(R u96 Z1238 96),Z4928,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6000,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,Z7100,Z2782,Z2782⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4066,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z5030,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2217,Z6367,Z2217,Z2217⟩,⟨(R (R Z3049 u115 115) u121 121),Z7327,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z762,Z4310,Z762,Z762⟩,⟨(R u96 Z1650 96),Z5268,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2339,Z6680,Z2339,Z2339⟩,⟨Z3331,Z7448,Z3331,Z3331⟩⟩,⟨⟨Z1017,Z4582,Z1017,Z1017⟩,⟨Z1866,Z5592,Z1866,Z1866⟩,⟨(R u112 Z2480 112),(R Z6837 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3557,(R Z7580 u89 89),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3566,(R (R Z7587 u89 89) u125 125),(R u65 Z30 65)⟩,⟨Z1023,Z4606,Z1023,Z1023⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5645,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),Z6843,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z318,Z3829,Z7745,Z318⟩,⟨(R u96 Z1247 96),Z4933,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6022,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2817 119),(R Z7118 u89 89),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,⟨(R u96 Z1458 96),Z5045,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2225,Z6384,Z2225,Z2225⟩,⟨(R Z3077 u52 52),(R Z7344 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z767,Z4330,Z767,Z767⟩,⟨(R u96 Z1655 96),Z5274,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2346 u125 125),Z6732,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,Z7454,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z146,Z3644,Z7609,Z146⟩,⟨(R u21 Z1096 21),Z4676,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1950 u6 6),(R Z5711 u29 29),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2557 113),(R Z6868 u125 125),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z359,Z3866,(R Z7775 u125 125),Z359⟩,⟨(R u74 Z1350 74),Z4950,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6234,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2864 u55 55),Z7140,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u29 29),Z4128,(R (R (R Z644 u5 5) u9 9) u29 29),(R (R (R Z644 u5 5) u9 9) u29 29)⟩,⟨(R u96 Z1547 96),(R Z5127 u29 29),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2241,(R Z6448 u125 125),Z2241,Z2241⟩,⟨Z3163,Z7367,Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4410,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5356,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2378 112),(R Z6768 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,(R Z7487 u125 125),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3699,(R Z7692 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R u21 Z1159 21),Z4722,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1977,Z5762,Z1977,Z1977⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7066,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3884,(R Z7816 u125 125),(R u74 Z498 74)⟩,⟨Z1394,Z4977,Z1394,Z1394⟩,⟨(R Z2162 u10 10),(R Z6306 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7170,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4198,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1599 96),Z5198,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2275 112),Z6552,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3235 u55 55),Z7402,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z930 u66 66),Z4482,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1796,Z5397,Z1796,Z1796⟩,⟨(R u48 Z2409 48),Z6790,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3464,(R Z7520 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3759,(R Z7715 u89 89),(R u70 Z287 70)⟩,⟨(R u32 Z1210 32),Z4904,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z5866,Z2018,Z2018⟩,⟨Z2768,Z7086,Z2768,Z2768⟩⟩,⟨⟨(R Z534 u9 9),Z4028,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1420 32),(R Z5002 u29 29),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2193,Z6342,Z2193,Z2193⟩,⟨Z3009,Z7310,Z3009,Z3009⟩⟩,⟨⟨Z738,Z4266,Z738,Z738⟩,⟨(R u32 Z1635 32),Z5257,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2311,Z6612,Z2311,Z2311⟩,⟨Z3318,(R Z7434 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z4534 u29 29),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u116 Z1850 116),Z5506,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2462 48),Z6811,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3522,(R Z7545 u125 125),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3615,Z7592,(R u1 Z45 1)⟩,⟨(R u116 Z1028 116),Z4628,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1911,Z5663,Z1911,Z1911⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z328,Z3842,Z7751,Z328⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z4937,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R u112 Z2064 112),Z6111,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2827 119),(R Z7123 u89 89),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u74 Z595 74),Z4084,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z5062 u29 29),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2229,(R Z6398 u125 125),Z2229,Z2229⟩,⟨(R u116 Z3086 116),(R Z7350 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z772,Z4362,Z772,Z772⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5284,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),(R Z6737 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,(R Z7460 u125 125),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z154,Z3663,Z7615,Z154⟩,⟨Z1108,Z4686,Z1108,Z1108⟩,⟨Z1956,(R Z5720 u29 29),Z1956,Z1956⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6882 u125 125),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z375 u6 6),Z3871,(R Z7781 u125 125),(R Z375 u6 6)⟩,⟨Z1360,Z4958,Z1360,Z1360⟩,⟨(R Z2130 u121 121),Z6254,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u119 Z2870 119),Z7145,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z652,(R Z4148 u29 29),Z652,Z652⟩,⟨(R u96 Z1557 96),(R Z5140 u29 29),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2248 48),(R Z6504 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3182,Z7375,Z3182,Z3182⟩⟩,⟨⟨Z894,(R Z4426 u29 29),Z894,Z894⟩,⟨(R Z1761 u66 66),(R Z5363 u29 29),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2388 112),Z6774,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3445,Z7492,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3706,(R Z7697 u89 89),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1180,(R Z4757 u29 29),Z1180,Z1180⟩,⟨(R Z1998 u55 55),Z5807,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7071 u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3978,(R Z7826 u125 125),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1404,Z4983,Z1404,Z1404⟩,⟨Z2168,Z6314,Z2168,Z2168⟩,⟨Z2988,Z7294,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z703 74),(R Z4212 u29 29),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1603 96),Z5213,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2285 112),(R Z6566 u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3256,Z7408,Z3256,Z3256⟩⟩,⟨⟨Z936,Z4494,Z936,Z936⟩,⟨(R (R Z1815 u67 67) u115 115),Z5434,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2429 112),(R Z6795 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3491,Z7524,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3763,(R Z7725 u89 89),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u32 Z1218 32),Z4921,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2022 119),Z5960,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2775,Z7092,Z2775,Z2775⟩⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,⟨(R u32 Z1430 32),Z5013,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,Z6349,Z2204,Z2204⟩,⟨(R u51 Z3019 51),Z7318,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z742,Z4282,Z742,Z742⟩,⟨(R u96 Z1643 96),(R Z5261 u29 29),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2315,Z6624,Z2315,Z2315⟩,⟨Z3322,(R Z7439 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z990,(R Z4542 u29 29),Z990,Z990⟩,⟨(R u116 Z1854 116),(R Z5541 u29 29),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2473 112),(R Z6817 u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3530,Z7558,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3619,Z7597,(R u1 Z92 1)⟩,⟨(R u116 Z1034 116),Z4642,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1922,Z5686,Z1922,Z1922⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6855 u125 125),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z341,Z3854,Z7761,Z341⟩,⟨Z1312,(R Z4941 u29 29),Z1312,Z1312⟩,⟨(R u112 Z2071 112),Z6130,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7128,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R u74 Z605 74),Z4094,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1519,Z5076,Z1519,Z1519⟩,⟨Z2233,Z6412,Z2233,Z2233⟩,⟨(R u116 Z3098 116),Z7354,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z777,Z4382,Z777,Z777⟩,⟨Z1712,Z5337,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z6741,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,Z7466,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z161,Z3670,Z7625,Z161⟩,⟨(R u70 Z1137 70),Z4694,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1960 70),(R Z5733 u29 29),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u116 Z2669 116),Z7055,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u70 Z380 70),Z3875,Z7794,(R u70 Z380 70)⟩,⟨Z1371,(R Z4968 u29 29),Z1371,Z1371⟩,⟨Z2136,Z6282,Z2136,Z2136⟩,⟨(R u116 Z2878 116),(R Z7151 u125 125),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R Z665 u73 73),Z4160,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1561 96),(R Z5145 u29 29),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2255 48),(R (R Z6532 u89 89) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3204,(R Z7382 u125 125),Z3204,Z3204⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4446,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,(R Z5368 u29 29),Z1770,Z1770⟩,⟨Z2401,Z6779,Z2401,Z2401⟩,⟨Z3451,Z7498,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3718,(R Z7703 u89 89),(R u65 Z233 65)⟩,⟨(R u119 Z1192 119),(R Z4802 u29 29),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2007,Z5814,Z2007,Z2007⟩,⟨Z2748,Z7075,Z2748,Z2748⟩⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,⟨(R Z1408 u89 89),Z4993,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u74 Z2172 74),Z6322,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z2995 u121 121),Z7299,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4230,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u96 Z1607 96),Z5225,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2295,Z6581,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7413,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u51 Z945 51),Z4506,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1822,(R Z5459 u29 29),Z1822,Z1822⟩,⟨(R u112 Z2433 112),Z6801,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3505,Z7532,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3810,Z7733,(R u70 (R Z299 u66 66) 70)⟩,⟨(R u96 Z1232 96),Z4925,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z5992,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2779,Z7097,Z2779,Z2779⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4058,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5020,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,Z6364,Z2209,Z2209⟩,⟨Z3044,Z7323,Z3044,Z3044⟩⟩,⟨⟨Z748,Z4298,Z748,Z748⟩,⟨(R u96 Z1647 96),(R Z5265 u29 29),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2332,(R Z6628 u125 125),Z2332,Z2332⟩,⟨Z3326,Z7444,Z3326,Z3326⟩⟩,⟨⟨(R Z1014 u52 52),Z4568,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1860 116),Z5545,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2477 112),(R Z6832 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3543,(R Z7566 u125 125),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3635,Z7603,(R u1 Z102 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4654,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1929,Z5704,Z1929,Z1929⟩,⟨(R u113 Z2553 113),Z6861,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3861,Z7769,(R Z349 u67 67)⟩,⟨(R Z1328 u10 10),Z4945,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2079,Z6152,Z2079,Z2079⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7135,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,⟨(R u32 Z1533 32),Z5082,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2237,Z6432,Z2237,Z2237⟩,⟨(R (R Z3128 u29 29) u57 57),(R Z7361 u125 125),(R (R Z3128 u29 29) u57 57),(R (R Z3128 u29 29) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4400,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1730,Z5346,Z1730,Z1730⟩,⟨(R u48 Z2364 48),(R Z6747 u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,Z7480,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z185,Z3680,(R Z7632 u125 125),Z185⟩,⟨(R Z1143 u85 85),Z4706,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u70 Z1968 70),(R Z5745 u29 29),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u116 Z2673 116),Z7060,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u70 Z391 70),Z3880,(R Z7802 u125 125),(R u70 Z391 70)⟩,⟨Z1376,Z4972,Z1376,Z1376⟩,⟨Z2144,(R Z6292 u125 125),Z2144,Z2144⟩,⟨Z2959,(R Z7157 u125 125),Z2959,Z2959⟩⟩,⟨⟨(R Z670 u73 73),Z4170,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1579 32),Z5194,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2266,Z6540,Z2266,Z2266⟩,⟨(R Z3208 u125 125),(R Z7397 u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z920,Z4462,Z920,Z920⟩,⟨(R u51 Z1782 51),Z5376,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2405 48),Z6784,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3456,(R Z7513 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3725,(R Z7709 u89 89),(R u70 Z277 70)⟩,⟨Z1201,(R Z4857 u29 29),Z1201,Z1201⟩,⟨Z2014,Z5844,Z2014,Z2014⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7081 u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,⟨Z1413,Z4997,Z1413,Z1413⟩,⟨(R u74 Z2181 74),Z6331,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u51 Z3004 51),Z7305,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z724,Z4242,Z724,Z724⟩,⟨(R u32 Z1628 32),(R Z5236 u29 29),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2305,Z6593,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7418,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u51 Z956 51),(R Z4518 u29 29),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1845,Z5484,Z1845,Z1845⟩,⟨(R u112 Z2437 112),(R Z6807 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3515,(R Z7538 u125 125),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z308,Z3823,Z7739,Z308⟩,⟨(R u96 Z1241 96),Z4929,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6004,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2783,Z7102,Z2783,Z2783⟩⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,⟨(R u96 Z1451 96),Z5033,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2218,Z6368,Z2218,Z2218⟩,⟨(R Z3050 u115 115),Z7329,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z763,Z4314,Z763,Z763⟩,⟨(R u96 Z1651 96),Z5269,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2342 u125 125),Z6684,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,Z7450,Z3333,Z3333⟩⟩,⟨⟨Z1018,Z4584,Z1018,Z1018⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨(R u112 Z2481 112),(R (R Z6838 u89 89) u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,(R Z7581 u89 89),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40941 ok40941)
