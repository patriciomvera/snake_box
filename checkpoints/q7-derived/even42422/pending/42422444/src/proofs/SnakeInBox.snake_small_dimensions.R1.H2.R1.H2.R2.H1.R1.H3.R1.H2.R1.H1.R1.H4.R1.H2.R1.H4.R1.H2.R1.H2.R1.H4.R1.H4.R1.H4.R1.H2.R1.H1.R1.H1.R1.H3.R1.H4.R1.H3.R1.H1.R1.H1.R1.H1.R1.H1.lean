import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37711 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 3506559) (lf 9076707919149887209540) (lf 1589410)) (node (lf 32439284441139) (lf 1135043456478969976) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 141300398063658) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684412239320891446) (lf 945837293393559572) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1243022086335823893) (lf 954852741669879836) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 67623924949019) (lf 7822194193255813709854) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 639588115450806284) (lf 1794139) (lf 1794139)) (node (lf 140204578889951) (lf 9076743924857162055706) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 121506572181645) (lf 1080958479508570156) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564849) (lf 9371900847131911159852) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 693632411296284686) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 1125990074984333348) (lf 3260709) (lf 3260709))) (node (node (lf 15637881001) (lf 918844286085726280) (lf 15637881001) (lf 15637881001)) (node (lf 12249052440094493409292) (lf 9298239996915272777818) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7449960523) (lf 1071934784425279502) (lf 7449960523) (lf 7449960523)) (node (lf 3293523) (lf 1071964470836232234) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42334217707533) (lf 918823943845543952) (lf 115456506216518) (lf 42334217707533)) (node (lf 93089501971846011145191444) (lf 6641602569237720039448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330785989) (lf 141304022384682) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445145505848) (lf 738675009069023258) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905055) (lf 819744752982736926) (lf 14429905055) (lf 14429905055)) (node (lf 4094074909) (lf 7379517376979811090472) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 8781316788803793485836) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105593) (lf 1071946878649942052) (lf 2105593) (lf 2105593))) (node (node (lf 14966579355) (lf 1080959579020197934) (lf 14966579355) (lf 14966579355)) (node (lf 1459212463857270853) (lf 9371783757939645825076) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778321) (lf 78068681326606) (lf 778321) (lf 778321)) (node (lf 3162419) (lf 130849266090022) (lf 3162419) (lf 3162419))) (node (node (lf 97318390243469) (lf 954875282128011340) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 738671705165406228) (lf 1695823) (lf 1695823)) (node (lf 62129856929839) (lf 738671705568083988) (lf 62129856929839) (lf 62129856929839)) (node (lf 3514795) (lf 115456506216490) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43433863553039) (lf 756694357796782104) (lf 1071967769774112842) (lf 43433863553039)) (node (lf 16577405111) (lf 7896044216647034552344) (lf 16577405111) (lf 16577405111)) (node (lf 12618104419557713788998) (lf 1157555959272161348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13946297033705294348346) (lf 909811792090578970) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12416393365) (lf 1134996726899245086) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 8043735271623384268840) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 76973598883852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440913) (lf 945846087204618276) (lf 3440913) (lf 3440913))) (node (node (lf 1319057) (lf 1116991674574110772) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 8043618185729653817398) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 1071934784022069262) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 137447141326886) (lf 3473729) (lf 3473729))) (node (node (lf 61026049777679) (lf 1117005968225271886) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480378728590) (lf 1125984577425514522) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13577380161132323209296) (lf 81371645394964) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3506545) (lf 111055641034802) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10035389090458612408332) (lf 981891931351760920) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639129) (lf 6862999529118679597084) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1071967769371164705) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 882790197145141274) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119859250954395) (lf 1080956280485314600) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819292319) (lf 9371765739143089799212) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 945832893065248780) (lf 16980353243) (lf 16980353243)) (node (lf 3326235) (lf 90167738679332) (lf 3326235) (lf 3326235))) (node (node (lf 3691323431) (lf 1135007172595253302) (lf 3691323431) (lf 3691323431)) (node (lf 58829174317131) (lf 8043744288718243676218) (lf 58829174317131) (lf 58829174317131)) (node (lf 15369543845) (lf 909805195021041678) (lf 15369543845) (lf 15369543845)) (node (lf 3244363) (lf 1108016358136594470) (lf 3244363) (lf 3244363))) (node (node (lf 3288702993) (lf 981902377450422358) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 1107975676205760545) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 81371645493268) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 127551134302258) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 11342651537) (lf 734172510832263184) (lf 8781695121958818873412) (lf 11342651537)) (node (lf 168229171806259) (lf 5829855753602429288464) (lf 168229171806259) (lf 168229171806259)) (node (lf 1089990970819895490) (lf 111059332055082) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204444672183) (lf 9076843000750429503508) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99516339658901) (lf 981891931620196380) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393243) (lf 6641611579735509680158) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626206978123) (lf 7453124193896525578252) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204310257855) (lf 9224416956638909235226) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8117288054694580748428) (lf 810743601377476654) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548465) (lf 7600959373956556062766) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 8559982882616152113166) (lf 14967070935) (lf 14967070935)) (node (lf 3424553) (lf 111055640805414) (lf 3424553) (lf 3424553))) (node (node (lf 58827831877675) (lf 954873085252239432) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 76970511835148) (lf 121509793849541) (lf 121509793849541)) (node (lf 7181262891) (lf 6051225691885624573972) (lf 7181262891) (lf 7181262891)) (node (lf 3424599) (lf 115454224416810) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1207006484530167821) (lf 954870333050617872) (lf 127551134302278) (lf 1207006484530167821)) (node (lf 846777897163456660) (lf 6715425574329711493144) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510330671253) (lf 141300800766002) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775325369) (lf 882790193923670042) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117659959279768) (lf 900827138461597726) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107741) (lf 9297996775047603634216) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 693631313126834188) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 882795691481841700) (lf 3318163) (lf 3318163))) (node (node (lf 12819095695) (lf 819754099167117364) (lf 12819095695) (lf 12819095695)) (node (lf 117111747322053) (lf 9371864822732938641460) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 945833992576614414) (lf 729169) (lf 729169)) (node (lf 3309875) (lf 107756837699622) (lf 3309875) (lf 3309875))) (node (node (lf 12684992677) (lf 1080976071694614604) (lf 12684992677) (lf 12684992677)) (node (lf 61028197523471) (lf 88520618721300) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 7453223277486374420500) (lf 61030076637231) (lf 61030076637231)) (node (lf 3228003) (lf 130849669234730) (lf 3228003) (lf 3228003)))) (node (node (node (lf 96217938927759) (lf 878297595049787416) (lf 8781695129655400267858) (lf 96217938927759)) (node (lf 3825655861) (lf 8043681219631762702360) (lf 3825655861) (lf 3825655861)) (node (lf 16577667287) (lf 111055641034785) (lf 16577667287) (lf 16577667287)) (node (lf 140204713140411) (lf 1125984577425588250) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 32437673631771) (lf 783718705078321192) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 9298140890235679752232) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 76970511908876) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 1107975676205875236) (lf 3178773) (lf 3178773))) (node (node (lf 1315079681447624741) (lf 900819991971561526) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12101532535098593321030) (lf 9371846809433940754486) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1990885) (lf 78070023602190) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 111058459639846) (lf 3178821) (lf 3178821))) (node (node (lf 131404458745999) (lf 1144027568137027662) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770998050958) (lf 90162772344865) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161131920359472) (lf 81368558419988) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3309941) (lf 7785201714) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11879456911) (lf 1144003925751349272) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 9298077833243826683932) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1157562556744679498) (lf 8120901657) (lf 8120901657)) (node (lf 16980598973) (lf 945840589646643226) (lf 16980598973) (lf 16980598973))) (node (node (lf 85835946946058649289785356) (lf 783720904101576748) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325151) (lf 9371783753541599313964) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 8781695091172493295628) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 909817292467552292) (lf 3473693) (lf 3473693))) (node (node (lf 26940786663461) (lf 918836589504331834) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246157188972619) (lf 9298140900131284402234) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129453998121) (lf 78073110773774) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375437) (lf 107756703334442) (lf 3375437) (lf 3375437))) (node (node (lf 7583703057) (lf 1135024764781297750) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 10804936742) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 8781532965983954173972) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375485) (lf 135247850012722) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 11275534480) (lf 774708755769425936) (lf 945866977925742662) (lf 11275534480)) (node (lf 33538661834789) (lf 6198817656675055681552) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 127550328487969) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371822262) (lf 1125981278891311124) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 98966516727957) (lf 1144003926019784732) (lf 98966516727957) (lf 98966516727957)) (node (lf 137451571470490) (lf 7896017198347805163550) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072694859) (lf 9076437672385918910476) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099197104318) (lf 9224480007033692536858) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302559) (lf 918829992434565166) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 9298086850338686091310) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 738668406764765198) (lf 14967038159) (lf 14967038159)) (node (lf 3195179) (lf 7784972326) (lf 3195179) (lf 3195179))) (node (node (lf 1342130966965354539) (lf 1080973872671359048) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 13758980237) (lf 141296773939214) (lf 13758980237) (lf 13758980237)) (node (lf 16174915757) (lf 7231817312605183361044) (lf 16174915757) (lf 16174915757)) (node (lf 3391835) (lf 135247849635882) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112711552966797) (lf 1080953530431176720) (lf 135247850012742) (lf 112711552966797)) (node (lf 103366241058964) (lf 7822230218754297856024) (lf 103366241058964) (lf 103366241058964)) (node (lf 972894631594852500) (lf 7785037857) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854497302006923448) (lf 1044919782924927002) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330573028833030774804) (lf 927848736225869854) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091067) (lf 8043681228427855724584) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 738667312487628812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 1044925280483098660) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 927840490224205876) (lf 1318945) (lf 1318945)) (node (lf 1026932878649893058) (lf 9371909858729212428340) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1827033) (lf 1107963581577871374) (lf 1827033) (lf 1827033)) (node (lf 3359031) (lf 107759924707366) (lf 3359031) (lf 3359031))) (node (node (lf 1433647) (lf 1144026468625399884) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 84665214181402) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735727) (lf 9076536755975767752724) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211625) (lf 137447141703722) (lf 3211625) (lf 3211625)))) (node (node (node (lf 95668115996815) (lf 878304192119652376) (lf 9224480037820018114642) (lf 95668115996815)) (node (lf 3825639465) (lf 9298122867041077215256) (lf 3825639465) (lf 3825639465)) (node (lf 16577716439) (lf 141302814277702) (lf 16577716439) (lf 16577716439)) (node (lf 140204578660539) (lf 945840589646479386) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1270064576834273307) (lf 900812295390167080) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228243487) (lf 7527082324569524437036) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 909804095509250060) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 7748515306650433257508) (lf 3375385) (lf 3375385))) (node (node (lf 99517413531813) (lf 954863187500105782) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906181) (lf 9371909859828724056118) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990819) (lf 78073110609934) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 1071972167417741350) (lf 3342661) (lf 3342661))) (node (node (lf 1071961176731410574) (lf 981901280086278228) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 90164651393057) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074449) (lf 81371645427732) (lf 132507192074449) (lf 132507192074449)) (node (lf 3309943) (lf 1044946171204288562) (lf 3309943) (lf 3309943)))) (node (node (node (lf 14026940557) (lf 774708756574732316) (lf 14026940557) (lf 14026940557)) (node (lf 9150418326558640242840) (lf 6346436652957855711262) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384921) (lf 1108013059601661985) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 1107970178647900186) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736230924) (lf 900814494413422636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516129) (lf 9371846803936382615596) (lf 516129) (lf 516129)) (node (lf 9298154428528259072156) (lf 666610813532012558) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408159) (lf 8781596025174830497828) (lf 3408159) (lf 3408159))) (node (node (lf 10920940896786848227366) (lf 963872585778118714) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 119860593516738) (lf 9372062984415078187066) (lf 119860593516738) (lf 119860593516738)) (node (lf 136905372803241) (lf 8781559984283183562766) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490125) (lf 127550328553514) (lf 3490125) (lf 3490125))) (node (node (lf 16174686383) (lf 1117012565295038554) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 115459526115366) (lf 14027399313) (lf 14027399313)) (node (lf 1675405039931916340) (lf 1071938082557181972) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3473789) (lf 945863679390826564) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 109962438312080) (lf 837759150552727568) (lf 1107996566926999622) (lf 109962438312080)) (node (lf 64324987412517) (lf 6862900447727854010392) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 17247928362) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 738675005982015514) (lf 2039929) (lf 2039929))) (node (node (lf 116560313417877) (lf 878296495940796446) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094124077) (lf 7527082322370501181480) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 666609714020384780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056889) (lf 90164651409444) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798350) (lf 954870335063883822) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 9371765743541136310324) (lf 1663171) (lf 1663171)) (node (lf 14966972575) (lf 7453223274187839537166) (lf 14966972575) (lf 14966972575)) (node (lf 3326251) (lf 4698030118) (lf 3326251) (lf 3326251))) (node (node (lf 26941055131661) (lf 1144024267454660680) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 78073983189006) (lf 121509793800333) (lf 121509793800333)) (node (lf 131956697825452) (lf 8781343814799604269076) (lf 131956697825452) (lf 131956697825452)) (node (lf 3408225) (lf 111058459639850) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112161730035853) (lf 734172511369134104) (lf 945866980207509578) (lf 112161730035853)) (node (lf 65425170161715) (lf 7822239225953552613400) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426781003847) (lf 141300398080068) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 1125984577425555482) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14563877013) (lf 981874339568369694) (lf 14563877013) (lf 14563877013)) (node (lf 12684992669) (lf 7896125290236420390952) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 76970511876108) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244301) (lf 1125990074983727140) (lf 3244301) (lf 3244301))) (node (node (lf 270353) (lf 963869287243235380) (lf 270353) (lf 270353)) (node (lf 5302198343) (lf 7379535399074901999670) (lf 5302198343) (lf 5302198343)) (node (lf 1810649) (lf 78070023536654) (lf 1810649) (lf 1810649)) (node (lf 3350935) (lf 115454224416806) (lf 3350935) (lf 3350935))) (node (node (lf 34637770743847) (lf 963883583041880142) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609439694991) (lf 84667093229594) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084812974) (lf 882786895388786708) (lf 139654084812974) (lf 139654084812974)) (node (lf 3408241) (lf 1071964470836232242) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1187857) (lf 954852741401444376) (lf 9224480053213180903534) (lf 1187857)) (node (lf 8120639529) (lf 7527046286976412385308) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 141303753916486) (lf 5973401673) (lf 5973401673)) (node (lf 1135045111048782010) (lf 1125984577425653786) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 120409073885339) (lf 954870334661230632) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 7379517379178834346028) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 1125976880844259340) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 909817289648947236) (lf 3490073) (lf 3490073))) (node (node (lf 1026919682362613922) (lf 981884785264377910) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15638143177) (lf 9371846811632964010042) (lf 15638143177) (lf 15638143177)) (node (lf 15638241477) (lf 7748515294555805351950) (lf 15638241477) (lf 15638241477)) (node (lf 3424585) (lf 1071984262045827110) (lf 3424585) (lf 3424585))) (node (node (lf 3288719401) (lf 1117009268907638868) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 1044925280483049505) (lf 5436448785) (lf 5436448785)) (node (lf 16175145137) (lf 909808493555761172) (lf 16175145137) (lf 16175145137)) (node (lf 3449251) (lf 115456506216498) (lf 3449251) (lf 3449251)))) (node (node (node (lf 29139004497941) (lf 837759151358033948) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 7895963155152276619294) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 135247850012705) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 9076707896060143026202) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103914386186381) (lf 954870334929666092) (lf 103914386186381) (lf 103914386186381)) (node (lf 401441) (lf 9371864818334892130348) (lf 401441) (lf 401441)) (node (lf 8523604059) (lf 666610817961197582) (lf 8523604059) (lf 8523604059)) (node (lf 3522847) (lf 8781695104366632828964) (lf 3522847) (lf 3522847))) (node (node (lf 12416524453) (lf 1080971125435793466) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 9298276015816687157320) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449384) (lf 9224317870850037137422) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162451) (lf 137447141163050) (lf 3162451) (lf 3162451))) (node (node (lf 11879653521) (lf 1117024659922944112) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 3355787297) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 7748542319452104507412) (lf 69827109511223) (lf 69827109511223)) (node (lf 3383707) (lf 1107993268392083524) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 319503) (lf 3539327) (lf 9224281871739832057924) (lf 319503)) (node (lf 1378133375436881971) (lf 1144050655733727352) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953392339) (lf 4697964577) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775538391) (lf 9076743921558627172372) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10182981059645553180693) (lf 954870333855924252) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 67623924883483) (lf 7895981169550786134046) (lf 67623924883483) (lf 67623924883483)) (node (lf 51133398278219) (lf 639588115719241740) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578824383) (lf 9224317877447106904090) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 121508719730837) (lf 1116987276527599660) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564833) (lf 8043744281021662281772) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 693632412638461966) (lf 8523604047) (lf 8523604047)) (node (lf 3309861) (lf 3355787302) (lf 3309861) (lf 3309861))) (node (node (lf 1044936280432255140) (lf 927851485340483656) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114912724082885) (lf 9298276025712291807322) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 9076870019049658892302) (lf 7449960491) (lf 7449960491)) (node (lf 3342675) (lf 107759924707370) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42334217805837) (lf 927831143100301328) (lf 1108000964973576262) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 6715389545532692463640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785941) (lf 4698030113) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955257345633878072) (lf 9224110711864247484442) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12215107736) (lf 837759151492251678) (lf 12215107736) (lf 12215107736)) (node (lf 8389107765) (lf 7896026211044618059816) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 666609718449569804) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105585) (lf 90167738417188) (lf 2105585) (lf 2105585))) (node (node (lf 105014032031887) (lf 1116988376039227438) (lf 105014032031887) (lf 105014032031887)) (node (lf 178125984563269) (lf 7896107282434980642868) (lf 178125984563269) (lf 178125984563269)) (node (lf 778273) (lf 882783596853903374) (lf 778273) (lf 778273)) (node (lf 3195187) (lf 7785037862) (lf 3195187) (lf 3195187))) (node (node (lf 11879686309) (lf 963882481382768716) (lf 11879686309) (lf 11879686309)) (node (lf 61028197556295) (lf 88520618459156) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 738671706104954900) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539297) (lf 1126015363751493674) (lf 3539297) (lf 3539297)))) (node (node (node (lf 3154370575) (lf 774708756306296856) (lf 9076870052035007725642) (lf 3154370575)) (node (lf 16577454263) (lf 9371783742546483036184) (lf 16577454263) (lf 16577454263)) (node (lf 12618104422856315822150) (lf 107759924707361) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 13946306040904549089338) (lf 945840589646413850) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 14563877013) (lf 1135014319085289502) (lf 14563877013) (lf 14563877013)) (node (lf 4228341815) (lf 9371900844932887904296) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 1107962482066243596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457297) (lf 1044925280483164196) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 1135006073083625524) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 7822320307239519846454) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 78073110544398) (lf 2105553) (lf 2105553)) (node (lf 3506497) (lf 945866977925742630) (lf 3506497) (lf 3506497))) (node (node (lf 91277957943850287122169870) (lf 1117005970372755534) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656526) (lf 1125984577896005658) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577380161132323209264) (lf 1107966880112754708) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539313) (lf 115454224416818) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9731956877) (lf 1080953530968047640) (lf 9731956877) (lf 9731956877)) (node (lf 16711622839) (lf 8043591149838238384156) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1157555959674814538) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 9076680874462378754074) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 119859250970779) (lf 1116985077504344104) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325175) (lf 7379535393577343860780) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 76973599145996) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 1107975676206039076) (lf 3375389) (lf 3375389))) (node (node (lf 3691372583) (lf 1144014371850010678) (lf 3691372583) (lf 3691372583)) (node (lf 58829979639883) (lf 9371909862027747311674) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 945833992576876558) (lf 1908841) (lf 1908841)) (node (lf 3260747) (lf 1126030756914511910) (lf 3260747) (lf 3260747))) (node (node (lf 7583703085) (lf 981902379597906006) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 2818883617) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 1125981278890770452) (lf 16846315731) (lf 16846315731)) (node (lf 3244411) (lf 1108013059601662002) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 13490135185) (lf 734173610343907344) (lf 9076843027138708570180) (lf 13490135185)) (node (lf 1482805) (lf 6346364587667236257808) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 141300800765994) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775308983) (lf 1071938082960162836) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117108525703317) (lf 1080953531236483100) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001528610971) (lf 6862999530218191224862) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398212635) (lf 8559928838321111941132) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099734106334) (lf 9076870025646728658970) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117414157133615939732) (lf 819750800632234030) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105533) (lf 8855337970971087274030) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 8781343811501069385742) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 115454224187430) (lf 3457321) (lf 3457321))) (node (node (lf 1342104577880981547) (lf 963880282359513160) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13758980293) (lf 1157555955514064908) (lf 13758980293) (lf 13758980293)) (node (lf 16980517093) (lf 693635709025861652) (lf 16980517093) (lf 16980517093)) (node (lf 3473751) (lf 127550328717354) (lf 3473751) (lf 3473751)))) (node (node (node (lf 95118293082253) (lf 963859940119330832) (lf 1108013059601662022) (lf 95118293082253)) (node (lf 103366442524836) (lf 6862999526919656341528) (lf 103366442524836) (lf 103366442524836)) (node (lf 990910679573217476) (lf 127550328553505) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153058410315186392) (lf 84667093270554) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14362787998) (lf 918823944785068062) (lf 14362787998) (lf 14362787998)) (node (lf 12685107381) (lf 9371783751342576058408) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 9224065668171392303116) (lf 138003676356819) (lf 138003676356819)) (node (lf 3350935) (lf 90164651442212) (lf 3350935) (lf 3350935))) (node (node (lf 14966579343) (lf 837768497676632116) (lf 14966579343) (lf 14966579343)) (node (lf 125908377215173) (lf 9298113875234985246772) (lf 125908377215173) (lf 125908377215173)) (node (lf 663585) (lf 1044913185855160334) (lf 663585) (lf 663585)) (node (lf 3326259) (lf 909834881834975270) (lf 3326259) (lf 3326259))) (node (node (lf 11611185293) (lf 1117004868713644108) (lf 11611185293) (lf 11611185293)) (node (lf 100948774286038799349235726) (lf 945837291111456788) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 7748371182666264117268) (lf 69826438094895) (lf 69826438094895)) (node (lf 3260771) (lf 1108016358136594474) (lf 3260771) (lf 3260771)))) (node (node (node (lf 113810124972175) (lf 810737553325326360) (lf 9076843034835289964626) (lf 113810124972175)) (node (lf 3825655849) (lf 9371846792941266337816) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 111059332055110) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067229403) (lf 882790193923768346) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 50029859676187) (lf 810740302842593320) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 9371927866530652176424) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 1071933684510441484) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 1125990074983792676) (lf 3277077) (lf 3277077))) (node (node (lf 160531650773029) (lf 918834390481076278) (lf 160531650773029) (lf 160531650773029)) (node (lf 12101532535098593321028) (lf 9371864823832450269238) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1876163) (lf 909805195020877838) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 1107996566926999590) (lf 3195205) (lf 3195205))) (node (node (lf 104465417232526) (lf 963886879429279828) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 90163309215777) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 909808493555695636) (lf 16175194345) (lf 16175194345)) (node (lf 3211639) (lf 135247849635890) (lf 3211639) (lf 3211639)))) (node (node (node (lf 14026940559) (lf 734173611149213724) (lf 14026940559) (lf 14026940559)) (node (lf 12416524441) (lf 8043735265026314502172) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 115456506216481) (lf 14564384981) (lf 14564384981)) (node (lf 139105067049149) (lf 1044919782925189146) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127537679366701088780) (lf 810742501865848876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9371806279240076607646) (lf 7822320301741961707564) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353229) (lf 9076842996352382992396) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 9076707901557701165092) (lf 3490077) (lf 3490077))) (node (node (lf 31338833174565) (lf 927843788759089210) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416455883) (lf 9371927876426256826426) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 1107963581578133518) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 4698030122) (lf 3391821) (lf 3391821))) (node (node (lf 11879702701) (lf 1144031964036055126) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 141300398063654) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 882786898610257940) (lf 68727329169461) (lf 68727329169461)) (node (lf 3391869) (lf 137447141703730) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 13423018128) (lf 783715955024183312) (lf 1044946171204288582) (lf 13423018128)) (node (lf 33538661834773) (lf 6346391609265000529936) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158341) (lf 141302814277674) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117028513516011702) (lf 738675003834531866) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 116558702772373) (lf 756694358199435294) (lf 116558702772373) (lf 116558702772373)) (node (lf 137451705688218) (lf 8043591150937750011934) (lf 137451705688218) (lf 137451705688218)) (node (lf 50033349713947) (lf 6051198665889813790732) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881518900173848766) (lf 90162772361252) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551816850933027127310) (lf 927837191689322542) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 2105521) (lf 9371873826633658515502) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 738668407033200654) (lf 17114587351) (lf 17114587351)) (node (lf 3244331) (lf 135247849406502) (lf 3244331) (lf 3244331))) (node (node (lf 1342130966965370923) (lf 1080973874818842696) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14027432133) (lf 78068144414734) (lf 14027432133) (lf 14027432133)) (node (lf 16980222125) (lf 693635711173345300) (lf 16980222125) (lf 16980222125)) (node (lf 3440987) (lf 137447141326890) (lf 3440987) (lf 3440987)))) (node (node (node (lf 94568470151309) (lf 1116982327450206224) (lf 137447141703750) (lf 94568470151309)) (node (lf 1499191) (lf 7896017195049270280216) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 135247849472033) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058409375531192) (lf 1071941381091803162) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1261056277933719577) (lf 954852741804097566) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685058221) (lf 9371846801737359360040) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356763) (lf 76968632827916) (lf 138003676356763) (lf 138003676356763)) (node (lf 3514795) (lf 1071946878649974820) (lf 3514795) (lf 3514795))) (node (node (lf 270367) (lf 927848737702264884) (lf 270367) (lf 270367)) (node (lf 1026937276696404162) (lf 9150566944242804670516) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1827025) (lf 1125977980355788814) (lf 1827025) (lf 1827025)) (node (lf 3359035) (lf 1107993268392067110) (lf 3359035) (lf 3359035))) (node (node (lf 26941189349415) (lf 954876381639639118) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 141297579278362) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191861423) (lf 9224110708565712601108) (lf 132507191861423) (lf 132507191861423)) (node (lf 3285391) (lf 107756837699634) (lf 3285391) (lf 3285391)))) (node (node (node (lf 113260302041231) (lf 900809545872900120) (lf 1071984262448529512) (lf 113260302041231)) (node (lf 3825639449) (lf 6641539521041959993372) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 141303216980038) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144052860663513306) (lf 1044919782925025306) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1270064576834289691) (lf 918826693899681832) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341871) (lf 7822230229749414133804) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 945832893065084940) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 8781532974780047196196) (lf 3408153) (lf 3408153))) (node (node (lf 810742502202319010) (lf 954870335600754742) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270277) (lf 9371927874227233570870) (lf 14564270277) (lf 14564270277)) (node (lf 1597603) (lf 1107963581577969678) (lf 1597603) (lf 1597603)) (node (lf 3162439) (lf 115456506216486) (lf 3162439) (lf 3162439))) (node (node (lf 130854635823246) (lf 1080980469741125716) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436465169) (lf 141298250596388) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074417) (lf 1125981278890704916) (lf 132507192074417) (lf 132507192074417)) (node (lf 3375481) (lf 1071967769371164722) (lf 3375481) (lf 3375481)))) (node (node (node (lf 14027202705) (lf 783715955829489692) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 6420223629252828135454) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1157562558757945448) (lf 14564368585) (lf 14564368585)) (node (lf 69827243729007) (lf 1125984577425817626) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86322065875085) (lf 918828892922937388) (lf 86322065875085) (lf 86322065875085)) (node (lf 1056831) (lf 7822338316140471222316) (lf 1056831) (lf 1056831)) (node (lf 1826911) (lf 666610814874189838) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 945846089486581796) (lf 3440927) (lf 3440927))) (node (node (lf 10920940896786848227364) (lf 981886984287633466) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1679437) (lf 8855365006862502707272) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 9224281842053018107918) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359055) (lf 130849266090026) (lf 3359055) (lf 3359055))) (node (node (lf 11879686313) (lf 1117012567442522202) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 141302814277670) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 81371645657108) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3506557) (lf 1044942872669372484) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1155085) (lf 878304191582781456) (lf 1126010965704917062) (lf 1155085)) (node (lf 64324987412501) (lf 6715371531134182948888) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 135247849406497) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393833) (lf 7453223280784909303834) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282224793) (lf 783715955963707422) (lf 12282224793) (lf 12282224793)) (node (lf 4094124061) (lf 8043591156435308150824) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 7231790286609372577804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056881) (lf 909817289648685092) (lf 1056881) (lf 1056881))) (node (node (lf 10551960982613844549646) (lf 963865988708352046) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1728707) (lf 7379535397975390371892) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 8560027918612425900046) (lf 17114587295) (lf 17114587295)) (node (lf 3506477) (lf 111055640870950) (lf 3506477) (lf 3506477))) (node (node (lf 33538124898341) (lf 1144024269602144328) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758931085) (lf 141296774201358) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 693635714260353044) (lf 138554572898476) (lf 138554572898476)) (node (lf 3440993) (lf 1107996566926999594) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1171471) (lf 878287699444989976) (lf 9076743951245441122378) (lf 1171471)) (node (lf 65424633258023) (lf 7896026202248525037592) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 1157536168062566468) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727732002875) (lf 84665751126042) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1515673) (lf 981891931754414110) (lf 1515673) (lf 1515673)) (node (lf 16980091053) (lf 8043699242826365239336) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 909804095509151756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 882795691481907236) (lf 3326221) (lf 3326221))) (node (node (lf 1319071) (lf 981883685752750132) (lf 1319071) (lf 1319071)) (node (lf 5839069255) (lf 7527109351664846848054) (lf 5839069255) (lf 5839069255)) (node (lf 1810641) (lf 909805195020812302) (lf 1810641) (lf 1810641)) (node (lf 3375425) (lf 130849266253862) (lf 3375425) (lf 3375425))) (node (node (lf 25841409253391) (lf 981897979403911246) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 84671052955674) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957436039342) (lf 909808493555662868) (lf 131957436039342) (lf 131957436039342)) (node (lf 3441009) (lf 107759924707378) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10035389081661512728588) (lf 954870333587488792) (lf 1126035154961088628) (lf 10035389081661512728588)) (node (lf 8120639513) (lf 7822194192156302082076) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 141304022384710) (lf 8120901719) (lf 8120901719)) (node (lf 1144052310303523002) (lf 882790194058133530) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 120409073901723) (lf 963862690173468712) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 7527091331768779194412) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 882782497476739084) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 945846087204782116) (lf 3522841) (lf 3522841))) (node (node (lf 1026919682631049378) (lf 981891933365026870) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1044953874766045380) (lf 7896125300132025040954) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15638241445) (lf 8560172033800502018062) (lf 15638241445) (lf 15638241445)) (node (lf 3457353) (lf 127551134302246) (lf 3457353) (lf 3457353))) (node (node (lf 3288719377) (lf 1135023665269669972) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 1157555957124677668) (lf 7583965257) (lf 7583965257)) (node (lf 16174948529) (lf 945837291111596052) (lf 16174948529) (lf 16174948529)) (node (lf 3473785) (lf 1108000964973576242) (lf 3473785) (lf 3473785)))) (node (node (node (lf 46731190542357) (lf 900809546141335580) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450027) (lf 6641602572536254922782) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564270233) (lf 135248588226676) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 9224281848650087874586) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 121506572230797) (lf 963864889196724268) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788214909369626001440) (lf 7896161321232462676012) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 6051225688587089690638) (lf 6376087583) (lf 6376087583)) (node (lf 3178789) (lf 1071946879053185060) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160357) (lf 1116994973108994106) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458639373) (lf 9372062992111659581512) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992018976014504) (lf 8781695092272004923406) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3195219) (lf 107756837699626) (lf 3195219) (lf 3195219))) (node (node (lf 16174686377) (lf 1135039058432458864) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 10804936746) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 909808496374530068) (lf 66528440148023) (lf 66528440148023)) (node (lf 3408255) (lf 1126007667170000964) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 581647) (lf 734170311808974864) (lf 9076743947946906239044) (lf 581647)) (node (lf 168228903354419) (lf 1144052854756982908) (lf 168228903354419) (lf 168228903354419)) (node (lf 981902380739748034) (lf 17247551530) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905775538359) (lf 8781695095570539806740) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1243039680132481045) (lf 963859940924637212) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 94905178124558541550665754) (lf 8043555122140730982430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978131) (lf 639588116256112652) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204310388959) (lf 8781695098869074690074) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121508719730829) (lf 1135001675037114412) (lf 121508719730829) (lf 121508719730829)) (node (lf 2105535) (lf 9371909854331165917228) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 7453178238191565750286) (lf 6375989279) (lf 6375989279)) (node (lf 3326245) (lf 107756703268902) (lf 3326245) (lf 3326245))) (node (node (lf 32438747504683) (lf 927851487487967304) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432139) (lf 9372063002007264231514) (lf 14027432139) (lf 14027432139)) (node (lf 8255266891) (lf 9224443971639603740686) (lf 8255266891) (lf 8255266891)) (node (lf 3391829) (lf 1126007667169984554) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1206988891270283277) (lf 927848735286345744) (lf 1126015363751493702) (lf 1206988891270283277)) (node (lf 101716973625493) (lf 7822194189957278826520) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 10805100594) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456473) (lf 84665214222362) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14362591384) (lf 878304192522305566) (lf 14362591384) (lf 14362591384)) (node (lf 4094009373) (lf 7379535391378320605224) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 9076464693983683182604) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 1107975676205776932) (lf 3187075) (lf 3187075))) (node (node (lf 122606218076303) (lf 1135002774548742190) (lf 122606218076303) (lf 122606218076303)) (node (lf 178126521434181) (lf 9371846808334429126708) (lf 178126521434181) (lf 178126521434181)) (node (lf 761945) (lf 78070023503886) (lf 761945) (lf 761945)) (node (lf 3227955) (lf 135247849472038) (lf 3227955) (lf 3227955))) (node (node (lf 11879686285) (lf 981896879892283468) (lf 11879686285) (lf 11879686285)) (node (lf 43435743043599) (lf 81366679298068) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 7231862348601457147924) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162467) (lf 1071984262045827114) (lf 3162467) (lf 3162467)))) (node (node (node (lf 5301854223) (lf 878296495538143256) (lf 1107996566927343690) (lf 5301854223)) (node (lf 135252682408119) (lf 7822320290746845429784) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804250415315) (lf 1107993268392067105) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140467) (lf 1071941381091835930) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 14564139161) (lf 1144003926154002462) (lf 14564139161) (lf 14564139161)) (node (lf 4228341807) (lf 8043744278822639026216) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 1125976880844161036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490065) (lf 1071946878650040356) (lf 3490065) (lf 3490065))) (node (node (lf 1351717) (lf 1144013272338382900) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445732885817342951584) (lf 1125977980355821582) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522881) (lf 1044946171204288550) (lf 3522881) (lf 3522881))) (node (node (lf 91277957943850287122137102) (lf 1135020366734786638) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297806) (lf 1157562553523453978) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323012656) (lf 81367216242708) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3178869) (lf 127550328717362) (lf 3178869) (lf 3178869)))) (node (node (node (lf 97316511015053) (lf 1116982327987077144) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622761) (lf 7822338307344378200092) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 141300801110090) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 9224254827052323602458) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1286173) (lf 1134999476013858856) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 7527109346167288709164) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 1125976880844423180) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 7748542328248197529636) (lf 3391773) (lf 3391773))) (node (node (lf 1324087980348211239) (lf 900822190994817082) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486246156383649867) (lf 8855419042361449857082) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66528037642313) (lf 1044913185855422478) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293515) (lf 135247850012710) (lf 3293515) (lf 3293515))) (node (node (lf 3288670225) (lf 1080981569252753494) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 10804871206) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 882786895523250196) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277179) (lf 130849669234738) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 13490266257) (lf 878288798419763216) (lf 1071964471239229508) (lf 13490266257)) (node (lf 31339638579237) (lf 6420151563962208682000) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 115454224187425) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 9076870022348193775636) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136316053) (lf 1116982328255512604) (lf 117110136316053) (lf 117110136316053)) (node (lf 104466222637210) (lf 7379508364282998194206) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909905995) (lf 8781289767206029213708) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099734106302) (lf 9224443978236673507354) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8117414157133615939724) (lf 837765199141748782) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 9371846805035894243374) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 9076491716680959082510) (lf 17114587355) (lf 17114587355)) (node (lf 3506473) (lf 127550328487974) (lf 3506473) (lf 3506473))) (node (node (lf 10994736881380318609451) (lf 981894680869027912) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 112713566560397) (lf 693632416597884942) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517069) (lf 693635709294297108) (lf 16980517069) (lf 16980517069)) (node (lf 3539287) (lf 130849266253866) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112710479126669) (lf 981874338628845584) (lf 130849669234758) (lf 112710479126669)) (node (lf 103366442524820) (lf 7379508360984463310872) (lf 103366442524820) (lf 103366442524820)) (node (lf 8117540287063797563540) (lf 130849266090017) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058410315186360) (lf 909811792090546202) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1253401) (lf 918841536971112478) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 7822320299542938452008) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 738667308058443788) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 909817289648717860) (lf 3416479) (lf 3416479))) (node (node (lf 14966841503) (lf 900818892459933748) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 9371900851529957670964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194915959185433296928) (lf 1071934784022036494) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 945863679390810150) (lf 3391797) (lf 3391797))) (node (node (lf 12684992653) (lf 1135019267223158860) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929465358) (lf 1044916484390002708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666798638) (lf 8781388850795878055956) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3309923) (lf 1126030756914511914) (lf 3309923) (lf 3309923)))) (node (node (node (lf 113811198713999) (lf 819744752580083736) (lf 9076870056433054236754) (lf 113811198713999)) (node (lf 3825655833) (lf 9371864807339775852568) (lf 3825655833) (lf 3825655833)) (node (lf 14967038163) (lf 141300800766022) (lf 14967038163) (lf 14967038163)) (node (lf 139105067229371) (lf 84667093368858) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 50031738724379) (lf 819747502097350696) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 6862999537914772619308) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 1125976880844193804) (lf 8389369947) (lf 8389369947)) (node (lf 3293461) (lf 882795691616272420) (lf 3293461) (lf 3293461))) (node (node (lf 160532187643941) (lf 927841589735833654) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107132035269) (lf 9371900852629469298742) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876131) (lf 945833992576712718) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 1126010965704917030) (lf 3260741) (lf 3260741))) (node (node (lf 130854635831471) (lf 963886881576763476) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436465229) (lf 90168610930724) (lf 5436465229) (lf 5436465229)) (node (lf 16175194321) (lf 945837291111530516) (lf 16175194321) (lf 16175194321)) (node (lf 3252619) (lf 137447141326898) (lf 3252619) (lf 3252619)))) (node (node (node (lf 114910844559503) (lf 878288799225069596) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622825) (lf 9298113862040845713436) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 141301337981010) (lf 14564384969) (lf 14564384969)) (node (lf 16980353213) (lf 1071941381092065306) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127663781805736280084) (lf 819749701120606252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516157) (lf 7896107278036934131756) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 1107962482066882572) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 9224281854147646013476) (lf 3522845) (lf 3522845))) (node (node (lf 57727112241189) (lf 954865386523361338) (lf 57727112241189) (lf 57727112241189)) (node (lf 113263389532354) (lf 9298239979323086733370) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621361843598065704) (lf 7748542316153569624078) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440973) (lf 111055640870954) (lf 3440973) (lf 3440973))) (node (node (lf 11879702697) (lf 1080983768276009050) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 17247551526) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768852) (lf 909808493555925012) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3416479) (lf 1126035154961088562) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 13423149200) (lf 810737552788455440) (lf 1071967769371164742) (lf 13423149200)) (node (lf 64325524299827) (lf 6346391613663047041048) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 141303216980010) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371592886) (lf 738675004102967322) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 954862087519273109) (lf 878294296917508126) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548349) (lf 7527055300772736909352) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 666609713215078412) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056895) (lf 90163309232164) (lf 1056895) (lf 1056895))) (node (node (lf 10551960966121102983182) (lf 927848737299611694) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 9445588753034933305504) (lf 6863008549512073887796) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 738668407570071566) (lf 14967038111) (lf 14967038111)) (node (lf 3260715) (lf 137447141097510) (lf 3260715) (lf 3260715))) (node (node (lf 1417261) (lf 1117002669690388552) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 78073983025166) (lf 14027432077) (lf 14027432077)) (node (lf 138554573095116) (lf 7748326146669990330388) (lf 138554573095116) (lf 138554573095116)) (node (lf 3318163) (lf 945866977925742634) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112160656195725) (lf 1134996725959720976) (lf 1126035154961088582) (lf 112160656195725)) (node (lf 31339772796967) (lf 9371756720948718764056) (lf 31339772796967) (lf 31339772796967)) (node (lf 990910679573102740) (lf 137447141163041) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056315) (lf 84670180278298) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774804) (lf 954870333990141982) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685058205) (lf 7600977385056530694184) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 76969169698828) (lf 138003407855819) (lf 138003407855819)) (node (lf 3547567) (lf 90167738449956) (lf 3547567) (lf 3547567))) (node (node (lf 270365) (lf 954862087988478004) (lf 270365) (lf 270365)) (node (lf 1026937276964839618) (lf 9298140896832749518900) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2105567) (lf 78068681359374) (lf 2105567) (lf 2105567)) (node (lf 3391803) (lf 1126007667169984550) (lf 3391803) (lf 3391803))) (node (node (lf 26941189349391) (lf 954876383787122766) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967695) (lf 84671052791834) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773255855) (lf 81366679339028) (lf 140203773255855) (lf 140203773255855)) (node (lf 3309935) (lf 909834881834975282) (lf 3309935) (lf 3309935)))) (node (node (node (lf 113261375783055) (lf 927831143637172248) (lf 9076870068527682142312) (lf 113261375783055)) (node (lf 8120639541) (lf 6715389547731715719196) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 10805477446) (lf 1777753) (lf 1777753)) (node (lf 1144052860663513274) (lf 84670180376602) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 102815008792731) (lf 927833893154439208) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 7896017206044386557996) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 1044912086343630860) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 882795694703280164) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113757855906) (lf 963870386754863158) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638012101) (lf 7896107285733515526202) (lf 15638012101) (lf 15638012101)) (node (lf 133056209371298) (lf 1125977980355887118) (lf 133056209371298) (lf 133056209371298)) (node (lf 3211591) (lf 1108000964973576230) (lf 3211591) (lf 3211591))) (node (node (lf 1450033) (lf 1080980471888609364) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 1157536165915082788) (lf 5436448841) (lf 5436448841)) (node (lf 132507191877809) (lf 882786895388885012) (lf 132507191877809) (lf 132507191877809)) (node (lf 3408249) (lf 111058459639858) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7674638256168252850316) (lf 810737553593761820) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33539064487979) (lf 7379454321087469649950) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 1157560360137310318) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634747998) (lf 8781559990880253329434) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 103914386186389) (lf 927836092177694764) (lf 103914386186389) (lf 103914386186389)) (node (lf 499745) (lf 7896125292435443646508) (lf 499745) (lf 499745)) (node (lf 6376087639) (lf 7748299121773691174926) (lf 6376087639) (lf 6376087639)) (node (lf 3473695) (lf 9076743930354720194596) (lf 3473695) (lf 3473695))) (node (node (lf 11879653541) (lf 981891933633462330) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 9371873840927309676616) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835670185) (lf 8781596013080202592270) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408207) (lf 7785037866) (lf 3408207) (lf 3408207))) (node (node (lf 11879686289) (lf 1135026963804553306) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 141303216980006) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 1107966880113016852) (lf 2023543) (lf 2023543)) (node (lf 3539325) (lf 1071964470836248644) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 24740957921293) (lf 900809545336029200) (lf 1044950569250865222) (lf 24740957921293)) (node (lf 64325255864357) (lf 7895963151853741735960) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 141303753916458) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950943288) (lf 7748371185964799000602) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429708441) (lf 878297595452440606) (lf 14429708441) (lf 14429708441)) (node (lf 8389107771) (lf 9371756729744811786280) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 666609715362562060) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105599) (lf 945846087204519972) (lf 2105599) (lf 2105599))) (node (node (lf 10671579279) (lf 981880387217866798) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 7896044232040197341236) (lf 1613893) (lf 1613893)) (node (lf 9371950412022486253726) (lf 8781388847497343172622) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3457327) (lf 115454224252966) (lf 3457327) (lf 3457327))) (node (node (lf 24741897609229) (lf 927853684363739212) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 1071934785297694734) (lf 14832738445) (lf 14832738445)) (node (lf 138553767592108) (lf 9076491719979493965844) (lf 138553767592108) (lf 138553767592108)) (node (lf 3473761) (lf 1126010965704917034) (lf 3473761) (lf 3473761)))) (node (node (node (lf 25840603766799) (lf 734173610880778264) (lf 9224317903835385970762) (lf 25840603766799)) (node (lf 65425170161703) (lf 8043600154838469885976) (lf 65425170161703) (lf 65425170161703)) (node (lf 12617996333166656897094) (lf 945863679390810145) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 68727731871803) (lf 882790193923702810) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1777817) (lf 1080953531370700830) (lf 1777817) (lf 1777817)) (node (lf 16980091037) (lf 9371864816135868874792) (lf 16980091037) (lf 16980091037)) (node (lf 8191345281055680184474) (lf 945832893064986636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375377) (lf 90164651507748) (lf 3375377) (lf 3375377))) (node (node (lf 1319069) (lf 981891933230809140) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 7822257256844736544822) (lf 5839118407) (lf 5839118407)) (node (lf 2105565) (lf 945833992576647182) (lf 2105565) (lf 2105565)) (node (lf 3408193) (lf 7785201702) (lf 3408193) (lf 3408193))) (node (node (lf 61026049810471) (lf 981897981551394894) (lf 61026049810471) (lf 61026049810471)) (node (lf 131406606491791) (lf 1157536165243994138) (lf 131406606491791) (lf 131406606491791)) (node (lf 139654017433774) (lf 945837291111497748) (lf 139654017433774) (lf 139654017433774)) (node (lf 3457393) (lf 1107993268392067122) (lf 3457393) (lf 3457393)))) (node (node (node (lf 82209907429036952849072140) (lf 963859940656201752) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 7895981168451274506268) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1157540566511796298) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 7453367395972985421850) (lf 2072701) (lf 2072701))) (node (node (lf 102265185861787) (lf 981877088682983464) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325179) (lf 7822239236948668891180) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 7748515293456293724172) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 1044925280483328036) (lf 3277083) (lf 3277083))) (node (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 1876165) (lf 8781532962685419290638) (lf 1876165) (lf 1876165)) (node (lf 3539273) (lf 1108013059601661990) (lf 3539273) (lf 3539273))) (node (node (lf 7583703087) (lf 1144030864524427348) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 90167738400801) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464106941382832) (lf 1044916484390141972) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3506553) (lf 1126015363751493682) (lf 3506553) (lf 3506553)))) (node (node (node (lf 46732801155093) (lf 918823944650850332) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 7379472335485979164702) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711884953) (lf 5682236762817187397644) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 8781596019677272358938) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121508719730843) (lf 981879287706239020) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564861) (lf 8043735273822407524396) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 693632410490978318) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 9076870031144286797860) (lf 3195173) (lf 3195173))) (node (node (lf 15637749925) (lf 1135009371618508858) (lf 15637749925) (lf 15637749925)) (node (lf 12249052440094493458500) (lf 8043735291414593568844) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1117020815994978472) (lf 1044913186661007374) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3227987) (lf 909834881834975274) (lf 3227987) (lf 3227987))) (node (node (lf 16174686353) (lf 1144046257687216240) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 17247387690) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 9076707892761608142868) (lf 69826975031351) (lf 69826975031351)) (node (lf 3441023) (lf 7748542345840383574084) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 581671) (lf 878285499884830736) (lf 9224317900536851087428) (lf 581671)) (node (lf 168229171789875) (lf 1144052856904466556) (lf 168229171789875) (lf 168229171789875)) (node (lf 1089988771796639938) (lf 111055640805409) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204444672215) (lf 1044916485195890708) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039680132513813) (lf 981874339434151964) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 94905178124558541550600218) (lf 9150359766565317345310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278171) (lf 639588117598289932) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204310388927) (lf 1044919783730774042) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6936696433977169445004) (lf 1144008874291871788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548473) (lf 9371927868729675431980) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 7748326143371455447054) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 4697964582) (lf 3211559) (lf 3211559))) (node (node (lf 58827026571307) (lf 954873083104755784) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 882782497342234636) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255266859) (lf 1107963581578510350) (lf 8255266859) (lf 8255266859)) (node (lf 3359063) (lf 111055641034794) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1207006484530069517) (lf 954852740864573456) (lf 1071984262045827142) (lf 1207006484530069517)) (node (lf 103915996881045) (lf 7895981166252251250712) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 8657616946) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456441) (lf 84665751093274) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14362787992) (lf 900809546275553310) (lf 14362787992) (lf 14362787992)) (node (lf 8389107757) (lf 8043618178033072422952) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139035) (lf 693631311784656908) (lf 138003542139035) (lf 138003542139035)) (node (lf 3252619) (lf 90163309264932) (lf 3252619) (lf 3252619))) (node (node (lf 122608365592731) (lf 1144009973803499566) (lf 122608365592731) (lf 122608365592731)) (node (lf 178126521466949) (lf 7896125296833490157620) (lf 178126521466949) (lf 178126521466949)) (node (lf 761889) (lf 909805195020779534) (lf 761889) (lf 761889)) (node (lf 3277107) (lf 137447141163046) (lf 3277107) (lf 3277107))) (node (node (lf 103915460010125) (lf 981896882039767116) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 882786895388745748) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 738671707447132180) (lf 62129856700463) (lf 62129856700463)) (node (lf 3195235) (lf 1108013059601661994) (lf 3195235) (lf 3195235)))) (node (node (node (lf 43433863667727) (lf 783715955561054232) (lf 9224480033421971603530) (lf 43433863667727)) (node (lf 1515577) (lf 7896107267041817853976) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 1157562556342026308) (lf 14564384979) (lf 14564384979)) (node (lf 140204713140443) (lf 84670180311066) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1269787) (lf 774711505823563816) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 9371909852132142661672) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 76969169731596) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 90167738515492) (lf 3522833) (lf 3522833))) (node (node (lf 29140078370853) (lf 837769597188259894) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745223) (lf 8043681236124437119030) (lf 57730333745223) (lf 57730333745223)) (node (lf 2900074) (lf 882783596854001678) (lf 2900074) (lf 2900074)) (node (lf 3547567) (lf 1071967769371164710) (lf 3547567) (lf 3547567))) (node (node (lf 131403519221903) (lf 1144027565989544014) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065200782) (lf 141298250334244) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 111225898279995991730552880) (lf 882786895388819476) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3277173) (lf 130849266253874) (lf 3277173) (lf 3277173)))) (node (node (node (lf 114908697059469) (lf 1134996726496591896) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622745) (lf 8043699236229295472668) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1157560357721391178) (lf 5973286937) (lf 5973286937)) (node (lf 16980599005) (lf 909811792090808346) (lf 16980599005) (lf 16980599005))) (node (node (lf 15944730714125) (lf 1144006675268616232) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 7896044227642150830124) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 9076707888363561631756) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 8781559996377811468324) (lf 3440925) (lf 3440925))) (node (node (lf 1384489) (lf 900827140340645946) (lf 1384489) (lf 1384489)) (node (lf 1486246157188956235) (lf 9150566947541339553850) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66528037642281) (lf 1071934784022298638) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342667) (lf 137447141703718) (lf 3342667) (lf 3342667))) (node (node (lf 7583703081) (lf 1117010366271782998) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 17247322150) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 7453367392674450538516) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342715) (lf 1108016358136594482) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 13490266265) (lf 756694357259911184) (lf 9224480030123436720196) (lf 13490266265)) (node (lf 31339638579221) (lf 6862873421732043227152) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369477) (lf 141301337702442) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371822294) (lf 1107966880113393684) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 117110136348821) (lf 1134996726765027356) (lf 117110136348821) (lf 117110136348821)) (node (lf 137451705696443) (lf 7600869293167915466782) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909840411) (lf 639588120685297676) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099733975230) (lf 1125984577426194458) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8117414157133615890572) (lf 900815593925050414) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515681) (lf 8855355985369596788782) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 9224065669270903930894) (lf 14967070879) (lf 14967070879)) (node (lf 3522857) (lf 130849266024486) (lf 3522857) (lf 3522857))) (node (node (lf 1342130966160048171) (lf 981894683016511560) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14832738507) (lf 738668412871671822) (lf 14832738507) (lf 14832738507)) (node (lf 16980517037) (lf 693635709831168020) (lf 16980517037) (lf 16980517037)) (node (lf 3359067) (lf 7785201706) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112711552868493) (lf 981891930814890000) (lf 1108016358136594502) (lf 112711552868493)) (node (lf 101167217803412) (lf 7527082313574408159256) (lf 101167217803412) (lf 101167217803412)) (node (lf 990910679573217428) (lf 130850541649970) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153058410315055288) (lf 945840589646381082) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1261056276323049492) (lf 927831144039825438) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12685107357) (lf 7896107275837910876200) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 738667309400621068) (lf 138003676356811) (lf 138003676356811)) (node (lf 3449251) (lf 945846087204552740) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843104910) (lf 918833290969448500) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 954875284611965122) (lf 8043744285419708792884) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827037) (lf 78073110511630) (lf 1827037) (lf 1827037)) (node (lf 3424565) (lf 1071964470836232230) (lf 3424565) (lf 3424565))) (node (node (lf 846773498580074636) (lf 1144026466477916236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364644900102929432590) (lf 81371645354004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 738671710534139924) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342691) (lf 135247850012714) (lf 3342691) (lf 3342691)))) (node (node (node (lf 113811198828687) (lf 837759151089598488) (lf 1126015363751772242) (lf 113811198828687)) (node (lf 8120639543) (lf 9371900836136794882072) (lf 8120639543) (lf 8120639543)) (node (lf 16577650899) (lf 115459526115398) (lf 16577650899) (lf 16577650899)) (node (lf 139105067032763) (lf 909811792090644506) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50031738740763) (lf 837761900606865448) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 7379508371979579588652) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 76970511974412) (lf 6241869853) (lf 6241869853)) (node (lf 3326229) (lf 7453367401470543560740) (lf 3326229) (lf 3326229))) (node (node (lf 160532187676709) (lf 927848737836482614) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027399365) (lf 8043744286519220420662) (lf 14027399365) (lf 14027399365)) (node (lf 1990851) (lf 1071934784022134798) (lf 1990851) (lf 1990851)) (node (lf 3293509) (lf 1044950569250865190) (lf 3293509) (lf 3293509))) (node (node (lf 130853696299150) (lf 981901277938794580) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465225) (lf 882795691481792545) (lf 5436465225) (lf 5436465225)) (node (lf 16175194289) (lf 1071938082556952596) (lf 16175194289) (lf 16175194289)) (node (lf 3277175) (lf 945866977925742642) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11879456909) (lf 756694358065217564) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 9371900838335818137628) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1157555961688080488) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606779068) (lf 84670180540442) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280076) (lf 837764099630121004) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 8043681230626878980140) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 1125976880844800012) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 8560235096289913225252) (lf 3359007) (lf 3359007))) (node (node (lf 10920724719606218145828) (lf 954870335869190202) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 119860459299010) (lf 9298276008120105762874) (lf 119860459299010) (lf 119860459299010)) (node (lf 136905372803273) (lf 8560199055398266290190) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457357) (lf 115454224252970) (lf 3457357) (lf 3457357))) (node (node (lf 11879702673) (lf 1080983770423492698) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 141300800765990) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768820) (lf 945837291111759892) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3441021) (lf 909834881834991684) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 13423149208) (lf 819744752043212816) (lf 111058459639878) (lf 13423149208)) (node (lf 29140480991253) (lf 6420178589958019465240) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 7784972321) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050111280234678) (lf 738675004639838234) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 116560313385109) (lf 774708756708950046) (lf 116560313385109) (lf 116560313385109)) (node (lf 4094124085) (lf 7379508369780556333096) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 666609713483513868) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056893) (lf 882795691481808932) (lf 1056893) (lf 1056893))) (node (node (lf 10551960982613844549658) (lf 954858789453594670) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1614019) (lf 7379517383576880857140) (lf 1614019) (lf 1614019)) (node (lf 17114587343) (lf 738668408912248846) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 107756703334438) (lf 3309867) (lf 3309867))) (node (node (lf 26941055131685) (lf 1135017068199903304) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 78070023462926) (lf 14832738501) (lf 14832738501)) (node (lf 138554573095084) (lf 8559982885914686996500) (lf 138554573095084) (lf 138554573095084)) (node (lf 3375457) (lf 1071967769371164714) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112161729937549) (lf 1144003925214478352) (lf 8781596046065551425610) (lf 112161729937549)) (node (lf 34638307680295) (lf 6863008534118911098904) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 141304022384690) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 1107970178647638042) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253525) (lf 963859941058854942) (lf 1253525) (lf 1253525)) (node (lf 16980091061) (lf 7822338313941447966760) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 882782497342275596) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 1107975676205809700) (lf 3178765) (lf 3178765))) (node (node (lf 270361) (lf 954870335466537012) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 9371927873127721943092) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 882783596853936142) (lf 1826977) (lf 1826977)) (node (lf 3506491) (lf 111055641034790) (lf 3506491) (lf 3506491))) (node (node (lf 26941189316623) (lf 963883580894396494) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491851) (lf 141297579343898) (lf 131406606491851) (lf 131406606491851)) (node (lf 139654084813006) (lf 81367216209940) (lf 139654084813006) (lf 139654084813006)) (node (lf 3375473) (lf 945863679390810162) (lf 3375473) (lf 3375473)))) (node (node (node (lf 113261375897743) (lf 927848735823216664) (lf 1126030756914561134) (lf 113261375897743)) (node (lf 3825541145) (lf 7379472334386467536924) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 135248588226630) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 1107970178647736346) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120407194837147) (lf 954855490918711336) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 9371756731943835041836) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 76973598982156) (lf 8389369933) (lf 8389369933)) (node (lf 3473689) (lf 9076680879959936892964) (lf 3473689) (lf 3473689))) (node (node (lf 1026915284316102818) (lf 963877534855512118) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15638077641) (lf 9150485882748046737466) (lf 15638077641) (lf 15638077641)) (node (lf 1908965) (lf 882783596988366862) (lf 1908965) (lf 1908965)) (node (lf 3293511) (lf 1126015363751493670) (lf 3293511) (lf 3293511))) (node (node (lf 3288719405) (lf 1117009266760155220) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 945846087204503585) (lf 7583965261) (lf 7583965261)) (node (lf 16175145169) (lf 81368558485524) (lf 16175145169) (lf 16175145169)) (node (lf 3424633) (lf 1126010965704917042) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1220629) (lf 819744752848519196) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 7600815249972386922526) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 1157562559160598638) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747966) (lf 909811794909413402) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121506572230805) (lf 954857689941966892) (lf 121506572230805) (lf 121506572230805)) (node (lf 1056825) (lf 8043699245025388494892) (lf 1056825) (lf 1056825)) (node (lf 6376087631) (lf 8781316789903305113614) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 9224317882944665042980) (lf 3490079) (lf 3490079))) (node (node (lf 128104984289445) (lf 1080966176089964602) (lf 128104984289445) (lf 128104984289445)) (node (lf 51132458688581) (lf 7896161336625625464904) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621449416) (lf 945833994858676238) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457359) (lf 135247849472042) (lf 3457359) (lf 3457359))) (node (node (lf 16174686381) (lf 1144034163059310682) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 10805477414) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 1125981278890934292) (lf 69827109511255) (lf 69827109511255)) (node (lf 3359103) (lf 107759924723780) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 42333143965709) (lf 900827137522073616) (lf 1071972167417741382) (lf 42333143965709)) (node (lf 64324987297813) (lf 9371702677753190219800) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 137447141097505) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955258445950812216) (lf 8560027925209495666714) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905049) (lf 810737553727979550) (lf 14429905049) (lf 14429905049)) (node (lf 4094074925) (lf 6863008542915004121128) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 8559955859918876213260) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 1044925280483065892) (lf 2105597) (lf 2105597))) (node (node (lf 12819095707) (lf 981891932828155950) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 8043618184630142189620) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 78068144455694) (lf 778333) (lf 778333)) (node (lf 3522863) (lf 127550328553510) (lf 3522863) (lf 3522863))) (node (node (lf 11068316686594672459788) (lf 927853686511222860) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8117504253868195217548) (lf 78073983565838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 738671705299648532) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 1071972167417741354) (lf 3490145) (lf 3490145)))) (node (node (node (lf 43432789811215) (lf 878288798956634136) (lf 8781695125257353756746) (lf 43432789811215)) (node (lf 11437512784544570728486) (lf 9371765728147973521432) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12618104422856315822162) (lf 945863682545041476) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827243499579) (lf 84667093303322) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14564139161) (lf 1116982328389730334) (lf 14564139161) (lf 14564139161)) (node (lf 9298010295745849426076) (lf 7896161319033439420456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224371956933029675162) (lf 1071933684510408716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408145) (lf 909817289648783396) (lf 3408145) (lf 3408145))) (node (node (lf 1319065) (lf 1080962877555081268) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 7896044233139708969014) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 1044913185855193102) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 135247849635878) (lf 3440961) (lf 3440961))) (node (node (lf 61026049810447) (lf 1080977171206242382) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978771065200842) (lf 1157540563290570778) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1974385) (lf 1071938082556919828) (lf 1974385) (lf 1974385)) (node (lf 3482023) (lf 1126007667169984562) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10035389090458612408334) (lf 981874339165716504) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639145) (lf 9371720694350722990108) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 1157552661139882058) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619388) (lf 7748515301152875118618) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 119857371906203) (lf 981891932425502760) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819292335) (lf 8043600165833586163756) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 909804095509413900) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 1071946878650204196) (lf 3293467) (lf 3293467))) (node (node (lf 3154452519) (lf 1116992774085738550) (lf 3154452519) (lf 3154452519)) (node (lf 50033081294923) (lf 9371900854828492554298) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876133) (lf 9076680867865308987406) (lf 1876133) (lf 1876133)) (node (lf 3162443) (lf 130849669234726) (lf 3162443) (lf 3162443))) (node (node (lf 3288703017) (lf 1144030866671910996) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 90168611471396) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 1071938082557018132) (lf 16846348531) (lf 16846348531)) (node (lf 3187075) (lf 1071984262045827122) (lf 3187075) (lf 3187075)))) (node (node (node (lf 46732801187861) (lf 927831143905607708) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949035) (lf 7527046288075924013086) (lf 67623924949035) (lf 67623924949035)) (node (lf 9150562459341049888920) (lf 6051171644292049518604) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578889967) (lf 945840591928442906) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 103914386137229) (lf 981891932693938220) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564857) (lf 9298113870836938735660) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 693632410759413774) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 9224443983734231646244) (lf 3227941) (lf 3227941))) (node (node (lf 15637815465) (lf 1144016570873266234) (lf 15637815465) (lf 15637815465)) (node (lf 12249052440094493458444) (lf 9298113888429124780108) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8255299691) (lf 9076842997451894620174) (lf 8255299691) (lf 8255299691)) (node (lf 3277139) (lf 945863679390810154) (lf 3277139) (lf 3277139))) (node (node (lf 8855234388183685070992) (lf 1144046259834699888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 185823505580115) (lf 107756703268897) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923153974) (lf 8560235087493820203028) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3473791) (lf 909834884653596740) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p37711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c622e80b0a34f04e400f84d901e1469609a82a5003a03c28d1c69709a617ac33251a18432087c6eb46c38a5a1b0c058519f80d205d400a519d8bbe19528cdcc6f037a2fca199c55d0665453e8a78324a33306bc1cf859a8d8f1b1c3aec7470eb9465e03d84d522bd46563e086c58f421b128c9c1e907be0172503c69f0d3a281450380008d6704d415484db0d6645c23d4c1350f5146460a1800097fb04dc12d8469016245d43114bb78fe61bae3d086ea97672ecc5db828105062ff25dbcc2104fa30da37cc69f0d3a195a35ac6b50df12ece5d98bc504fe2eda5b8d0d90b912aae4ff86a10d3a2dc42b38aaaa31f0a0c0c846ad826a1ab28c6c461026a096c03d86aca31706bc2cb51898552136c33087eb0c3d461e2b08332a30b179c12a8222a307095409a846900f202c28afc13722bd460617d80b30e7e1b563ec86d4a2ff1cfc17d512da25a0bea8bec329086945ee09b80b500c245e636a87d90d8127fe351869d13fa27fc00047318ff21cc2884d10901dd45de12d861f016a45d63ee86d98f421b628b9c1dd0b9141868b98bed068641845f94bed97da30140de8c52a2e7300462081bd17d545c615480f0a283179c8a051498d461a848a4516f8a5a0174358879ca2db1bbc3cb516b80c60f028b4c52d0d871b543ec879a8d631ac436151678f6e1bbe3fc86eea2c30c5c8b051658a96458e2a68000a2c3157419a515f816a1b9407847238e461f2e3f087caa15b0ff48568204a2bb02dc053433b86760c9289dd13b0649456e8aa8322a2b30d541985157864e455689d814ca1b708dc86d51538e920c9a3d2c7a50a8d419e2a3906706c94546191914fa276052a4d8c69d136226bc00046e58dca1fb4369514d8d621ef23adc7db0f7e1d6a8a5c1ab0b2d45262ab85768e1f1ad43875147892e31728a2c1370169450e0f483df0b9145061518664a27f0aa426d86230cca1fae3ea870b8fda1faa0b9c6b10e1605ca5e9c5470d4a1e925e3cbd3000e2f1a89ecbeb000e30e289dc7030e9f1e543a746ad81da1b9435686d3016944e619187498a8e1d2489bc7df0f4931d605b80a28f53136c15480ed0d671bac35987f30cc91c4e2f1869f0d3a194c25b8c748d4f063c38986a70f5216242a35135832a41a2899c6a30d3e1652898c69d0a2e1512897c5710c6544b6357873ea257442407851278a5a449c33c51298a5a4384893d0ff0f2d447609e84e322391fde3fb87f90fd1449609e82af05ae0c52891d10f0979448618682ff0395447e2ad8158a23b142c2a2511b88e610ba88cc31707c6142c88b91110a8a0dac23983348a6f14d429b8314a22f137426f8334a22b0dac1e0473d8e7a0bea889c58320d3151c834818ea2230f8c1e0510f880a101c2f184c0a21b0c5c1995101a2020bea885c5df0c1d1f5e35a87a28d5f1abc3eb51098a5a1b943f687988837132420d5107a1de03a220dc4f50835088616182208f0b04f427680310219106e22b83f90a5a106c3cc87ed0f091e7e359879f0a59067e153819e8e3714c41e0419f89ae067c1c0871b0ee31e843b85105849217f4881c2fb21c2440639d90ff8ff21fda77bc36b09793bb677b84931dd9088614b824904020bec87f82208e5b1fb439650ff8e5a1fb439e50fd85023da287dc559066505460f982b302a206ba397c7d90e5d43e62ef8554a1ef054487ac2b3045543ce2ab8554a1e30acc0f98314a1df1bac17d86b30e852fee5fe8bfb06292f9e5f28be7062943b616b828ca1d71b74874c7b30e29421e8438190a1cf1d843be50df8552437a1b8c31906e119f634a84ff0cf9439633f86168e671fe439950e38d2a140c33e50e18d2a19f286fc69709b60bec078873d21bb1fb437250db8d36171c86cc2fb0f7a1efc3a047878f9a1f8a3c0c7f90f0d1dce3fc87728d531e042f986a90f911e9e3d38546a0ef178483b47578f2a1d5a355c6ab0e31435e2c490d586d2434e8438192a1a31a8c34e85b68ec31f343b04c758d3e1a74185830518ea0a3432b50cf8e26052c35386fea19b104c84447058d561c12865c58320e543262ca90c786e60c9a859c55d216543162ae8554a1671a8c34f90b28d4b1a9437d814ea187104c860c3ff217f0c9c85ed07b0ef11b263ef86c8a177039c06850b98bce179485bc207215a0ffa85ac7950f011eae3d58546a113151c1ff87ab8f561dfe3d9877e98eb422463a853d0a6a12f42a890b0a1670e2c2ca50b18632000263ac69f0d3a31d2857c401041242b63c087950e5142ae10c90a982da0532844c69f0d3a178c63ad0890ca9316663a83a318b1429e11d90938a8e424c10450a581ce021a851c003000e2e6a850c23b0411427e3d58546a13b053c390909b8fbe1bea84cd095212f424c2a350958432081a35bc7df0d6d419e8338760a1271eac848c7b30e4d423e8358190a11b0dcc8425081a1020da2845c76506d1422618583050519421e38b87658f2a1d92842d08106cd418e2c19062a10706541b9859aa10341bc3b0507f86ce41f6193875f20f71f7c3a4507980c6015283bc6a10d3a113c3075075800e30123aac7e10ea941ce2a39069032541c63e68712a0df1a9c836c7a90a8d418e831906b8a8e41a638990678f9a1ea2383c7e10e0d41960de85830325418e0de8192a0c3304c0de8c6ea0bf0f6c0f385690b8d417618983110305) (ReplayFast.packedGroup 6 0x49460728028a49f0fb40a05209a4121c5c39491dea49b09140515225a44a1d9a925c37306cd4926131862ea48f0644922c727040d428613e90a0a487001c76d5241890210242068326a47f0014688523d80f2451291dc57b0aee09b43175239830218ba91bc3ef08e60d6a91ac49f095615126accf2d03763562919c5e3081547a68f48400a46303e406e522f8746419a916c2bd0cb148ae06f813d01f61512914c35521f5489e0f781cca44b1aac0c752238cba19c432b522187460cfa90fc23b21d1487637b82faa4370e840888056a4331bdc39b52178006345a90ac7770f35484e1b9840d06694846237862e8ab30c5c2ac8554a41f02dc00b520d84320812905c2452403098405251ada35a19ea8c3d201230d482685a8765092645641ff918986e610348c452078f2e43748d452058c3617c28c2d1850a8d480e08e8050a40310341fe51ffa0da427c838909123bd47de14491f6a3fb086c10251fb8ac2056a8fcc1b120d147de1458314a3eb11f404b51f389de0af408751f18faa1c2c33051ef8be247b63ce872087330e6419a51eb8416081a8f4d0e722b1479e10b909ca3cb105c10d90aca3c710548b951e18432427684e8204a3bf09f48eec2070322082c8edc19502b5180630d87a70f9618028dcc41307f946ae16891aaa36b02dc04951ad8f3e20028cbc2330c0146361398192a313158419a5185a16a0ff28bbd0e706cd45ce85f83fca2e317ac103514181e6038289fc49304fa0da4104872b0ecd44be2498368a257082c0a7510f89261002882c2cf220902d623380b4a20f04d489550f1826a441a199c3170665437e34b918897fb1a5c89f47f98d3245da3f6c31b221d1f8623191968fbf13548c647d9826a437a3e6c69b23711f1e34c8bfc8f8b0a8c8c240b1826e02c23dfc4d123591ece34b91b48f631a648a047a18d3645ca3cac13522e11d1e350912e8e73099487846238d32188a310c6990c41187634c861c81df04d407740ed826a03b2074c13501d103ae09a80ea81e304d407846798d2a19e233dc6950cf519d634a86748cef1a5433b405b8272016a30fc6990c3d197e34b865e80c304e4030405d827201722e1c69b0b85170634d85c08b931a6c2e440af826e02ba059c1370165198634b86608ccb1a5c33246638d2e198a2e2c69b0b891c7e3a3871e8ddb1d1c37646f78f421bda395c7390e551b8639c86e08d9f1ce436746bb8e721aea36fc7950dbd1b363ca86cc8eef1efc3bb476f8f7e1dba38ec7bf0e391e263ec87888eb31f643ac47918fda1e423b5c7ed0ed51cd63f687348f1f1fe43c747ad8f661f1a36ec7b30db91b2e3d986ca8d731f3435c47a38fc21ec23cec7df0f89151e3d685468a5b1e8c296479b8f3a14b23ccc79b0a591e5e3cc852c8e871e5c29642fb8e860bea3a0c74105f5470e18b8000822b04cc08a41178266045a08cc1330231044e099811280bf04e402f411b8266046a88ac50b222946de34e91c28f6b1a7c8db414182821ed28ddc141237546ce18b91b2a23f050c88f51a38546468a8c9c139232546a626791a8a2871a6c8a15117862e445a87dc31721f543de13290f6821704f40854331862e0cc203ac14100e9042609e8108820f04f4083410d827a04321b6c31906d9177635185dc865f0c5c1974335862e0cd2203c31b080d101618d8404a2b316241b3505f8d36417a196c3170659102618d840888170c6c205436f86320dba319c6a10c651a4e34e86928c631a84318462f8d4218ba316c6a10c5918ae350862a82af050c0ab4159828605620a9c14302a505560a1815482b7050c0ad412f827604ba348c69d0d211a3e34e868e8d1b1a74346468b8d3a1a2a337c69f0cdd1e1618b91588e7f0ae43c2470982e20bec39f87d90e111f5e104872703211d1617d852d0fae1d1239dc73b05f5476617d87470e8943a610481930e4f43a439351d7823a014a8eac063006d467624091cea28f063c0af814a87930da48738400878707040df8f0683a70f2429983c2839f073c18081d2a26f178c87947bd87be14b43ce87bf0f7a450a837cc6708723172609c6fb0295300611980aa977f15fc2c28c62977b1a7c34e919c829308640a44b85980a304c1a18c009703186c300478b8eee1efc3c547cf8f661f3a3f2c7b30fc91bee2a391370df52d965b29147177d2d9624a8491177927fe350869d13fe2e142b38aca8fc71a8c34f89ff170218e45b246db8d461a7436d46438c8641bc3f151d3833a06425f9c00717e5474608e80aaa39f047407147e78466424a38cc7190c861ce43f347ab8f5610028e6c58720e52c4e8e68c529623162434f869d16262c4431c863721a947360038bf4a397047402b51c9832a165a3d7c7af0a8d281e31f863d140d41d683a8be6a26b44d42cb51c78b12419a8e2c34306451a9e2c486a696eb16ac2d389fe96e7125c584c58521091d761cd85948db72c245ba85a516e502d605a83490eba1b6a3dac1f500e916b62c085ad06ca1d943da51c38a1a1a4a8e0c51308a546fe0608096a22b0f8488a51bd87d2137c2a245c78d36171a8ddc3f100e946e60ee85c4a36f139c337410f827a043a8dac2a90cc545662ac9158a367157419851b188da14441f18544a35f15bc2b88014a35b0c7c1ea8380a35704cc1e6804722db14b48b6811aa35304d414d80cd01d9)) (q (ReplayFast.packedGroup 6 0x2cd45ed8b368d4f1b6c0d886a71841281e2b681d113fe2ef45d985350db60c4c18291cf039514d60e8856d13fe2ef4859853d0a6a41dc25d49ffa1661b6c0d886a10d3e1a74185830504e60a3c14685df0ca6183c3088481096e10dc11990af18ba303c4d8c58921d115b618583050ada0a3c388d0b306260c44185830518521c445fd456d83a242cc189831106160c145de8c3718522de45fd41d18ada07443888c1c8e270c5c3ae80008a8316244ff41d183a243441d085410ada308436d81b10d461a7c2c487af20ce1aac62941d18a8230842a087130ada1b6c189830503a242cc63b8bbf0a7a0fdc29a84bb03621ebc83686ab16ea064c2498273239e2f12389c5410e2615b436d81b10d461a7c610858920da41c40c781950b360dcc83383a121a23012389c56d0e26303c388c6db03621a7c34e8589136241b42a4907121051be62c490728adb42cc2b6854118d21be43898c5c8df342cc61d8c0b16222fd45ea87110ea21d3c382872b185242cc2a386f90312053c10c8c648e2342cc192841318c91be6859909518c915b6859854118d21a7434f8c670d4615742cb85950736319430d87110caa30a42f186f909020c4c18581af154e1dec3c187a30e5615b40b381590416281a553cc5d16f61002503d0b324d22fba388d0b30d461a7c2ae85970b2a0e6c0ca86db03620c4c1858273181606bc0c587110e2a30a43d190910ada081c0b3925e8a8330742a085870aba1b6c0d889b093ff48941b245418a822d5a3f1c7e313fd15062a085430ac60d6a4ffcaab140e27fa3f1c6a30d421a7c3f18a070c6e2db45b7856715511f8e34f87e31706159c5648639154d2e0e350869f170618e45b34c1d86260c44185830520e93016189830503992fd6351869f0abe452a588d0b30d461a7c2a1853d073e2c446024b798b0e151c3d787650d562de25bdd06f18992d5e5ab8c190b0e42cc2a387af0eca1aac6328b798b0e1b6c0d886a30d3e063c0c98195140e492c2cd4b57a1661a8c34e8b5718ce30742c28bf5074216dc62c4b578c6a1a8434f869d06160c1430d8b7916f618e41478b56a1671b6c351869d06260c140e685b70776072a851c583031d422e0b3819502951c6638c819297172e2c2cd5083a31a1952835c413230941a61bc9066a0c3238447385a5119131ce49385a312412dd6351869f20e21d841b4915916ea314a637c1430abe1552631d0cf0321316e377811a98a7420c0c74c518e161e5a623d143232a464a3a4c749064931068458716987309fc8494c15892210023d5c4910f552fd62a387650f5e1aac351869f20ce0da41b98a0724b6166a3e7c5ff0f9e427a5f5d0970409080e10c8202977f16045df8c6897cf0dac25d4bdb8c7242e25c8c6d901652c4e24891e88db71b6c9518b128db71b6c2ab86a30d4215dc5f58b9106aa1a8435185570af205f46024b9197d6150c9518535077e41e485186db0aae150c951853517d60efc83c8bdb0b020c4c188830b060a2f9c5c881bf13612f6e5f58c4d000e2fba5c5c195031d2e160de90688db71b6c5c5875d8aba1a8c34f875d17092e6e8a687fe9717470c36d4b858d461a7c189830b0286462a4d8c6a30d3e44d236dc543254614d45f583bf0a820d6c5c586db13622c3e62f8c4d068630ea4d8cb8b0a82150c1ad92a30a6a2fac1df86db170a160c351869f13620dcc2cd8195182a41a24d8c5410a860d6c951853517d60efc5c586db170a160c351869f0d3a26c45878c1520d6064c0c78273032a19542a485969623157c2ca4b0f98b6311c1a18c72936315042a1835b254614d45f583bf17161b6c5c286a30a7a2f6c5fa8c1516220e9c5cd9079073e26c42d18b0e982b15042a1835b254614d45f583bf1716418436d4bf58a82150c1ad92a30a6a2fac1df8b8b0db62e141d1834323362c425edc5410a860d6c36d8b850b0648bc61c4b8b97d64a8c60a8c4118c6314c637834317ea2f6c62886a30d3e0dcc1bc859b03562e2a5fad2a3182a2fac631858922ca2fd437d86a30d3e47240a54c518b1244e2602c6a30d3e150c29e8313061646625f5cc0517d52fd60b68bf4961b0e441b64b0b8eee1ffa36dc6a30d3a1b6c5ba8b0b0b462c32602c6a30d421a7c189830b0aae165c2ca8579072205f40d74beb97d615348584bed833a304a5f5d2a316261a8c34f8597254642cc0ca916317e62fac6028bed22252fae6288343000e2faa628c31306220c2c182800717d62f9c2c1913897e72fcc62852a7868644e2952c06300294a8e351869d0b71458e351869f06e60c648b18594a54316d4349529f8212043415a8096a53b13a4157810ca5371374260529985ca04ba94bc5e3096e102294ac2df25270984122529187460d92947c15702b206541059246a43f09f490f528d8e161cf2945c40d09021022944c0071f8d4a1e16d828ca3d747ac0ad5285886e10342035283896e48ca940c0071f6549fe0038cdaa4fb001c6ab527b851a196a93cc0051e5149de18d8000a4eb099c12e9273825e028a938c61b0ad949be0ca926d82fa156c0ab416584760592935c4130be549a611d8204a4cf186c2f7526588263702931c23324c305640ab820b032a0814393818ea4bf082c0ac525d816e025a92dc195032149660038e6ca203440433d52578b7607f402a52558286470a929c22502b1) (q (ReplayFast.packedGroup 6 0x160c5c253038b9616e2980c3bb06e14bfe0f485c4a5fb0e441b752fb892242123f0c2530fc14be638586629553141c55452f7a3e2188a97ac6070c5d4bce36a9144a5e31e64977c789087d4bb63588740a5d70934974d21d02354b9e03f8326a5cb138c08552e3a5c636bc20a8ed498bb138c62e52e38826105c6d252e1833a052a012c13502720092619c4e7057a022c0874be1986608645f052df89c6043296ec03122854b6e1348632a5b30e2c1b752d7856608a296ac2bb03d606ba969c5df0cb51e8e1b783e106e11bf63d186fca5a31c943be820707fe082c2068098a59f146c34752cd8b06151a636c3e10bc62ef42f1923318da102287dc41d21f54b2e20a83fea5931b2c38052c798164b16285836ea5870b1c1439219023115d62ba835aa58319fc2db52bf886e0292843d1590b12421a95ec0ed022e1bbc37152bba28a1b548bf52b98a0e0b5408c519987ce466295bc1ab02b51f9e26e85090fcd4ad608e91cf01ba4ace271810ea563004400b83f102814abe12e92ad8abe0562955c017002211b41f88314a523160494852a983f207b402a52a383d20f7c2e352a1863216bc1f283bea4bf0b9428d85b10d2545e612d8469016645e402f525b86360c6428883c10a7e114a925c3170a7214ec1ad5235863611b4229522b807a0b4408d511186324442912c3170a6614c41ad51f984b6187a8fbc49507fd47a60d481a3052506860d081a70525479620990bd87fa42f419251cd85c6144c3068692a37b0adc3da51b7a26a17741f98014a3370eec1b646cf8d9e1d427e9d19b1fa60e9c1d48fc09fa73f4c1d28fc6a3630ba428d812ea337353c6a483a31a9546660f7804d00e946360f88596a3170b9c884518785c61a3a859c5092165458e1bc8322a2ab145494c514b89c60c528a4c49107fd450e276810ea27b05e40ab476782f20562370c6e10ecd44e61b68597070a177289ac3ef0bb944ce2728314a24f055c1598158a24b0aac0ad511d856a00e288cc6110c2e11bc31951138a2e1a42884c5172541435613580a2a1a7142c288840aa1a30d0c19250cf896a48ca85cc60d236d42ce2368b7aa107098c31950778a32146c2de507583e60ab4149506f88320c9282ed0bd07fd31de1f285b303e21772636c46b18d3144418a4c398b0e30e2633c67f0c1d319625a836e98bf018c8ea803518bb0ae40854c598b6e01342dc4c538c164922626c46f0c6130ee22785e1080d02c603c80b0986f0b0c124873c9853136c0118c2181de30765db8662983309542f3861e981f144c171860d0d1d302e1c5836c980b11b423d80a697eb03fc0484bf38f0a10c421a844f0bc213742054bef8dca45125edc47d0c652f562a68578978f0e6c1984bc58b962efc17385b6977f172c2dd4bbd89be13942044bb38b9616620c6c18d24552e2e0c69234970706348fb4b7b831a46f25bcc18d23612dd60c6911896df063488e4739831a1ce22a2c18d22490c560c685448527063418a429184fe0a0c6c7423185220bf4149422f84620c1c1174b6d9102273c066896c96d302f43ae4b67881a42225b2c27f23991f263a787c896af17cc1ff8b35a16a1f22599cb9b0b8d2c4e8aa83249623159c0a64b0f80c600ca564c41721112aae28382d5224d2aa616a867a954f104c8b94a07846610dc8f249ffa1fe19ea3f3c40309791f8e2a8865301b619523aec06300251c4e12d84690c421c462e3914d0fb51b6e14181928d8f1d9438146a78d8e0d22351d09b02991a8624983fe8d3f104c192469da122081230ac0f3007115b620a91528a87152c000453d81e6026229ac43923090cce355819286271f4c87f8678861704d4152802322110c1608b86b50a5906368598535060a317c0c683410d461a7c34e85430a7a15b463486a118ce0c4c32a86570a92153c2f184810b2a165c6328c2918ba1c4430d84010ef61de43e5879d17021854185839f04020ccc20685f0862709cc85983050ada31a4351869f0d4e15242a785e30b2a165c185c711032a0c148598c5d181606341a086db0362150c29e83130616062c30a8717073e06bc85a91868e231a8418290b316f51a9e35383170aba1d742aa46a7860a42cc29a8b0f03191a8618290b30ada31a45de89ff0e2115b685983051816161c36d81b10d461a7c8369071171642cc1828c0b0b0e1a8c34f85430a7a15b430a839f0aba165a30ad0b30a6a0c140c6839b161d15b60ca90b3060a302c8fc86da8a83434c1b243118d621bd2182d1650db606c4351869f06260c441858305039a4344899859707420dcc0ca854120e914d60c683412291074610f814c831b1c4c0c68bf30d461a8434f85570af2059c0be91330b2e0dcc0ca913d22a22f1a0c6c1d1216615b44ff853518163194859818d20ee31720c6cbbd216631a42c3827f0db606c435186a10d3e1a743f386110c2a152421b8597032a063438b8715216a42441fe82070bd617a45b7453583a215b44ff8bbd0ac642cc36d81b10d461a7c18983050a6a281c3538aa90fc6161482e81cd039641dc2af8bf521a2473c2cb815107422d9455390d518312aa611989b118411a9e4ff8bbd0d461a8434f869d0c2218542a485e1086e165c2ca819506e61a9c3f190f7154e31b45898c18954f2a9c5bc8c0e954f1a8434f8491154e2d9c2f38b68954f1a8434f869d1666) (ReplayFast.packedGroup 6 0xd642bb545389263e7219dc7a5230a41ec19d5451a8a2406c2c48f92a8a3161c2c28f86a89f125480d471986e61672339c6730e3151362e5857aa89716143d7544988324812a23c25f048951161748692a18f431c2ce5443802e004c0fc8182a88306542cc543f8ca6196416e828ca17f10541b6837106e6120485f543d800633fa85fd0bf259550ee78a857f1e1d1b263648204a8730de40ce9086a86f124413f90d6a86b1e04221543384fe081aa18c161040950be10b8415266150b60018d0ea857161424890cca85313a4216542789263d32896d12d0c3d4b26964814ca84b144c3485423817a005a9f5d3eb0c1d5086870941f8236507635a8802a837000c6825419a3ee477e3be91df0f05505e0018d6ca82b09fc71c541385ba1a4a8efd0710e56477aa08c27d05023ae2a07c00319e550360018d02a817000c6a454098aae404aa03c21b1dc15016390879d2409500e0018d60a8031054249907ea7ff1a648c0539585ce16d4889475b84fa0cce84987af02c60cca1a4c6210eb60d221cac39527291b3e10f84190d9d4ff60ca93be8d9f0de436753fb8b021eba6e6c4191b994fe625c92fca7ef0de419353c3a78608229fac581074e42025dbcbb70f654fce03180348e13094438447d1a16a1f42832c27d20c94fc66e0800319f14fbe119820b17d54fb61408f92a7d7184c1719112a7d312f432d53e783fa07ec00a53bf86e647529c0c76f0f351db69df87ae8eb316249c0434b86961d643b6521b8362486a9f2c27d27621c9e3939094a7c741ec9e453e1a6c61c829efc135026e02029eed2ff22ea02ca19cc33906454f6e0a78189040d4f662498547210242d419e910ea2ef124c8bb90a588261a82367c6cf21494f5e0038e2ca7ab001c74e53d38cfe196a970c16d25c14f462368016a78f4f1c33153cfa14a081c364c6c90e414f3600891bb002d4f1620a93c48e1f085c6514171a0be05c438787c2a797086410b8dd0a793104c86853c78fd21e3c24d53c5882637429e1c0d327831b7c39453bf8e0a4eea9dec4b906e14eee10b814ca773097411453b7800a001c69153b580ae143c25f53b3800e3a5a7dfcf851cca09f47df53b184fa06429d7c48121114eb62248c66a75702b404253a984ca060a8a8c0110682059c8a853a787c6004a9d2c415042e455a9d1c21f082e4e8a964d2c901094e8e04292c903a14176249905ca74314bc29d83bea73f087c20c80850d9f1b3c193539d83de0a4a9cdc19523a94e66235842ca72f00cc01b84ed02154e561ce8314a537142c94d539381e6024a9c8c1f703fa00da9c7c37106da142426f84bea71b08ac15a8092a7170aac115538984ce024a9c3c10101254e161ca8071006d4cb61ce810100711c8e3918b8099eb427c840877f067a100258fc35700292a4e173861094c70b5c1494a61a65a33d2529ca6114c6294c0668a9294c7033c5314a6194c22c7c0658a8aa7070abc085538184fa42629bfd37f1ae2160c69d537f8b0216246a04c6986e21e8c634537d8a5e14c421a537b8a7614fc21a53798cfe194a9bbcd051a160e8c6815375806a0ae401b536f880e4dbc2055373820202629b8c13f027a02429b2d36519f2085c6a8536f89ba10d234ec14d0d3a1c029b6c2e70d214dae0d681a505254da63d685f0a6cf040421553658432087c678505da0ba0c929b1d09b20f61e740a683250ad617c28f6d1ed0be54d8633f8610a6bf124c1b3535d84e642529abd3571a594d6e1419064a6b306f469e5357800e359a9aac0071ac14d4e215847701214cd62409334a6a31374272836ea69f030400b534d8b120da29a5c21924d10fee85f83faa69311c404b534787620e1c1b64c6d888e101a632d33d1a2d10ce25a8c6518da0dc2218c4330a7210c29a2c21902994d0e0ca8614a683103461d533f8f5a1c0299ec0071a214cee1a18748a67312442c29088a66f10dc11986190c254cd6863836ea6672cd42f853318502125485b4cf599ea10646bb532f83e2072a996c413082a33e2993c19500714bae09b92eaa20b1a5488247bd8d361ef28c0c13723012dc609c8b7097e711dc5f94aab82662aaa185c4d906151c662c38718a27f162489f40b5826e02d298cc2c326314c3e09c930e986f0a5c61b47f9826e1fe298ec3e1264d13160f484c4a62f077498b52af84be4aba963c38b258d02c612980b098530a9c61447a98d2e1ea2988c26d26394bfe2349310a1f70f7c97f435186a243ea8fcc46923f142e617190b8a1cb177c8724c678bbe319a1b2c58906c91ece26d87b28f2b136c3ca474784da1d1a98dc55f26354b7615c92dca543145c95052b78abe4ada967c2e9259d2f6e1378bda98a711bc6294bc78aba2f1a995c56106614ca62e58578a64f14ec29f83e3085e0cba992c4d106fd13161ef805d232a4bfa261c4c50a5e130a991c4650aca1882990c2b704d219bc29c8632a63f07ac0e5531d88ea1d1a326c2b10c9a19ba98dc1ab02ad4c6614b82490e814c5e2d385c69adf35946bd83a31add4c560f6931385be072a398c30d061208a211fc0b3047e1cc4368531184b61882987c29903c247628c0c46904b64602986c58b0aa94c2e3f793098daa02ca983c5e30aa92dc60f483df16e105ce0b9874094c70324531530584fa08ec4a346a984321aa41fe51098cb2195c2ef9108970b)))) (q (q (ReplayFast.packedGroup 6 0x1b2c11582b5055622140708971019a3892365c25d04ce029a352c54d072e0cd20e8c0851e06050c7498f110432153419481d1222e10a4274842126a208bc7858f091276124c1a28e250e424d7407041d1810a11cc206836102863a4c7888f0304322f942a8831506aa3c34352823303a21c84848879d213e17c490286191e26183c342868128751a960428be506c211cc18a855101564574287840b22350d46286840a868b10340a18e931e223c0c10c854d21361e740a794670be507467818143241a3a4a042c34503a23c341b08f0302863a4c788821917ca15340428f0506a2168428985110a1224c41b88f071e120e8c78783638b9616da1a8c54d010a3c14886833109ca10341a281d11e1a0d840a18e931e223c0c10c8be50aa224e4783875306a23c2c21c8f1325b608cc102872121361e742f886190afa183c0b391312776109c6da435188160d442858314810b0d141b081431d263c44781821917ca15441b18935010a3c1c3a986a51e16102c28584dd062a11dc00b8167291a1a72352c085068a3c0c0a18e931e2208641b18935063a0fdc218915d016e08cc00b81670d39021678181431d263c4410c834506c624d418e854d086e11ac0428f0b08560ff427384e50ef21a942ce40859e06050c7498f1104320d141b1893503a23c341b0854d080624ec0428013002e059c0a691570e020dcc3d6836f0be23c2430c837906be15dc659893100c6172c28883c4810b3c0c0a18e931e22086449a846b063a154405680b71b6a10d404284e9177a4d449cf86cb1e121c041bc814f264e32ca1b1cf0302863a4c7888219068a24b41b08be50aa210342098419063e3c2c6da892f080e102404b8bbd0a12518a1a2c143045e3c441a28f05016e050c11781d11e1a3c0c7498f110432153400b816721ee060411582b5056e024c206871922ad0d160a18e931e0608642a6910d081a023421280171e16059c0a687030e0242d484883fd086e456a0e8c3611e06050c7498f1104322f942a8854d1e0e07448868f05068624b44c3822f08263c2c20384090a1202dc223914b012507460e88f070ac60d8478181431d263c4410c8be50a9a1034933892d0ea60d1c1a283630686168478243639e06050c74982191262144c28a8509128a227c1b8893b1e120d8c3d2879d0be6481431b84cd15551d4e4968931066e24e20e8c36102863a4c7888f0304322f942a8854d0ea644cc782910d06621034272948f21361e742f892050c323c4c3079131084e08bc6da892d0ad60742a47c54d22663c14886833109ca1d4c1b08f031e222f94390915b1b6a47f4a46c23325b7029c05584770a320c528adcf0302863a4c10c915aa4cf050c117808d0026005c0fc93a8a2671d4c7838f0302863a4c7888219068624b411791330e42456e102823322b944ce0a18e931e0608642a8907b26c64f2420684071e151d4e78383a106c2050c7498f111e0608645f2854d086e14442d08f05068624b419f8753213641ec0a6814f238a059c0ca8373002e099c2ce8b11856e08aa2d0d10d066211ac8994361a4ce456c786853f02863a4c7888f0304323c1c1b0837307d60e4c7828343238a24b44c8875125b61c14588899486c3523478385a11e123c0c0a18e93043215341988f05068626044c1836107462f4c78781950b9a1662a46c5a11e12050c7498f03043215341f083e50b3206545e985811e1e0ed47839369800a347a2d0cf0302863a4c10c854d070a0cc41b68f0507ca0ec41d985991e0e3c3c0e781950686243c5e985a11321499e1f483e306da3c241f7915b1e1a14ec788854d0b3216540ca865d057619bc0a18e931e0608645e9814f0b021c0478787ad2582499c789515b86ae456c29f85d72477153491d515b8a9a456c1ab85d70aed456e8ad837302863a4c7888f030432153430c936907de16642ca81950cba053c99fd33f0bdd4da68ad83730a9a0cc4782936906da3c241bc8cb30bae01c41fa536982863a4c8ad83730a9a0cc478286191e223c0c10c83e707ca15ec0b39491029a24b4380831f26d1456e7838f1122b6189c78181431d260864a46948f07d20fb41f09491125a24fc49883371272181c4a285b70b463c3aa48c143045e02dc009548f9e06050c7498f1104321534497822b056616628adc1431d263c0c10c854d1e0e52342bb857906820d340b3915b1e0952362e883e507d63c3c1b6899d07463c22a45c0dd0a1e03827c0cf8103823c12a44c1bb037e3d426e6c4131b993dce0dd81c11ee5521e3668084a5d70b3497551ab8a0a46aa882c4ff22091ef609c87bc96e31a6c5b84aab8d2a2aaa359c6970d65463e2c3918e8db7161c36d531787a24c5a994c5572651521609f813d01262e8aa41c0f301b95206133822aa117422c8ea44b189620dc2a3fc2ad051951f62499046a8f73ba42c48eb4a3bf477c85249b184fa26c2a3cc17d02b14cde20982190be20ff499b8204a18f081484e8729032a1d3c86352218b0e064a3abc5810746151c8c2875724420c7c83354778b9615daa3ac3431fc551ce1ac8b68a8e3001c781546f800e3a52a36c5890b064052a35c34328d310e485e54678cba519a352c1950d49519e0ca859ca8cb0604138546381860c52a30c733050d517e20a833aa8bb105499c545b88d6184aa2cc43907f9515e3858664a8ab) (ReplayFast.packedGroup 6 0x85c61547eb8fd6188a606c31f1cb9301e348860e975f0fcca4b4bab863e0fe461e4ba7974e30f45d5841918d52e9e5d78ba7082e310a5d7c413082a2eba436c86d00012ffe0ba815697f30ad41144bc9901a00025d8c11d257d2e9641e883f00012e4e17094468d930ae414981f32959020e60b86c9181a04c4041840d082e104c5d28bff016e025c049831704ba0ad49148c111726306c121822b052615840ba801103ea055a5c9c0b7026e17d4316861b10ca0002195c4e9085d020e60b8137026608cc5fc8083174a02dc5c9821917920cac41f9190865708cc60b8bf90d92020c5d280b71726082c048821917924abc04b84e902620b845d88013002211cc0ba842b05260cac15c815a976302440988bb105260ae40ad854b23212ec60fa81f902a52e4e1198c1717f21b246068083174a02dc5f182050e5242d41fe83ff086e2e4ca588c1a9727029409b8135172620ee41d94ae972712041198bf9040a1c843ce94b51762473c5c94bb18902305c5d88493092a301c60f85df0cb2197427782bd24d604341b7839b17fd52d606a94b3855e43b2041c137026a47f410d87290d9a020aa58c439180552b60fa80109727000c5c953df86364642364c6c917f20c6c60b821923222f22364c23317f21b245d293df063604dc05b884b00014f7e5fc8233041652b45d286c98d924f7aa56c31b026e04d405b94ad011e52be41c8000a95b02dc12e8137026630ec93b914b107952ae15a810ea84f0b4408c4a6384ba298a922c27d248a4ec2803c40d012d3bb6048809709d20432732c4dd0a1a0c5200cc07302fe0d5c00c4d799a0e35b424b8d789cbb39747328493092a400a732d007092e3ff272ece651cbe124472e4e1b9dda388c70e84911c353bb67768497092a3b927abcf631c66125c7a34e2d9c5a3d5c71784971e8538b6a138495092238b2a13d4271c7152469a89490a953137c1b584c0a4cb36f47968f31082e36e26ded4a924ca36f2a54c419082a3d4aa53c2670145529626f836ca9470a5ca4d54a187e61772a4fc4ef02195276276810ca937094439d54998112042a38fc71f1005525e0fe8074a92b0b7c0f88292a92711e431554778aae51da3dac5990b2a0aec3da549188d631a2a47c3e107ca1652a46c38506d9519e05680a6a8c702b4052543b92e20cf44b553fb89ba11ac2848314a7730fbc2cc4b6d96da44329cfc3ed00254d7e1f1935d87ce004a993c263014d4bd612e80a686cf0de41b352dba2820744933c2db051d48be05e80a6a2b7029c052914b85c20912887c51901552f960028f068d530aac9dc45f18b0248ba1c4c28f05ae02aa1b0c231051e0b6c06f4345a21e439c9af41d181e6037a042cbe51e06050c74985510a9a3c441b0808503a210dc23685f11e0a452c7858345066a42cc35484171b6a456c84a87290e5642d420083891e1212448878f151c4a499c275831516f2144c2c685b727f63c3a933c6530cb2144c144831509da024ca408098871342cc1c48b7906e1456e3548be503a202142f88f050a9a0d1419a90b308da0d8478181431d263c4410c855104e6456c49d926713ea19642f28f1513e218e413492f513ed499e27582b7062a19bc902c5130cb5456e1398be503a202142f88f050a9a0d1419a90b322963c2c23683610aa2456c275831516f2144c1b8865b1e12124478a515b97ca074404285f11e0a15341a283352166456c139914b1e1611b41b085510cb23c5431f8491140a3c2428983890629456e13985510cba456a354cbe503a202142f88f050a9a0d1419a90b31e06452c78584371e22050c749855107fa1aa44e787830cba1cac84a827322b718f432c8f14868b452c78585f11e0a074421b8085081a0ca41fe83450ef1452e2f88f0503a2021478181431d263c4410c8be50aa215345b6832908061084212836f16f208bc784893112760d7c4974b6d866a42cc20445f1810a0744236843706820d847888be5028615442a691e51e1617c42068419081236d428490b3062a138c27080930132099c365c22b056616722f8c1431d263c0c78880850682074421b91e51e16086419287510e9a1c1439587ad029e17cc365909503a2100c32e8f0302863a4c78882190aa209cc32c8f150c7a24ec2f8822e8d9719740ca81d1010a2f942a8854d081242cc2ce45f184e63c0c2a8808f0806038432c915a83a302141a081431d263c44781821903a23c143658f0b082642f419287510e9a1cac3bf87ad16da17c2365c1430d9608bc1b08be50aa2101c2058423083e023418a91338a1e0292365c1431d260744782808506820d847888f0304322f942a889390d96103423983250ea21d34395877f0f5a17c430c8b6d1e16102c26e83150a1a251430785f71e252db60a18e931e0608642a89337040a17ec78946cb9e06050c74982190aa2101c49a84131e15074678181431d263c4410c855103a2101c78586cb045e36d420b89348d97074492e81d10d961a942a884070286452c042836117ca154415a82b70556024c23d83150a1a143c32a80dd258e130a365c551080e3c2c78181431d263c4410c8b6d226624ec365822b056a0adc15580e10cb225cc8adce2505023c52899c3f922652db678181431d263c4410c893516da452e365822a96db0ad415580e116da3892899cf0302863a4c78882191272)) (q (ReplayFast.packedGroup 6 0x2fa65d4836f005a024a5ecc00717a3000c69c4bcf929a253c0004bc98122024c105840d215904ee09d8406975b0f8c1f792c096db4d1c2518314827704ec5b64405827610122d0c13b0b41109e09d8426914b04ec4524bab827652525d4c13b29212e9609d8c68974704ec7324ba182764fea531c13b14c5284e09d8a128d9304ec364439582760e52219c13b08652e6e09d936a834304ec0d04b8b827647a25c4c13b25552e1e09d90b2970704ec83a4b7b82762e2a5bcc13b17052dd609d8b7a952304ec5bc4a8f82762dd2546c13b22611ce609d8738862b04ec18a429382760a4a545c47517b618cc12080a6951311d43194a879856156c99585910af52a1610591fa8a8316242a04a83874206c486b4a7f8c7217ca503c37922b11a7610c869c8607105485e413f8b0244ba09ec0df051904ee09d8c25000e2fa209dc13d027604fc181844f01490c3e1c591b286070c3c09d8303027e493209ec13d14fe04f45418a07000e52145428ba2950704f40038bf6827b313c09e813f1506024c542d371081a082c09d813f01460294119843721592a0e5d48c4f18aa281e09d813f0146281c0524a818b12063a53fc00717e129f6620818e94f7024c105840d22ad10a62ef9378884f109c214831494f31d443a6874f0e561eb42a382070c7617ca53bc4ef021d29d62ad947894e7027c00b4a718f3a49aa50bc47523e9284e2ad8a12942b0de483f40a988ee02a2509d11f20ea056a507c475080d282e2388477080d28268b0835a9187349c69683a31a4922b6141827f1c2d229623584e7062921b617080a6908b140c34a81e90b46440a41fc6130d1d20ee32492ce8fef13fc31c86790fee1982353c4650ad61a9c02f4807900e399ca279010900f201c81284971cd1201e24984911ce5166e1af84cb075f1e5c083c7910935020e083809b0105054e19b83ae8107020c09a813310d621b2098cb9b0cf5041e09a81371076020e452815305c2020c09b8131020e097415a8293296a166c0fa88448b3722940a982b5026e04e404194b505c204c412e8293141a1b244614107914a20fc0a9859b020e166c452813702720abc40388ad114a054c0418137009221222cdc8ad114a20fc04181370272282418482af057a4c4c2cd88c29413054c50588ad114a20fc1708083026e04c45048293108b214442281ef141b07b40084a0b914a20fc0a9830d060e097c9e68107823a3bb40834a0981aa2f62424c851108b21144248000918728345058185141d22b6452883f02a60b8409882b90d920c3495781ae914b026c0a948998632152c18b85970b3a13b41f5839e907f054c04d8137027220fc0318806907f054c1708131107e00ac037802d11320a4c15e91650b3922660418153107e01bca5a802b05c204dc42888990002072c4224899a24221264218185108d21164228185109121464278851000120fe09b8139100f201c40280008e5f0ae40d74153826604dc5d280b702a5150e0f981ae880b0b7c9ce42f187da0e7a0a9c83f23e630f4004883f02a60bc42a192ad0809150e09984e90a85166e03a8baf07da166a202c2f102a630f40058009107e1cbc0998405065e48a496e8a7114fa29ec5ed8bad0ad62a1a202c133080a150e44c810e880b027c27684e301fa10142a1889583ea06ba2a1c133150629f453f8a8517562a02178c153187a002c41f809f04c21cbc15a94ab22864acc29d84e9065e1014114813105e2305c8f482d725690bc60998ba71501054e61e800904c206540a982b50452050c2a1815682a7065461e800b001220fc04f872f010604cc0a98895055e0bc45468a91151606145449199114a2a3a44acc3d107e020c087914309d222b2178c13305e22304461800085e30abc099949d032a054c063852705ea0bc40c288950cc61fa439982851412051c5d0821b17b928260998a7514e629e48cc8a77114b0cdc5c4819d17a122560ca8153026609fc5e5814711262254000489d87f2126241fc13902662f243978261107e525c07c8083026204cc037854505260b7c50488a5030a2272504c13301060004a4e8185113520fe09c813300562f22397c1390266285c397883f1412018c0288a13036207ac15c8c6a94131cbc41f8a090266041c44cc2b9113128260998089113230f415c81f50056002495681ae907f1cbc50b8137027204cc41f8a09142a00ac03482b9232206ba397ca17026e04cc0ca872f174a0ad40449499020e13b48ea472f942e1cbc0318c3c8e5f2f3c39784ed09d22f3c041813902662f24456c195026600240058153065e2e1c62188b5063e22ac4568000916b22d445980009887229c4548000979f04cc09b8ba4970f2e1c0ce8bce8e5f02dc08442238fde1cbc1114c2b8ac2055a50bca17016e285c61e8c2b0106310c03792bf04c215140999497030a527645188a50001525e0998899912e226400052bf987a310c50b806f257e31ae130813102660a4c16f8c6aa57f30f4621806f02660bf40e58c6b913a226c0004c43820e0424184853b00e930f609c8133179130ae09c813314322f264058bc8942f04dc09c81331412285c50cc2b90056305c29d810c942f04e409981371412020c50a94b31432061450b82df183f07bc0e54c1b855e0a3260bc02b02812f665ec8106982300b4a4e4bd9a53a025a5d6cbd9175a) (q (ReplayFast.packedGroup 6 0x4d40668bb521de03ba3ecc0e10aa219643ca87d91286223c4be89f5054203348788bc304fe2ed23ecc0e10f2a131c34b87d910ea21e444382a30c7a198c3fa91d9186a09f45e04bb7983a1e54263854d013230c466e917713b6220446b893502d205ac0b681470432377447b9131176e273c26f85950b964e765c28ddea4930b043ec5131826a0aa434b82ad231a031c07686eb0fe60bec3d982c122614636876828d12a20b640ae8916a2ef33746188795013215448bb86a51baa104c6ed84090942127c1188de3052225f42f5892aa2ef33746188795183a14e42638219128621d446582a90bca25040b0892918a6492430489390bea251422b84ff04324274003819d088603c4376878c99bb30c43ca8c1d0a72087c4a18875119624d42f2807b082e10644a0884b17b609bc914862f18763edc66e816123cd337629c852f0a9a06540ce859d072a3372618cc1d0f2a45dc61888cb10de01fc46b4c318f2a05a40b5816d186246348c7c94300fe276a8c6c1350f2a131c34b82a90cca1fa43f887f50f0245348ec82c103724cac8c68217046e24d4494807b1096027c130809b000e24e4122889f0a02115c2fa8442a31b15347f0918f039a499c8c6532b921201fc48b526783d607328c7c59f0b96170c49f807f13a530c60b6816b02d21e542a8854d10ea223c44081470546085c34b91a310e230c47f087f5245247647dd82c1037210544398fd903d607345de85cb0b2945de3ca8099183a440e0038df29f47050c472886f1f461acc063827d0036067446788c7055a0a3418081ae983b1e5460e9177043e250c43a926709ba463c49d80c7019a440c495526780ee1e5429c89350bca01ec4a0884b04de2f6c3179229187649928c7c7951286154427284dd1276450c99584dd09ca1e5443a82ad2206037c9338c298f2a24bc4a182a9098e18d41448c290f6623ac3f98bef0dd6006c0775177983a45dc8c784e509ba4e7410b8f22a73b1e542638551128621d449d82a90cca1fcc37580ef003606744758bef055a4cae32c892b01c218f471c518f80ee1e542a88e351e46085c49a918f177a0e5c932518f8a9a0cd427884a124c945de60e80770f2a14e4297854d018e3c8c10b827d10ea24ac0738231220624d46608395073213c424f9264a20708c42a8854d09ca137432982dd051a36e6156859c983b1e546dc877d1b7a30747914dbd8132370260ec27d0efa370426e93510efa14ec297842708463cc47a98f490926221c4fa94390d651df63ca854d27a616740ca87271b6e02646db87950a7614bc263935109ba3c6c21384230b123c5c78e9177214a124c1bc877d110e27d449d9071054203c48c78c1c8e4f06543ca827d04321c9c495801b23d136e63ca855126564e7488193d317de0ab46dc84dd0cb2038471c8e2704fe08644954db98f2a153404c833509e2362c6db8db9094208646de8934a7a71e542a884e5177a0e5c04c92651b6e086449a51038f2a15349e9819d11d624142f5910311ed4f4e3ca854d192a16742728098a73b006c3ca85390a5e15341ca80390b2a06540d681f70e4e389c6db853d012213749ce47278f2a131c10c894310ea0aa407886eb0fe61ecc13f85870e4e0642995c5390a5e15349958395007206b49e993910b294f4e6e087950122026426e8e35273b037c07082db27130304149532b9b821e542a6809909ca137471a859d01c247a61568bee9f4723943d4886e9c87514c7d14cd99c8212447214cab85560d82653cca719b209f46554ca7850609fc6534795a65647a42a6879509da16729c3c0c905f61bac0765379823a03725f8c0cd268e104c5f84bb793b625b48d4863d176d4dc6003880697e32fc4721536b92fa25ec2f2896c8f2b050c3ca91b5045d4d1e0668e8f1c8e09fc72a4e779cee39fc2488e8ea6571e540a182b709de08bc9c4822aa57f220418f887ca3030a648c052ad91ee008c4d052ab803a007c47951e985661e540a1822f21ea0c341339387035d2fbe2a6814317dd44be01d805e8f2b15340a184e509ce1e5400d912f05662fbe2ca81f7035d217e42f8867055219943f986eb01de031c066828d10a11e560a1822f011a01dc26e84e909ce13949a8854d0b3a165415990f503ee0bfc1238269035e00d48f4929b17de217c43387950dd61fcc3d986350c7a0a3c428529b93e228043ca86eb0fe61ecc31a863d051e25ea5f7c1350a7614bc26385510d3211a45f789ad13ea4a6c31a86530cb20a3406380df23f649344e2529b851e25f414d915e97df2fbc3ca51e98a7614bc2638551110e223c43e8839111a1a5c09b8469233247a43f78663053a21e4146828f018e037c32991fb10fe493602585af078947ee27b91f5879a166a8f4c46925e5466631a863d051e21e28c8c5b30399450e2a6859ca26f124c2488bb701d944c631a828ea25f1534273910389ca1672398c1430e6142f612c85670c4142ce12d80b2a15b0334356507583d2017a212c42502753a0e08e80a49ccb037c157828e98d702dc0524c6989de0af40854c558bbe4f4a627c3e1069a0cc2621c51106620f842d04c41880e4a6c2054c3d863644da615c30704ca3bb2612c46b08a52fa628c804b025e0bf417f830105c22fa48ae4bf7892242025f8ce8304fe39425f4c3e700ea02dc1e0831917d246445d0822b012d) (ReplayFast.packedGroup 6 0x457c2e586d9033a1f7448286230b221c9c9ce877c8cdb09e424785c310ce01e4129879501220504183825f04da258450084690cda37846e0823b230645d430f466d88d201e412982a1098e15342f489db09ca16745f7801b22bd123e0a081fb04f2170c3ca854d0286123c2b1818305fe0c1c136826b01221fbc42f85e70bd6275c27284dd0b3a19b494d485f82861acc3d48de100360674063827d035e0a3447747ef898e153410f807900fe216427284dd0b3a217c336c01b17dd123e0a081fb0f2a050c247818304d60244294c529042e087c7f045299c0e08646ee448f8d2e050413c82a10b86131c2b885730cda265429489810fde1fc43f986d50ede1bac24789ab09ca275c2c8807f12060674078448f8dd60a8409a84c707aa1e7c5da837f01de1efc24789d709ba27c25dac01f106600244328253247926062a691a30f66275c31a84e509ba27c431e8bb512f514a613c82a10b8605040b3853b098e14a422c845f08ce279c4eb8865174213944f889ab001220cc4c087b30c6a18f44bd9143055a0d824c0c01f0fe21fcc358876f0dd601841bf80ef03c216240668c628cdb0a8426387b10bce1fac3f9846508d211843758853130e13944c08009006a207400f91a7042e335a13cc1410f2a131c43a8279183a223c33685630ae215cc446887b08ca1faa336c14104f2307461684dd110e1e5443a888f054619b40fd84c70286060c17f824704da09ac8cc888d1072198c234930a985b223c0fd879510ea14e4263814311021d1c8d1888d0fde095423086d50fd6158c0c1826b107230a603e9144983b050413c866d09c213ac2c7803910e2199c0ce836101c2329c43c466d83f61e5443a84c702860c1c0c185630ae215cc446887b08ca1fac336888e8fd709543d885e70fd509e63ca8875028214e429785510a9a050c13c888f0b2a165c2728bbd09be0e3c1ca81f31102221c0d785eb055a196407088791cee18f413e8fea84f30504333854d09ce13ac19a84e1110e0dbc2a88409028619b42cc836103e603840d78e5d006a4afc006887a82831e542a8854d0282138427384eb08120dbc04c83350b8621d4440886f10fa221c333814704a221c415d836101c221e4716829702d205b413c858f11161a6c5f8914d174e1d025f8c3d70b9109e613b82788b87170c270866717e20ac41b04bf18f2a139c04c866709c203842a684e709d60cd4270836f0aa210243ec8bc105222edc4b689731cee36442098d949783378c10c8e10976f0a444b98497092a37e23ecc217043e01fc7ea8feb1caa125c4e745c38a9a139c27583350f2a13841b78551081224d449d85c301c224ac333861d97e239722e1c4e10562199c1b041418f2a153460e8bb709ca13740a0861d128621d446582a9026a05a40b5816d0fb2170c5dacdb906c1170e3ca89430d2e131c2a886350ca6198c16e87f10fea45348ec81b9121207342cf85b10b8624fa3ecc79510ea0c0418483610e7b0a340638c288c3b05045db84dd09ca4d4460e84c70a9a1f640b4816b02da167429d852f098e15442a682ad17de0d8400d80350c6a194c0fa82dd05260a342ca80c701be1cf410b821904222ed407786b30dc61b9c4d689f50ee61abc5e085dd288a17d4313861d14012f062cf85b10b5e24945e089c4976b15342ca853b0a5e131c447887d110e198c3f487ef0ee61abc5da85dd0b3e16c42d7887310fe2f060dd8c30976b172ca2285f50c4e1874446473d8a9a165429d84c7176a223c43e88870d2e0a8c331870b1782172c0e68873037a06e4616873c978317747e885af06be21fa5dac54d0b2a04d415080ef0dd643743f987b3135a27d45da85cb0b5e3f441af89c4976b073449281bd037230bc39e47d98aa2239443782a30fb2450c15683610c6a194c33182dd0fe60a3437580c701dd1f6600d819d23d2231a0a0cbb709ba30743ca85510cb203840a088cb11ca21bc46788dd019a18f472c821704323e8a0a0c4e50a9a16740b5816909ba1e542638bc10282250c43a892b0552337413b8bb482832f0427284dd02d205ac3ec816d01c2154432c93510a5e30d44be887912e625a41518141043233546c78e4f1cb2108c2488e5099ab21e4065949d025e33540af890c99ab25a443c854d24ce012401a8819003e16542e58cd4828304d434b853b098e199435987a90fea006c00f80cb23b22064a4e81b9028201244864c3589ba03842a88659098e0a5c5da821904fa09fc7474bb581c2154432c8279176a1a5c66e88870c7a198c61a928c99bb1a5c09a873d0e1643743d9828301d92ed644789f5026a03348d48bb521dd2f0627284dd02d205ac3ec80e10aa219643ca8bc11286223c4be89f5043e4d1a5e0c16b02d2137407084e50f2a131c34b8bc1026a0aa466e892b1276033431e87b31cb21fd413b91d899bb1a5c0b6816b02d2085c10f86650fd21fc43fa8773229a47640dc827912e625a44869267263e07ac2cf803b0b8625dc8c8896b186313dc13dc3cd06be0eb213cc27904f639625e0c4dd0f2a21d443c8887042e087c31e8fea8fb3154432c8795098e0b0417e8bef00361f645e08697186221d443c88870546085c10f863d186a4a343324c318d2e1e54263813505521cf438590dd0cca1ecc0778bc3843e0a0c4954bc181c21e542638943111e25f44fa82a1042e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c15185e7026a2fbc2ca89d705fa0c1c15687470c6625b446b85630b9609449338917058a07640b943978f2a040c04c80f70182131c0a184f10d660e5c4ed888105460e3c5da8dab226e36a25dac0f70182050c10d8e950dbf001c75e43978182050c1cb46b393ea17ac4e741038a9a03dc060814309da0cd43598ebb1daa086c0818da48d67154427184090a9a13b419a80c102861b7c35989811342273c1bc8bb5176f1cf46584bb589c613b41b780c10aa2050c08280fb17691cf607b80c10286324c10d8cac8d6713b42a681038d66040c39e46df89c613b41b7854d01ee03040a18ebf1dd2086c2ca859d1b5207dc359872e891b1e542a680f70182050c7538eb5043636843598099020613b439e40f78dbe03dc24646df81821e542a8854d028613ac27084e709de0cd420489350132260210ece1b06c2038207bc0c10f2a15442a68143043a24d436f84ed09c60cd41b7893b0812260407b8103176b50fc70d46df8f2a087449a854d0182050c04c86df176a2edc88b849f13012ede10e8795013224d42a880c102862eda5dac795013224d42a880c1028608c45da8bb7881213c41cbc39713012ed6060854d0286445c25089808dbf1e5410e8099126a1534060814312561b7c88b8981093e1284456c8ad10bd26069718ed11de610646d5485f82863b2ca088e228dbf1e544958875128603042a881431276038432c80cd0c7a388a10ec0c10f2a15440a184dd09d21b7c495821d01c2196413e827f1c451b7e3ca84e910ea139426e854d0dbd1f662a8814301c2196470d46b38f2a4dca2e1c5af2225087649588751286154449d80e10cb2033431e8e588283125c141897281831e5429d852f0a9a050424685c326a2139427384e909ba1f6403b84270846024435982191eda3da47b785950b3a07dc10e8493092238ec7bc80e101822de210ec54d0b3a16540fb821d0432021444389f5134a179c1bc89f1198e4c4413781ad11ba2fec0b492488d6701dc7cc8f831f42217c7d88491134a0de4359485f8a9a16742ca81f70aa2196432982ad05ba4e223ecc141091a4f2c3ec46b3910e1acc4fa47d982821df424645c3828212342e193cb0efb3dd410f8dc48b871e542a6877c891b1e542a685c3091a1df604c8101020613b4277873d97de1672246c48d0f2a170c49a853b0a7215442a6873d081204ec5bd84a1046224ac3be84191b1a374c1408dc48efb3da47c282811c791cf63ca85c3126a1a9437dcdcd1efe105c6e345c38f2a153427284e709d2137443a85c30dbf1bec2ce45c3927621d44a185511256196407080cd0c7a3922246c551091a3e845de86df081213a42e146df9eea1e5429d853916f612841188fb11c8e0a0449545c38f2a21d42a8854d09ce13742ce893b0df624ac32c80e1268d12363ca85510a9a12349a884e509ce13a426e8f990b3a21d449d84910df619647d8448d8f2a24d43528279a78a3e0a0a0c795098e15442a681430282039427484ed09c613bc19a840906de16542ce81f7032a1cbc00d8101005603ec13c8935127612342e186df082a37ec2498d9a8dbf3ffc2498e608b873f6481c8e7f0b124912246c14109da1e5426380e509d2138c27785510a9a16740ca81430b2a07dc397801b020200ac07d8279125e20541ec8335081224d493289430a7217944a08747119605a40b680610d7e1dac3df8381125a104c20c856f1bfd09e61b785510812153419a8279043e08646ed8dd51bb2363c2498413139d09e61b785510812123424782791fb2085c7004279892609e2247cd9b042e3952246cdfb042e3f5213cc9f5139e269441682a30cca0f643f8876f06fe0e042c484151bc2366c9d8827d01a31c5c36f80d08283123413c85c30a9a123c27284dd0b3a050437dc551055a0d8432982dd0e7905063ca848d04f2170c2a6848f09ca05042ce819509ba24ec9a8894302ce1544495865901c2033431e93471cf639642c486fb0291123e13c85c30f2a12344a181410a7215340a186a5126a1df40f987d9035e187417e83070306123c2ca892f0e8e15cc2e58941125a07342f2831f12123cc40de900c891f1e542a88bbd09be0e3c24747ef88c6096c2f28bfc8fb31e5449a854d128614e4297801b072a165433687470fb11df63ca848d126a153413c85c31286050429c859711d61df43a3819d0fb3212c4a0807b0bca1aca30ec14303e618723bec795091a0504007892d0a72002440a83dd126a153413c85c312860aa4263859711d61d1c0ce8197128201842f294570d7d1c9e0a1861d855a06ba247c93b0aa224ac32c80e10c39123613c85c3028214e429785510a9a050c24685950b2e139426f8395071e07cc0d782ad091e196407087d88cdb002401a448f8f2a14e429785510a9a050c2ca859709ca2ef426f8395071e07cc0d78099055a19640708bc105222edc4be896d12e617ac73b448d84f2170c0a0814303f6123c336826b001e060c4cb80090ac615c441a8a0107ba11942468217043e01fc4ed84e5135a00d400f8cd6891b095441a82a1098e123431187d521ba469c8d289ad0b222412246c699106a0a8426382190bd2276c9a884e509ba26b401a89f5003e3264668910708461234669466d84f2170c247814103f60a843ca84c702860244433825300f219b40c185630ae2280423486ad228a) (ReplayFast.packedGroup 6 0x3fb609b84690f3d3fae19b84429fc3181c9084fd187be41d2614c25318513d7e7af86d29f470f74129917a9ebf1c2c8d1444b8bc2112c2054ee99a5252247854ed5838206f46a24ecb85560b6414947e5a1221dfc3f2820707fe17ac3204e8f8416401a547cc0b0aba4b64547830e9d03107418a4e7f8aae513273bc47907c60c52730ce5702da414c10c8fde9caf3d7c10c8f209c77244c4df85a5138d388e1b889bb1b2a3f4a703c297054625f26ffc8010dee4ae26fcd1670235378e00883f1002d377668890991a5d373602088c29b8f257462388169b7317442db4cdd818209b4131826f19ba14cc5c480a699bb09bc13180a71b7209bc1318cdc9b7309bc1318db388de029a6d4c98307e2208a6cac959127608044b94d918a26194a6c6c2a101d13626464814711d133760608ca70629335628a845299a721ec442833710fd334603e80791101331e0269120959b0a6c15282a1159932b60538ca78a2a028a55fcabf09a22ae261ac2770a0e30d25dac25f1769318e0fd80c1028611c413583150ba2060a61ac27d04fe30c608b941d0cf130be34d81e70e7530b6280850713d52fee2f482550c3d1c560a18089045114de29b85190a2202ac29b8bfb077a142c29980c10a622a3428c85110e2a154420583a1177a08cc61680a5037a09848268245227e0b5c0718e8a97f7001c29b850b0a6603042988a8d0a32144438a8bbd17f602ac616c551014a1994130824505ae2434071865b04fa09fc74847158e2a307605580a505ae4a4a5fdc1bb1ad514de5ef812b0a6e2f7c33280568e2b154432d80e317f514de5ef851500ae06c402981ef0a2614245de86b30aa2307432d865304e60b6415881930a6e1c548488c2d0466001c1048fca985b145405d80a2983b14542848bbd1842038c60e8bfb1d22113413e9051092625ca610c23105b2399260ec5150a122ef4071814117f609fc226897309223a025fdcbbd1fda050472b4bdf800e000c6b54bdda65e16da3cac5510f292f062a8841f080d2ef63748084976f09845dac2e3048922b64aa8337129121b60f681ca8fb3191c2ca479588e611b420344ab895615345bd8b750b9a165432385b68d6716243598f908e7b163432946e9800e3e42359c589000e0212352c39b066919960529295015518ee24080e089e31544203850908110f661ec84d700ba198c38586be89df06ec0de84c489d744ec0a744c787f230fc20d44a58182154c01a808b01e6448a251c1430182002413580bd03060c540f984a187c200da24fc07f00fa20e2246c38706da0f9c01a44239402276c2f489428733050c117421d92e6032ca4e42138a9a0fa41f58576835b030c049410391c2238c2b288d081ef270419b899481df21b409740e785620a3a060c54d01ce139427380c101de1672060c0e709ce137406085510286196408181ad042603dc0a084971d4e50444b940f781ce108c9a880f70182050c75f8da904363ba2109c0e709ba040c211855109ce196407b80c102863b2c6d9821b1e01083e4bf85ab121906b607384dd0206108c27480e101ee03040a18e171c42086c6c44173889e4b3a077c0e726a213a427384e509ba03dc29d852f098e15442a682ad06c216545f786350ca6006c01a82dd051a031c06f8173249a03bc43f888f10fa0d7c27b82a3278d03be0b980e709ce139407b84c7054203bc37486eb0ede1fcc3d989ad138a0d7c1e6837e82e7039c27484e709ba03dc26389f5110e0a8c610410381ce4d4427484e709ba03042a8814301c219643ec8973072e217c75382811c29039e06087950aa215340a180e709d61384277833506de102404c8981139e040c47b82bb0cce050c10e410381ce13ac0a180c10a9a0cd43ca84ef013215442708409130226844408195004600e45db40e781821e540a181030132039c0b986a5130105ce07b81430f2a040c04c8551018205cc6d780e700fe123420484a1093e08c41cb887881cf039c0ca820f0286040c2a8854d018205cc440853b0b3a137c5de839d071e273c7798cb11dd2124c00e8e21104e037c0fe811d00e9039e10780f702861e540818099018205cc6d7888100f221644ed8ec704263a8c24684c711ee199435285910fe63b5427889a10dd606b465880e706f238842528ee8835b220400d81ad0cda03bc46b80c704fa46344b6420f818215443ca854d02e6276c1cc88f702863b1c08180991b5e03dc107821317be2f74751848d098e19942ca838f0fea137c5de839d28f6273c3ec82730e4e1f5c0ea823723b10e662a691c882e71acc081839902e60e7427843998f2a040c04c814301821acc2a681730732260407b848d09021cf44b6863b072e128c4568ec11d7e3aec2c490cc915b086c13e8d888c7703dc0a180c10d661e5408180990a9a05cc1cc898113b60a8c26388810036031c07786eb0fe61cf44b68481091a1ecc31d827f1d822b246d1473d8d6605cc08184df00721e5404c873d028603042a68399130203dc4ed85e713ae220409a82a30d2e006c2468539098e0ab42ca874711ae09448c680c7094e03bc14786eb05820b6417d81b3122d1cf607b80c102863a5410d8d9e8d67123407b80c10aa21024250849f04620e5c4be85eb12d90e5e0a188ac82e71e5408180990e7a153407b80c10a72050c1cb84df222e26044ed8881255a)) (q (ReplayFast.packedGroup 6 0x1dbc3df45ef9d5e3ad42098ea88b171e742f74527a0a6381420b904884f31bec13c8fa0812b025498686030c0a149a295cddb1bc2104c6ea452797b6029a263cdab1c0208646ed441b859e19f2196c2cf21c24f4c21f4221828e26020aaccb10e1e335a04ac62d0b16197430c830d060e091c137826904da098c2ee858d0b1e167c2aa8155292618ac29c845508de11d4337864d065a18d432285e30c96025420d852704422c8454e8b2516522cdc58c8b2d16620a6416181df07aa132c18f84f507f230fc3a242218a5608845a48b4b16a62d3451f84c716a114ae55e8acb15862acc5638a1f098f0f5418f807d098d08860ef81470a5608845af8b5916d62d8c5ae83f9063e3b42110c20105862f3475d8ec7050a088420c80c700ee01e46348a6e8a57292c5268a43149e080418f8eba8a4f04dc51f8a35143e290c0a382011795106e5108a1d0a4e106c29585fd17c231e2295c137143628e451e814707f22f5a20dc29f09fe1a5429581df220a27fc5a08b3b167a28dc1ea831f00fa106a4ffc695059227fca51452b8d2a14ac33d8801100647640eb8a23144a132c2688ac0944b2aec2648ab694471a543cf919107aa2ad463b8a948a570b241678a9e8a4f13fc34a8a250cf620042938a2315362a6426583d50f3d149e09b85270a5628a45178a31063e2972511c1df09fe289433d88030d2a476414c8a231455289616482cf1629288e27f867b26121ff250ec695143a077c5118b2f164e28cc58e84f909960f5409b82c905321d1250ec69515462ae455f8a1d158a0b3c1ea813722ed288e14f81df028e288c59f8b4f14760b2427c813725b1288e34a82cf14462d845ad8a4109f2132c1ea81370e89288e1008ebb1d8e3b0420983fd166a17b2510c69514422d145918b77148e2d54557813700fa077c0a3822094431a5427f8a21162e2c6c54b8a2d059e0a640ef8137220128865108aa515422ab452c8ab094430a7c0ef8147144a28845a18a23148928965a38a49144704dc8824a2189fe0fe477a8bd70bfa2ce416492d8812b297c52a8a67012a295c5108acd026a288c5138b03215a2b9a511c69509fe296c1ea8a230f324bcc5124a5f95c22b5c5838b0515f22ba45788b0104020fe418f8fb694ab295452bcad915d62b3c5768ae314b22bba52ac69514aa289c57d8af516062b5409b84d107aa13e48b48c2894ab1a5427f8a5b07aa295403b8a5714470f5434a831f09a229745118adf026e106a52ec4ff0d2a0b3c2fe8c452251295653b801b14a9296e5798af715b62b945688a5987f217f41008fda94ab13fc34a83d514aa295e56e8a2515fa0b3c2fe8137099644a252ac3d5174e1efc2689380812b295452c8a57012a297c5338a5d14b60b3c1ea8ba729971a5427f85fd22515326134822aa98f0b5433c44af86da12bc73b54c588da11bca3b506f868641ba181c3430605152618d8c670aaa152487254c38a16143c02b45498aae15246298a0f21055306079809098bb00d462e8036a97f0f8c1f88052a97b1124a5dc451062945c632e877f2122177c33f84290caa1204139917107fd52e61d9836ca96f111c9174c03823a31d25f1cbe318052fde2c28bf6a96b10dc8ae54b388ee0c52a58c4ed062952be2c283a517ed2f8e0038be2a95b13a421554aba58216f40f89312a8d7104ca3554a58a121302a4bc227052552561f68598a92305dc0ab5485892a125c7ca471b8a7e1c6aa3dc50f28f212fc261804f294951e62879298a463044421b80aa986f047461b829316f248c261bc1c700ca0142142c297040230dc39a8284a8b7077c14f82fa86230174188913aa8af032c076545385b22e0a531c2ab14c510f63a18781087902c603c82a101621b94076544f8c8e442a8d1c50b07c20c52111c5eb234601fc111544d8a221682a1fc47528b5501610d940524d150e61cd8784a83b0bf418481ca98db17842048407093a111418a441f883e31b284ec219033a4272851c1bd21454fee12e824505fa08aa9e9c7890ff94f1e66e82410c254f1605b939ca7630d5c009539d802e00441f8835aa71b4e3404b5389856a08aa9b9c309061a08aa9a9c25d01454d1e94f809297532ea4204532f88e2024a98bc06b00a512d625a84088caf31a408584e30cad44de27f9136a62307ec12f8292a61731bc0d752e38cfe16e20a9c3cf02a51b0e09b84d500f61b0a311c5e90c454b6634a82970c7e440296ac507008e16aca10471fa1c21c7c0e24df9a62e011c1688df8a57301ec26a80eaa5370b34282811aa52b0b9c3474e21842e086c710528d8b2a4b542cc524988da0c5291ec2d7170547a618d831726a602628e4c50d097546b695191951fa11b0628c851101490bde36086b10daa1e6c17b80b2a33309b414951918a060f3c3cf518d8d2a16941eb9128a30704d426d8c510f6544d60fd85732269188e12a8622a2f70bf43348690a2ef13e48d6516788a218ba8a1c58922a544ee1638118a26f17dc33c4a21a26e288403d8ad2a26f01fc03c8a2496fb00f4535c1db00bd299e5be8a6b14ca13245334a6b899613445354b7d89aa13642678b7c97f711845fd510782660f4c01f9106a2630fe427a92f0a22f144405551078a0a45b2878c0c90a020c2a877c4e520eb0fa418a504da3aa0ae401a503988fa09bc317500787ae17120a9c4fd02a5) (q (ReplayFast.packedGroup 6 0x1ffc358914d0a42202c020805e8a4307f455d905f11790a6e2a8861704860a6a21ac20d0e750a6e111864f0286442c50f8cdd0aa2185c2fa8635053610d40998c2d0a422afc34a82d5298e200487f86f7023600eca5581cf14ca287415e829303aa2b044ff896b29462352560c90d2946232255fc5f5028625fc4e389451122239c1638297057a0944292858f1756241c49380571436011c0c28d128a4b271c09992c113fa30bc377811b0076011c0e789268a4310d4111910b19ba154430b86350a4a25fc4e38891057a0a4c98881f303da4b045618907124e015c02385208a4b30b42a886170bea2b1c16a94c7018e200437b811b00764c545328c6b18d110d60a1910b0446287c66e85510c2e17d431a949d116e231443588af113e0b2427f82bd0cf20a4c87f843511264c440f981ed03f24b0444b80571586226c40580410a4306146a0443583aa1a54164808329450a6e2a88617014a088c32785f50c6a148414d8ac109fe149421a85f50c6a0b54a6380c9100225ac37b89ff0236243401d94ab039d149631a85f5158213fc29080a50aa2185c5638435a93a0b2433c87ff0d6222bc007800b1126202c02983d303ca52ac0e7805f0082226a14dc5f50446193c8858cdd0c6a1484052847d018227ac462897f138e1404163829b01922afc2928457257a277403b863306aa10d255fc64f12fe032416389eb0a02045c37987890bea0cf422145218a4227ac462897f138e266428082c701920cdc22c8117146b110c3c486f28a4314845608a3512ca2afc4534ac1916e25c455fc0c9158d28d622c8abf293a22bc1648337146a19e255fc459158e531c06487fd12d61e247f54223a216154430b85f5018218d432a865305ae029423e8abf2346088c5698acf0a422b54560899713d223044e28459066e28d4a634ad590d622142908cd310f6531c22c8a3495a7036460d45218a3e1482560c22301821544329910b0c2e195416b80a508fa2afc8d185f50c6a136c5678ad30a43148427f85031582262a569d10b0aa21954329861705ae029423e8abf0182468c56784db055204d411186950bea18d456894c725f21fea568c8b7115e2b344534acf99ba2dd4259947f0c6628162a6856f0b2d088e06085510ca6442c30b865505ae029423e8abf234617d44f588c5140a271c28081330d2e2b3c146947f052a0aac1578907128a224426d8acd13320fa40078b7b11ce09440a3822313ba0ca42154acd88b20cdc1e78acc959f1a5c06091a3138e12cc06c8b75062a22444cc83cb09b6116419b8acda86a1d0a565c8ab135e2b1e61682d518612b161f38014958738ec63985ab0b4e27f2560c9b7115e271c22c8aaa957f15348858cdd0aa2195430b82d7155e167255ecc6b17e52ad62e88ab4957701641f383f11b52229c4cc89ff121d2ae60a1938a8443050c47389dd120e08844a24ab788be11644e54ab581824b8c96081cb0a162ace1da8314956307b49714aaf855a2e6c5f744d989ae13644474aad83be1912552c1ed0029087610e80cd019222e2551c69b0d3227e2550c3c7258a074a54fc67b155213fc45b4a9d85ce0b6432a4a9b8a1e0b6c06d812e9533144ca094a978b4e010467b4a9582ba169c6964a878cb2143432a4a11826604e45084a6f85ae0912536c2e900ad29a61689106949b13f45264a65912221cc4ff887e94bf141ca0f867694bb001c72d4a5b800e39a23cbc13908b21e5a52cc4df0a120c5252bc47906b5295616c85bc94a3137c2858ef6949f11f4055850f06290cb62fe832c949b0f3c8c14a4b89fa0f3c34b918294934bfc23491752289157613e821923da4252187c38b0aba0c3c2398334948f15741c58c0b258e109a522c155043608646494a438bc2102a213c33506620f8c213433986f20ce483341718ad205c2520c1ed05be073251fc17d06aa2a1a51ec0f3006528ee1fe8d3c94730c6c2f08554946f3bcc10d8ec0946b1ff43c4844286fb13441be4a338f021b4220dc5fd083528c65188aff053e2caa518c2a705462b4a517c5310a722f9a3cbc3dd0f2d192e7af864a945b0e94a1b4a2b8f520a8403f8a5104a61ab21bec3d506f91ea62f5807f0f5128a65148a2b09a613545344a2b9452299426d8b7e9453134426b84d914d90df618f837c944f0a2432a4a258632012c1e04a2380924552510d3711c591d1e23e80168c5704e43cf4095812a0c5c315874717b64e72273c4e7085518ae315847d08de4c9c316462b8c56025423c847d0c52163c2a5815b0cfa005a315c0950a960adc13493210c5618cc237858f1442055c1154a2183f61774149864d8486439204ac0950286193450fc2b72991193604a864d19ba285c3194a1d928a24c444f89ff1211286e6c48147112e241c47a89ff85a24b52326c0950286337433e864d143611f44ff4a1b99ba030431883150c0e182428d80aa8e1f1824053464d812a050c66e867d0c9a02b438789ff88f2005a387ccdd0c651bee03c807b126919365ed80950286337433e864d03fa0042326c0950286337433e864d0e1e182c12186fb014a072c02480108e1f33742a891188df71634326858f19ba15442a6860b04860a4c31982b108ea21242038859066a09e233ec1fb0305193666e862c8c97118c61446458d2a4402315c2690c59181623e826f0c61180e268845f0f36) (ReplayFast.packedGroup 6 0x20477586b3040a1c843ce9045213a49ac67386a520011ace3c1807f0102050c77582192089020603f86e90aa2196c37887830f12088c0608553028618d439a80810a6e448c06e86b3000e3b8a359cc2d0aa2196c24087910e5208241638205052e1c5c359820d042e086470780f3026631ec676819d031e000c0d9921d284d1e4685a840107fe000c0038457146a0452040c63500fe088c378873502863a9471b80dd01ca1e4466180f31b86085c10287290d9a518c0404791a13a3d923c4c551080e3d5400390228f07154432d84b90de2088c03f86350e6a38dc3c181bb158e199449347838aa2196c25c807f1c6e1bc41118c2d0c6a34343c1913b0dee2004a63866500ae249c1dd81bd1d151e0e563897e8e6b30b413e897f05aa531c3328801121a1bdc021811a8de301fc5de46e9815615443c8865b09021954600840d044601fc31a8665014a098423b82450c5e0b0437887350dd209f44bf890d037a06ec52f47358cba050c0428ea50aba3d92378cc2d0266050c563811713d6249c4bf8a030de21bcc377869908b61cd43578789087e0ffc3c1872b040a0a5c12a873b050e187c0d982191d491e4603f8c1c8c570834108864485930b64a0e828c8447088c45988c50d2a22dc27f807f0aa218d433280ab014a226c119826108ee0b4c53786550cb652743178481117e17dc22d91370ffa200c3578789087e0b247928f77037a06147f388970a43163c2dc42c982860ffc3c1872b040a095414b861f17c208648ec8ea503663ada111c07f0aa20b241118499983a196a164c07f0aa2307432a4223916e231431a864f293a0b2411188bf0bee44dc3fe86af17f6227c05282b70537050ca40422380fe40e4052407f8aa218d42fa86172216088c14d807f116e231427f86950a4222cc22b84990c9e527416486791002287428580c123460c5445583cb07ce1344315880a8933115c46284ff0aa218d432d88b905620b5c14684c907f2031c24c92ef0f25148603f88c5116e13fc14d82232216154430b85f5018211d4290865b14860ac416b828d085e037c04580a48a4311d434a8143143e227c060854d0c6a193c28591a3293a39dc18a88ab06620b2414b83e507ce4dec33c88bd101601dc3fd880303d204e486e91d9234e094c435808b107901fe14d8223221633742a886170bea03042a9863500fe029423e88370f22148428591a3062a10d442289dd2246031c5634845814a11f466e8abd0c6514862fa85510c2e442c66e8223053601fc16f80a508fa20dc3c880c10c6a196c52182b1051a031c06f8ac70a4120de16f80c10aa218d41e583150a16196c158828d080a2eac0638ac713fa0f7c41b47918aa2185c8858cdd00fe0b7c09982230bea18d43c8865b05620a345d580c7158e27ac4fb89fd08ae132434d91308f2315442068407221601fc052847d185a04cc14d82230bea030431a864f0a16468c18a83e5086a12f40638ac7159627ac4bf89fd09a2115c163869b060910d61d883b3039d01fe616829b0286442c1118a1f0aa217d40608635086a0bf41848295057a0ac432d80a50a1611f45ed8e77062a468c1e583e7156a01440e980b7219e10bc555897f128a22444ee82c70192135403f92bc886b30b414d8223221633742a886170bea18d42928435108a193c16b828d0526031c06f80a503aa2b1c4fb892711ce0b4498881f9022e27f402888370de21bd40e9803d07be1e44358835d00ba126c00d84c918662772422c4352216088c14d8525185a04cc2fa80c10aa215340a186350cb6142c73b8a1d062a468c1e583e507ce0cc402881d306ba433c25c84e7108a2adc2b1859903e606bc00d8abb298e1fec3ff876b0d62453455f9325122e2df44134abf93521e844884abb93fa26644d789dd0d36180a55bc29b0aa2196c28580c1062a0f941e591a3221639dc1118cdd0c2e17d431a80a504860a4c0f984a3293e2aac4f5897f13fa241c4d789dd1122115c34d90f095572b1c555896d01922202555ca1b1556299622b8ab71315286e26a84d110f921166168133119e239c46d88c911a2235c47088d3058e1164268918c886b0a6c88582230a4a10d402883e70076050c50f8cdd0aa2185c2fa80c10c6a211450d92d30a160c5450ec47d0149286e616813305ae0a3414980c703ea2b1c08a8945124e27f448386f704a20b4434d945a908b0f9c04a81fd0c4a0a4c18a82d70a164b4a292d2e307ca172c04a452193ba12be045842e886b442c111829b086a059c06081d30a420dbc55084af1589148661681330536050c8858223143e154430b85f50c6a0dac32d82d7051a031c5638945124e27f412882d10d36045c37b945b0b26241a21ac3e50b1a2a8214dc1432216088c50f8cdd0aa2185c2fa80c10c6a0a6c32d851d06e20ac416b828d018e029423e831514ca16f402b8521143a04cc6168ac7138e249c7e982d1008e045c37786f7086a239c12885250b1e241c50d8b8f28b5149612889c7124e011c16885bd02862b0c29282111a3910d62de82d7052607540a1923d2622241c561829f173a10d468e452180ae16f416b829306e2050c45c88b7118a22bc44f84f5113614847e982d30b56224c91e931103f2225c45e880b053e04e40208845041a3472532c4051756014c96081ce8a4322bc46283cb03aa226c16985ab0cf2)))) (q (q (ReplayFast.packedGroup 6 0x74c3158050860b1fac07187a307961bc402b848707e60fbc2c78037060a22e44dd898d105a269447e8337007e0084643430580ae1ad418288bf1156229c457880b0d32132c09c8acc860b1fd4182869912f603dc0678bba890f1ad407187a30796121c1f886cb08b627c445f897b124627044d589f9019e0d7c2d38e748d972a8c02b80e30d9622e44b989bb13da20b448e89a5058e169c01f91071aea4dfc26890888d97015c18288ab115e22f4405889b06be166e2d380411ae1121e55180570d6a038c3fa87fb0d960c1445588a7115e22f444d84cb06be169c6308acc860b04cc243896b133a033c16384cb0609121e0998487121a2444067859a8ff7015c4f888bf1246121c4e047eb8f460f2c1f083e907d60fb410986f10fd61fd622d845913291fae55180570d6a038c3fa89f1117e1fac4e047f580ae1ad407186cb0fea229c45788bd1016226c2b28337008235923fac7eb12d6208c48989bf1306033c01e85651a111fae243890d1026033c01f9376890f04cc168804722da4ddc24584871ad91b2e45c89bb131a27b43f5891c884f14fc29983cb13ea280427a869908b6109c1f083e907d61bc44354427918204cc060854d135a132c89889db085610bc21386f1138a46ac49242ed80fe02ac17180a504c20914304867f0fd20a1c2998081018218d432386510ff61fd44f082ed01ca037436549e1956a14fc29983cb16ea0f841f583ed0de21ad4551886b157604cc53489e113ae2adc4e04abb9166202c269813915a127860998a6913c2274c55b89be94d3261c4878983103a134c53449e1826615944f0891712262ade2698acc93c304cc1688df91366208c269803d22d921ae4608a01132e27144fd89250fd715946fc42ed956a02ac052826107960bb446089db111e28044d681330a02134424c86990f32250c3578bfa85db2ad405580a504c2278417685010d6a22fc43583e507c6126445e88a7113e15943f542ed8156029413085330796030417680c70d9712f439b836c85db15340a186cb13c20bb409982f5117e22cc44f8c190bca47c255ac45b08ae275a35ac50109fa22ba176c69713c214b43cc879f0d6a1abc3f982ed117e306444f42ed822e0bb4163936b0cc1278626984d713411fd629f853301821fd425e84af01b91fd629f8533018215343fa842b0706109c1b647f58a7e0304216931d07060db23f4c07f0bea02ac5db80a48e6f1534a474287850e02aa399c0c307311bc60e681cf03de014a354c14328851a06919879516f50a1e900807f05c6030412280a50d021cd2040c07f018202ac05282e304c2091434080810de20c52111c54d0afa0fbc5ea41b7837606fc7ac408180fe02ac17180a504c2091433f862b123602044228113822606dc3f48d20836f06ec0df8f2082271fd4042408180fe02ac17180a504c2091433f862b123631ac30489e7116e050c31a80810d5225c408980c70192221463489e90932088a089c0850286044c117893882270b4434c813304aa0a5c14387370e661bdc39d81b702251aa64f381430c921aa44f482239272179c9e58eb4810322dc03f80ab05c6029413082450cfe18ac48d82d118d618244f381430c6a2ad44b886490ca21aa44f489e11272133415185e709f6088c12a8080956b0f2c4f38699116e04cc0a18273058e09f413a818511f64b5c49c8255156a0a4c0ea80730e8220ac3588b7c956b24e44f3814305760ae44f480dd0bce38846cd462b8c560732422c06b00a11fd67b98d348fd306f46a7462b80e6073c0f694bf002912660a19388836b0aac38a813c81031a5c09986610fd21fd437791d90232075401d81b50101088e06380cb051a0abc44240818526507448d407f8102088c42289eb05aa1264616807f0aa218d433280ab014a246c1308a6f0caa25c413e8185022e23ec37b858f100227942d2867a81032114040849900fe050c042823b12aa28dc49c862b000e3aaa51bc14327f518ae03f884509320204042823b12aa0294130824505fa1544537865b0caa199448d822313d60b5461686350c5608642c789e50b7216947d4462b810a18ac10888ef146e031c0648c6b25ca21c2315c20d0d2a04cc14f81d70c561cec0e08c5a9557050c75584391d5d290e49385f7124528de08b9219050d28d64bf85f712f52876a30873a920f25fc4938185120d27764bd818512452116040807f014a40e4055814327f62244130855114de196c24c8c6b0ff61e0c21c8837906e085c10c8df2906f501c6d347fb98d6029405e883716f51e0e0a184c7146e050c10b84c68933020403f814309321e0c21c80ab014a09843fd93fb108a3b047ec8c6b1bb6087c448c9450bee2502422c07f01560294130855114de196c5058b7b18d620de2a880a5141615349b7834f07260cc23fdc47d0c5d1e4e0038f1c8f2317dc2fd89628f13280c2fe895e8f071264040807f0cca02943c189270bee40e449147839e323dac06081bd03763f1c6a485bd077a0ed439ac0bd0629126624c86f1817a029224cc6f1093227ac1118c2d0c6a246c39a82d51a6a34840de941f15511cd611180431235126603f80c10aa21bc402b805107ce0c5428584988de301fc33246e984ca2ae2359c3f30b6d020603f80811f96001c792408180fe307460086f10aa2195432e86e900fe15340a187830f12) (ReplayFast.packedGroup 6 0x6bc47d47b98182050c22d846908c2279442e89cb232610bc00d801f0042022c0d788708f3301fc1748533288a0c2c036830d0edf072c2dd83e30d4f0e0400a45c185ea1f04111813900da3374551807f05d214cca22830b060e0c342cf853f079603042a985510a9a0be42e088f31352268c985845b0b2a006c41d8647098a102c4d2803b09ea46c43cf9141099210bc4d045c18f821b143db87730b3e0f2c1f083e90b76448401d86a70702170446d46a783ca017a17cc7c10d8a088c03f8533288a01b41e581e105f20f842dd912f2241170646a815311a1135e06a865885eb088c03f8533288a167c17a90fb13c90bd6111807f05d214cca22830b00da0c1c186859f0a7e154c2a8845b05ea135c2e0930b072a43ec4d445c1920223cc95183e90aca23c226bc59f03c243ec1e589a907c20fa42dd89bf1322448419b803b0d4e23841c0c26b00250bd6111806d19ba2a8c03f8533288a0c1c186859f05ea0dcc87d831d8a9a1f644f642f98a9a510217ac37302720f2c2a8854d090213d4265840b0f361dbca2084cb0a7e0f2c06085530aa243ec480930b00360e041bf831d06be10ac4df89d307c60c7c4c8422380da3374551807f05d214cca22830b060e0c342cf853f0796154c2a8854d105620c4419845b0f32204498583950b2a2084323882d09ea132c11187c1200e1f342e082f910261594890918b1b5200ec3f4422399ba20cc22d8aa307961e7c7f682f5100a0984135822309ae203a3ccc8310b3e0f2c2a6819503c616642e283e107d21edc2dd8823103a1dcc890803b02a50c2e1f9830a8df3097c13580a68ddb097c1308de280db14cc03f94450b8e01b22e8c11d0395079e4a589a912d2079c49745c78a7e18bc2e8430b87ce08f402485ba847325344df896b1262079e34d817185860a12036c14300da0fcc1f781558cfa0052036c07f05d2091403680a723624a0c063853f0c6214cca2283cb0c6a2a8c0f3823d02e225744fc8831049e17ec22d813902aa462c0e5931f137e07b448084fd11c208e44c883e9135247ec18589ed01ae222a11cc45b066e15ac1a441558a7e18c44fc85bb12420f8c4c8815511c205742b58f5c82ab0f844d489f90a7e14cc06081430306128c05b81f30e6210bc480893f13a600842f4815482e308f429f8631048a167c0a1823912be20cc2e385bb12460f841f184d1132a05c447181f3030505c60f4815d049605c22e3c1cb263e07b426883e9002913462a68598847b0f9c60f85ba847314fc318854d028608e42b3823d0206060c0f984af83da16ec21dc3e10b3108f62a683e307d216ec98f8598847314fc3188aa3048a167c1e5854d028608e440b813925461eec8a686af047a16ec1f083e30662252c4a4843b04aa096449488cd030602dc398443b88b60304310842b12a2134418f879b08763fca11ec45b0286072ca0e931f03da23b446690bd045624a40a38eef08723b7211cc45b049e17ec6bf8f5d1f4e18840dd87db229a4a8c2e3881303aa072a0f3caa3014e167c0a1895513ce279412781e711b6060c0f980b7001e00240ea81ed11f61cc44c5882b123624e42b2813925460b2c14f90d883cf093c4f2859f0796159c0f385c7047216ec48d83e302ba05c44c542398f721c2c3e1807f23620ba40e5931f03de23ec415823912e20b0c987423980fe18d432480d513d21ecc442406d8a7e18c403f82e9048a14cca22859f0222050c01d83b500da060c14982950d9606c492f80490dda08e44f388db13ca1fac415423995461e64257895f13f220cc3fa91ad0272079c1258569132a0fa41b687fb0e820b0c11c823d010a1be478d47fba29a43ea3fac9c1235a15a44ca83e906da26ac3fa80851e4a3d2c71b858906be09f40c990eb01a51fd609c81e70496050c0b68ec91fa208dc97644af8796135c25787eb137d135e12c8817106217ec2b381e718e23d7486d8fe2895f0f2c25783e909ae1fac4c844d783ca0cdc35344af86da12bc3f589a8895f04e427e845b0a660f2c06086350fd21fd432384bd07ee135c2fd895d095e258226bc45b25e210fc26b878113f61f4c85e47f593da1fae2b391ac8f332a8c1e58635119a238c46a88e1101e116c2fd84fd02721e641f488d3095e23943f4864711b91fa613d84cb24291e664688103066e40aa376c11d00fd1b2e1da805507e616ea036c3b5038e01b402a45d18ba2153435ac3570aed18ae0f69317039514b60f681cc895f135c34d8c510cc5109e213889b0082202a243c3e906d9109e023803f10250bb666e814305d90c161f98cdd02860a1c8d7867c85db15c433e42a982da3472151c8a11136057415183f107c60fa440588af06da3732151c8bd010a1534453857b0ad206dc695428787e606d61f7801481030cdc1a4407f8fd20a1c29f83cb010201fc06085510c6a02ac05282e304c2091433f860905da102c1828659084e06d434b82a3117227c449d81330a02116c60c82550bce1f7486f879f110e134c25789ce854714fc1e584f5099a121c154845b08ae1fd415194bf07e21b8c0e788330dde48ac49142a98266133427a8697018214b43cc91310dda1abc1518c19126a10bc03b808b10ea0aa4a2b42a3899a03044eb8941085e0a8c03b808b28ae2232243c8bf113e116c1518c190bce47c2182c7a305c618d4324830507ce)) (q (ReplayFast.packedGroup 6 0x18ba010c021004623ca252c07f01364e9c03f800f00da04d417084d124ce337404d82450bea14cc1e5854d028618d41b68ac300aa04bc941859b0b2a19a450f84a50526024419a81d50a47148c6b880031e8d148e01a81430f121e4429183790f2e3b4c6f4900d043e2052291c9af1352140c291479782860de400f8ed31bd2403410f88748f2321fc411801f13391e266468003197d166e2a880d701aa196a036c00f00fe01b409ac5b90b6e0ed417283e307ce2a940e5406d801e01fc2a8860f0b361ad42b5854d0c6a1e2409a8ac305ca499c036867587d216621c3c9c10ace26fa036c07f001e1544307859b0d6a15ac33a87890c6a04d4561852d17aa0b940e6830924ce073c1fa91d1051a196c1c387910f2e040c0368a030b4627e23cbd02b000e3d723c8c03310fe208c4c189c1137e23d400e856519d504d62a8860f0d6a15ac3c483e107c604d4189c04f039d04d62a68577066215ac2a8860f026a3d747998f3f068626644c885a5121d04d62a683310ad615443078143062604d476b8ee31d6e0d0c0de890e862715342bb856b0aa2183c7f18fa7037a249c48d89231242242c48784ff049e08dc1899322826b15342bb814302da040c13581348f1340bc0038f60890f015424346b585c24a4a243cd831f5640bc7b081bb1236244c19b83a5121e121c821456b8ad61e244f3467587ce1704561800907da0f9c1b683f10a9a0cc42bb867500d601c4255903f1f4a40248138d7b19d216241d290688ceb15342bb85510c1e239c47188db020617dc82a45c185ca489a2cdc551001e183c03f8de31726029a2b5c79113d617e44aa452d85ca14b2291cb330ce912ae03689f90ad22652036c5670ad62642033c25b1491003e036800f0c1212ac2a686b500cd0b0e323864901c10a161a7833080cf01b400784ab00fe15340a1806707d2090404d8de3026b060c076c1f30b31008e010802310e1019e033800f00fe026c00940cd81361aa2033c4ab0a9a01b4007860907e215dc03f809b1bc6097c354400f80fe019c3238649001e03848d8806b00fe0ba403386470c92003c07091b10aa2050c0368613143e3374255867f0c6a03b406692670576015414983e30b81033614284d107c221fc41189bf12d625344dd8931026a078434d80cd02e10a1648088ed10e223bc40888eb11fa1a6c0f482c3026a033414240ed80fe0ba403386470c92003c07091b10aa201b43098cdd0cfe14fc1d08055039a07b400a83570c650086010801d0f2d0086404802110f9003e03386470f461544205814300da184c50f864919ba12ac33f807f05d218d415e829303aa03b40e791b103a6031c711873f0d36003c0fa84a504723f4c2c985230dd604e40f391fb06be166c48d8457122d1bae40b82011031148e49c8815125e24d422b813923f5003e31a84ab00ce19240a1855100da184c50f8cdd00fe0ba415e829303aa191c3d1867f01da074c8d880c70816073c71186eb03f21294007873f0a7e0f2c29187998ac618ca11cc823027208e239fc1d3137e25744bb893f04023f4a291c69b0b921edc8a6878f0a461cfc49a4523899229943cc81390a4622744154799847213dc3cd473f904e25b44a8813926311bae66e82e9057a0a4c03981fe81db01fc033811d01d9139e47088cd119e232c34d9318894b337429f854d0c66139c627834d07260fd2076c0a7016e31a2033c55100da184c66e867f00fe0ba407684d72362029c252806718361962033c5330182154c39f83ed07ce019c1b686eb02111cfe29980c10aa60e1c01b810d02120c2404581cd22460ecc02a43878a6603042a983e100aa0734184810d02160e1c375c08b2245129603f84d7236201b433f82e90a6603042a8926705720a4c0fa947f021601541d986590e7e12945f744d78aa2035c26b40ed89561bac07647979042008e955802310211bae0b3854d0b2a0fa41f680148b8307cc00a44d989fa2b32007c00f014d03b6255854d01da0fa42ca40ed8e6e01b425585f501da0fb4053800911c2236c46988d511a221bc34d84fd09b204d456640ed80fe0ba4036867f0956170402a91b1018e01fc174806d0cfe12ac2e0805523624a0c05385510c26337429f83cb0182050c31a8015016e1e5c1498183052a158c117842f01da1baa3b7c06103d2076c49046eb901221fc44588730082169c8d640ed80aa03b44fd8835138a24948c78a9681db1a5c3d984db0fe21fcc385914d0dd603b499587a113ca20c44df876f13211e5e00a854d03e6165a3b7c4fd0f2d17062a692670b2d12ae036807f0aa212ac18286128957026c17a430b8aa24f1a17cc1fb050d0bd61f983ef0025088e0f881cc80db01fc1748533288a01b4185822307de0e04143422380fe0ba42999445061601b4186822300761dba111c06d19ba0bd44fc8223060e0c34299807f288a167c2a9855105f2240c985801b09890be60368cdd05ea27e4111807f05d214cca22830b0b3e0c744d582f907d24a8c4ca838120be040a18ec02109890bd603f82e90a665114185853f0b820dcc3cc83b507ea0bd4255923285eb01b411182f50f821b142e0879900761eec299807f288a1b2c1da8373027233745518307061a167c29f83cb0f721f0c00d9193137e0c7427e87e88f870dcc2a6814325191eee183830d028627948c9801b0042) (q (ReplayFast.packedGroup 6 0x1e862a8858f03ee2de432a46fb838e495a340c00f01820c3c18a80bd00fe133c174800f061e01b431a80a7048a17d433f86090d021bec060831508aa050c9b9822b045e177414a917b056a01dc9c6856308e6198c42e886510aa20e442987a110cd198e05780670da62804446870b09b6198a3dbc1c1037e021237dc681099e01b403f82e9014e0914304800f01820c3c18a854d028608bc9c684730df51a06267806d00fe0ba405382450cfe073c30485f5277a4a0c00780c1061e0c5422a81430d0211cc04b87b70fde1e0c4d9891713a63f4c2d387f50432086c6d64783839e1e0c4e08855122617a403e87f51ba206fc67c478382863f4c3c1883710121fd420b880b843236b2404c14307520e8c9b28d188fdf2a8c49c8941109624d4498893f04b604dc27e83d10d8621d406b893b0f73132489847b7a26a00441ac87b383fa5282340c07f099e029c03682e9048a182434094c1012203d43d98baf262200423d9c54d0df51a0603f84cf014e01b417482450c12153434086fb8aee1aa2340d28300fe133c053806d05d20914304800f01820c3c18a847f0862050c00b81fb0cfa50e403a8012899f003c060830f062a01b4267910b08fa189423c86a88c63127c37d884a899f01fc00780c1061e0c5403684a5a29648ba187c07f0aa2143c28d86310ca60b6c1588121051902fe5ef8f6080db0c3c036800f00fe030405f839f82420c52187c06d060e003c03f80c1250e18c405f831480db029c12f801719ba01b403f82ff060e4a1c31880a704ba097c097800f01820c54186855102861a04239809702160c3c00c865b0cba0d4c25e839f14a216342db81cd0a4e1fc456187f5093e373c6d68ddf0aba36621cfc36d00960042187c06d01820c1c03f82ff250e18c4053825d001e0c54239809702161a0466e830b04be11540978247061a050c3499329061e191c9808353094a00440248063035e0e7c53382a1130209e4294892b11d6061448444a5812e091c183830d0182050c008804900c606bc1cf86a514ce0a844c0827902da212446588c710de01f414f819d22bd0a8649a88591102127c15092ad22bd0c3e03f82ff00da0c1c9438631025e029c12f8cdd2652030412e800f062a11cc04b810b0d020c2c1868551028618d432c84bd23360c3c1dd8391035e004402486a50d5a133c25246ad9082232c46b864b11c91a96042926512da23dc0c28916899f050c267816d1302272c4b688f7122e061455544a588e6025c22a8cdd0ba2381c3e684a48ba325044258943126a1fbc43a44cf899e402c70490bf2095133e0a1816d1dea36c485f8ed680db4bd43db9283018e337418682ff001e01fc0608121062a11cc04b86a506a601b447589350f6209e406a892b030a1744484406d899e4fe4007806d0f6e030403f8cdd02420c54352835308e6025c22a9283018e153431a86ad0b36035c3dc80370b3249343d9885913ae26844d989cf026e1e5a3d9c455174e1f3447188db11ba234c3d988d48f7300b400846ad899e003c03687b7018201fc09083150d4a0d4c94180c700720474239849f012e115466e8247061a0bfc0e587bb06b216343dc8a3113b61ea444084db0d59133e007806d0f6e030403f8cdd02420c54352835308e6025c0638307061a050c08787b1093e133c1cf811d237600843efca451931133e941814308e6127c26380c70972133c46d88d707f22372267c4730f9a272c42c8881139e133c05847b19282212c475893510ea0a943ef46a58f6e003c060807f02420c542398307061a154c2a8854d26161a943d847f58286382c7f287f3842e3bea3f8c27924ca1f3442088e3119201f42f481bd1c151f369328143130205b41ac85288a4f11cc0a188cb121224d44c0827924ca05b40de83590a4d1ec63db800f018201fc66e806d02420c54239809725060c3417f811d03961ec45ea87bb1282232c49f8909126a159c13c92650f8706ec5308d5a8f772f540a187b911ae275c48b89d30ace14a474f8eb10376346a3dcc143130209e4932852926ca05b40dd88c88f6301fc2a88553060e0c34985801b0f6e003c0608121062a11cc22a80c70b1e164426b8a290f521ec44e58939145622123d4c84b10b220e43d488668f63337412380b30da61c2c86e87b110ea4ae449a47b1816222343d8888e8f6f01b400b47b389fa1a648fa47a18d3229323cdc3bb27791e664af895912961a648fd894c8f2f1a648fd46318aa2143c28d865a894b3374123888113b6275c26d85e725ed127e24f8cd110b1121e239801680db097c0534019860e0bfc2a886550ca6036c146400f803201b4007826b050d003e00780190bae01fc1f283f30b9a03340368bdb0aa2183c35a856b07d6163c01b86690bb60db414982db05ca196c02a8487023e120496f802119ce4fd464840cd8aa2195416d84a480db0bd400cc5530aa2153400c83f107da1e5c036857b03f201c42cc8669261501b6007807f00da00641f88cdd0a7e154431880cd0c2d1e5e007807f0032154432a865300d62a6a00cc53f00da33743cc80188f13166c63444a58aa2195432980db15364a1c02a80238612073200cc07f001e01b466e853f0aa2153401184a50b2e19a431786330c2e0b8404d8019052512962a885930caa194c16d80db28fd008e007806d19ba14fc2a884a50c2e) (ReplayFast.packedGroup 6 0x12961498b790fde0382066c00f013a033202dc05b188e1afc4c889d313521dac3df449f902a311c49f449b9902321411d8c9088831124a22437f88d60dfa066c0cd00250eae0a18093045d0dfe20187e708560e0c198434d828632646d1819d1b89079e11d93dc819b003c28a80c10a9a11b418a83ef07d202740f380cd069a0dfc07085990c3a2e221bfc0cd03ce003c28a80c108da0c541f7809d15220fa42a8854d02860dfc943865b23624a3402a437f8a2a03040a18309060e11021a6c0cd03ce0eac007809d01821544138834d021a4a74916434d801e02740f38515018211b418a83ef07d2047c3f785530aa215342cc930b061a1b22138c0c1253e025c3f7810e819b003c060851508da0c541f483ef0a9a1f6406642398806446a066c00f0a2a0304236831507d20fbc2a685990182003c548851508da0c541f785b7019a079c04e85530aa20aec98581f31711079e1d5800f013a0304548851508da0c541f4836d07de15442a68035006e0ae42ca81e70b361e2494380970fce196a0f3c00f0a2a0304236831507d200dc0d283ef0a9a165401a82b900360d3455183ab013a20ac1e58a9100ca18d417486490c8e0a4c13881e7025e00ec02a852d0b3e08e424d84c513f2218c4df837f1351126e4158833100a208c410837f88d213dc3f44239905a13144f641e785d20274415836d018e047498f85bb1c461cfc24c81e704720d7c1bf449983ba07a4409437f83ce08e426584f706fe126c3c78768869b03040078a910a2a11b418a83e906da0d3401b8cdd001e14540608551173648447f082db023e113c9f4434d99ba0eac007809d01822a4428a846d062a0fa41b683ef0796154c2a8854d028618d42ca8599251a19a49088fe10c664c2c2dd8055158617d42b1834d06020754097859b0122148a220c46d062a2e241ab81828757003c04e8515018211b418a83e907de15342cc90f717110c3e24f863110e901fe303869280db0b940e640658142003e060807f001e01b4187831500ca11f412bc47901ef029c17087a10489019603f806d00ca319c8a5800f01820c3c040d22f0629019600780c1061e0c5422a806d00fe15440a18635094a17d403283f7219e48cc2038a0b0f2a2f0423a822f0c1e513c1df865100ce02044f3894101ee02e641b80b91f9102060a1822f010227a449c897118320a742f3883b0fa9020612d8143045e020412b8753016628cc22042578286179c4cb89c5066e20dc05cd1a11d7902068fc87d30faa1e043858441087e1d4c28f84fd1c0e19844e24067828608bc42e88651096214c43388550bce0cdc41b8fc880cb01fc036830f001e030418a84a50bea02e422a8551099e0ba48d8870f0c26026c293807701021264239825700ce01944ca4257817201fc26782e90aa218d4036830f001e030418a84a50e1e184c04d852709b6020424c847300ee46c42fa84550cb212f41ae825700cf21ac033425780ee00ec4f3899512f6280414e8257228a1b4436b87730d620eac189804b124620cc1ee8a6a875726544e080f7079e13f41d5425780ee050c12982571282238c04793730306158c33144db851a0abc155809080cb050c0328b110121019603b80c1057a023c149810d12820754032801b1f4620ca24cc07f0aa201b4187800f01820c54252870f0c26026c12ac1432719020603f80b90aa201b4187800f01820c54252870f0c26026c2fa8143010211cc9c6408185d2026c432869910ba46c4060831508aa214c00b80130d52020c0bf808117d20a4c12a885522f6212c27e849910ce2b3426d88388a4f01fc26780b90aa201b4187800f01820c54252870f0c26026c8d885f508aa149c2e0885d10ca095436c808190a6004c354804b0ac621541e780808db3219401d847310b22fec2f487db0fea1ac436c8a41226a211c43185a710aa012c7e888048db311cc42c884106a61f322e0c07f0172154431a806d061e003c0608315094a1c3c309809b236200ec2fa845504a6204423f883506b20d4c00880b300d2170436c91b70fe21f744e989d7217a235a41ad13504a611540608143001a0d6405981830da61b5c36c830903e6437435887dd0216127c41a8bfb13a63f44413483593ae2234419890309aa4692408c25305d215440608315094a1c3c309809b236217d422a8473002e004c5b486a902fe02cc02581090ac60a4c36c917b0fba188441a452780fe133c2a8806d061e003c0608315094a1c3c309809b0bea1154293881108e60e644a0884b04b602cc36c87dd0c4221ae2b186a890771c2c32f483593ce27044ca888d14962802408c3991269149e03f84cf01721544036830f001e030418a84a50e1e184c04d8143081a0e6423f8527148224241ac8183061207cc1a9928711d609e40c2892a8a4f01b403f830f001e030418a84a5099e1c3c1cc85510c26026c23f835300221704293470f88fa1c3a3d0c6250d511a064a6890b0b56258a292c7a10b7102e600780c1061e0c5405e80b9061e01fc08e800f0d020f0425c80e105120f1c08f80c1062a01b4053824518ce10a42928479080a004a05cc681001e0304187807f0fde204418a811d01720f049fc810e905704e4415481180fe035406b8681023a2042415c13710092046187806d001e01fc1e38c552296029a340c07f023a1a023f7c2bd09ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c43944418b7601440a180e9084e3f4c9bb832f9b0235c46a087591a390bc62dd801900a2003c2a881430cb62b0c3f380e90132109c67b93771b0235c46ae8d1d0d9e3232066c1430aa2154c2a6859505764c2c9b981f3061a006494685c100a2003c060863500ca149400a8a91158603345c4835717b603a4161c4271af60aa469640e9828624c41c38e611df103365618893101e239c4708aa90ff61ffa032c0190c92191c0714019801e03042a68515019a00640328baf02e20fb407482718b821652074c0cd0182003c28a801900ca05c41f68baf09a10196066800f0a2a03042cd801b00ca003c28a80c108aa11ac238846d05e2031c06b8093023e03a401c8b890e720c3c13882c301d728a418787a9015e1b4c86e876b01d621ec43e87bf110109c60668019183e09c43f185bd0b1e2b0c26340e980360334017806505e2035c007847108d6050c049854d08da4434117830f096e031c23784550c6a0cbc2c687a9015e1b4c38590dd01d10cbe066801905e2047c60f800f08921534138806501ae11c428a85bb0b2e511422042f1801e11b4238846f04e200640328a9b0a2a03042a8854d025e46c422382ff0caa12f41b682a18d5216342bb42718032019454d80cd001e1454060855107ce0c540b88271144604bc8d88be9088e0bf432a810b14a20f1c290803884e303040078515019a00641f3831500ca12e438d40658182003c28a80cd003201941f3817125fa0f020b8c31508e2147a032c0cd001e1454060854d00ca05c418a83ed07e616520b8c0cd00320a8403287e305d2307c007851509ae02742a88659018e153431a845508d611bc2368449088e44341d58693061e16ec5d781fd00362de412387a9026e02cc369870b21ba1dac074802f145209c4075887b0f7e21f2074c3ab0f520c3c049852302e228c4074888082e3050c4c082792572066c43a888f111a17a432f406586e20a84066800f0a2a03042a684b5058601941f6802d062a2294178846d2219019600c84b5019a0ba460f800f013a192415080c700ca145406086350a4e0fcc5d781fd0b1e0c544528b89001a52dc197801b2282129422a846f0892099412384cf0d4a14ac4238865109e210c425885903ae1a645d381708a570dc40a1813701661b4c3b5863104e226042958219125a1efc497452b8a56105c20c8fb68c6318c411d8de11f763f547ec8f751f921624330c4150a6918c60018d868a4f03342a68527001e145425a82e9019a006460f85bb01825114224859b80e20c5225ac0cd001e145406084b5062a01c406683f30a9a0fb4293c5c10b3112d606680190aa2196c16d8c1f001e027428a80c10a7e12d428fc07503f22e2225ac2a10b36006400785510cb60b6c04e846b01261454224846f08aa031c03280c10c6a16f42208039099e2e242c7873915860c3c6ef8e0d047636fa220c5bd001e11ac04981430b1a2b0c117830f19ee00146f842a18032003c28a8551025e46c416d865a84e326844d989cf0f2e275a00cc00f0a3e11c4236875d001e145428f801908e20334060814304e222540fa8b89060e060ca62844084e3003c28f846b0a9a0a8428a801908da14fc2d08471019a012c0608143096a0c1c9c6822f04e20afc328837105e2167225ac00f0a3e11ac237854d05421454223846d0a7e1684238845500ca18d43188093075612d4293884311da241447b890310e223ac12685e724ca08ec86f4527801e147c235846d0a2a153429f85a100320ba4223846f054211c43188093075612d4187864b08aa0334024804b0182165c2ce81fd05e20a4c5c4818106e244e4328867f0a4d192e0a18da104f24f2c49a452787560c3c0498849015e1b4c39689dd0a4e327c651861b1949149e293819d126a1f144ed45238a4623aa318c0c109ae043225ac093075618c2150c00f0a2a147c00c82e9088e0334236854d0a7e1684238846b054212d42e0864b00d20a4a325c2bd056e024c318c30f069917060a182bb112912d6007851f018211c423584b5073204749a344cf909a04dc3cc44b58542033402580190c8e0dc4324800f0a2a147c174844708da153429f85a108e211bc235804900ca025c1388d95061e0b0c22486930b76163c35486a50ac6133c11d895f109a24a44a885e90f8d0a86066800f0a3e11b428a854d0a7e1684060804b0032191c1b882f10c92111c238846b08aa01240328143060e091c44a8b8904ca025c13886a5061e0b0c533834d054236542248279109202bc36990dd096a08ec267cd9d1bfa124c70144b590ee46a44a34019819a012c007851f08da14542a6847108de11ac02480c10b7a2e2403184b50aee2b0c354830704ca00648df8a77061e131e6df80071be112d6066806900c6003c28a851f08e203045c4804b009216f4236854d0a7e1684237846b08aa10dc2a881430bba158c0c0938d045e09c418784cf05e216342c884b506e219542e8848104e6131c1a68a450a46149c42c888113b6275c2f38bfd049a42ba293c1431302067413c45239086241432588f6869b0d3429588f6899f003c28a851f08e203045c480cd009601242de853f00d217740c085510a9a133c32a859d05b62aba267c0cd0096003c28f8069009216f429f84710a2a03045c485dd030219a4267451f819a003c28a80c100d60c52267c1290525) (ReplayFast.packedGroup 6 0x163c26894c5062903c62a6833102860da40788da51baa08646f5436990a621ec3f0898681e34afc07886e30dce1bbc35783691166245c4d9896d008e1414064913a86d30c7c1b44427839e16cc032c065039d0da631189aa855306f469b41f59a4a06f469c41499322169c4c14031801e0bc4018410384be028a074c4ab020501962a8931f153a1a0c2c785b6806303340ca8019001e03042a8854d03ea19742c7803100ca148c0a481b1263e0b9c5e282d907422a44288865b0af615dc2408b6d02ce18641548369000e109c1068f6b01d23e3a213d01701d23f021b4c085041a3d240748f1a8553050c1548007010a083474d42a982863b64755820d8b1229f20a4c00f018216ec9718a912475019600c81430292083403281b10f6e0144151cd13037a3442032c20d001e07d42c7854d006203040328a910aee050c2bd8c5319ba3f84288831507c20f2c50f83a10ac6033400d8551084e514c0e784350cb600ec240849f1b8e0aa400380851d360a8c74a42a982863b6475e82a31d5508360a4800f03ea163c2a68031018201945488577028615ec6298cdd1fc203345cd82c10a220c541f083cb143e18640b385630cba006c0ca8019055203a41b4842728a6073c01d849f1b8e083410082110dd62dc44bb44279242204c488849917e246543b7436983621edc02882c39a8606f469742a98182003c00c855105522e9432d82d900a2074a154c0c1001e144418a83a10032120432782eb036210d415480071f823dac2c08a7c8553021478d858302961b1c1b44149801e07d42c7854d006203040328a910aee050c2bd8c5319ba3f8400980cd0a220c541f080351736287c1d08563003600642a88149007621141d9849f1b8e06c4a29865b09020aa472b9289043208047d490d720810aa60a18ee71d663b14151c20121ad052600c80c1039e0bac14580b7270503a610c933f0291019600c8053039e12d40fa858f00ca2b0c6a781431a3a35040188563019a006c0ca8593161a360401a937f04324f9424f8d0b01e608ba032c1f50b1e003c0608513062a01942c983f480cb03040078513062a0d5c018c019028600c40f9818304be4352018c1f50576163c066800f0182050c26b852100620bfc31990f5099e0064007814300a6073c00a801100ca2b0c16180e8806307d415d80cd0032003c2a88015002201941518031170e037c93d42a38a42499c0fa858f09ae149406682bb0032005400880651586006c00780c10aa20db4151831509e6142432d947f018e027c2cd852b0d7a1bbc1548913115e00f4a1342a980a2050c21388c3055235ea2cdc0511026166c411452b8ede0f4c1ef89be85470db4066926703ea163c15d80150022019456183410032014400d800f0c6a0f2c04f82a30a561af43b788131b52166e40b815d084e230a2a9c8151b521bac7e9452ba1fe1bbc5548963138e109c94d4065801e03042898065062a0fa401a8527816e042a292c00f0182133a290c1f50b1e006400780c10a42148c98f84cf0b75148e02983bd156514860fa858f001e030434184cf0b6d139e5548677117e17e445044d783ea163c066801b0032050c508880f11c207a429081eb0b26135c469859f200e13148a6803b263e448498982d921ea139a290c8e107be07a400c88930c6a232401e805d0d7a43fc37785210c92191c46788dd09f6033ca134521a0c22aa4473451f9a5635ec0de8d3e89af07d42c788e1101e006444980cd0036003c06084d71192499c0e782ff0076014c3198c471522040a26bc8e1101e030401e84c50b4e2354267ca91002907d606680c109a20c540fa83eb27220fbc2e685d7099e0e048db44cf83ea033406084d1062a0fac0a193910b9a175c0c191b683eb13440fa80cc83ef15443298ad30ca903a65ea80c1002a2a4407441f58a9a0e542ca40cd803203042a880cd0b22164c26884cf03ea07dc18a873700a616ec54e931e83eb07dc0fa44c7801e11b426344d1801e15442848d90899f07dc26880cd0b26131c0fa8015028603342c98591001e15442a6826b0c3a07cc5438655035e060c17e807f0aed07d60668593018215440fa83ed0e4e133a268c0cd0b2607dc26380c10aa2004c00b83ed0c3a133e5438314898f003c060855107d22e1c6c8831483ef03342c8800f0a9a11bc238846d0aee050c3548013060e2252066c1430032003c0608551019a163c0fb8bef0e4e1cbc17e8307150e196432a84cf098e0fcc5d7831500ae11c42d790b90145133e2d89266898f154432a8659150e006402884c706da1cdc2d783c6898f006402880dd001e03040a184bd089e1a4c2e685cb062a060c23893cc819b050c00c800f086e154c2a8854d0b2a4a3415d85c12616014418081f3019a144428485130b76196c5618015051a0d0406f8011186613c419a84a5096b109c4578823007a244a252cd811aba47946ba40cd8a9a16542e0800f0182033418a82f188e211b400940cd828615442a9854d0b2a0aec985937303e60c34180928d0b820304066947f021a0bc2220c8a3103200f448642f18a7e0064028800f01820054548834f06ae0db42dd863305e2224c40788d5119e21bc01f80c926ed0bc62dd836d0032014400782f10c8e1a4c30682a30e7e388c22084a5084e1edc48944a58b760db425283870f22322a252c5a726ee)) (q (ReplayFast.packedGroup 6 0x91c1248ab90199061e474829f030e1ba406641e3806223a40ea81df03c62de44648921030252820d6c913277a0ea41d390cb1f0d061e474805702860a9414f8873019a08bc9b9829b01e64f32074c01911361414099800f018218d432289270a262a6432486510c0e109c492891d1246243c34b84cd079e11943a2407f803203c403293bd00621edc165807f01d222bc44b81d7030e224c0ae8f47074a3cea0c3c0310032225c25a800f0c6a07e45bc824719ba09ac13288bf107a033434c813708d20a7c39d917f21fe1abc27388c5153219242fa8c19118103a63db801901e212d40328031008e23d4074818716f2337424d854d11aa15e40ae83871eb1061e3db84b5028607e49b988d5019a05740a38ea081d300642a683f303fa17745bc8cdd030206b42be407f830e228a032c01900ae003c060854d028601940db807f01d212d407883f303fa2ebc21383150bba2c34235846f08e2127c2be8181271a0e640668201114624340c3c04712d503a600c80570062050c0748d15022634d4474819d190a2c3424f40e980ca006402b8031018203a40c3834511d2226c489890b0a0a080448483fb19fe032443980a308970ad4a4c43fb859a04cc14c814304fa33f467d8b8d023208d40cb921c868b0d1413e81bd19f90d1600c800f086e050c6a18d1319fe08641a285a926fe22bc498843306da033c1178a471a7a0dcc69b841307f50d1604281431a262fac17dc7a502ba1a8a0c3c143121a25ac2d48187037a350c84c8d12830f050c6ee40e98286061a03fc0650032015c018814300fe03a41a284cf08960bec0c3cd0b1a8234746c0827d0432081c477890d2122061c84f42fb898e0bec47a8913129a061410080851262057413288d4899f006402b80310a9a353c0898d01098e226c067891d0c8e165a225c06500fe03a400c80570062050c22584c705f623d448988af129a06141008cff1262032411582b510fd0bee55182fb117a27e4480895d124204cc28282cd049e0a640eb92e885f7050c2d388e91136248c485829903c604cc28282cd049e080417d92eb12121bdc423822f023202240648872898f25dc48685a712d5112e018854d0286342c6a08d1d1b0209f410c892b0b2e19a411543458aa22b0c3088d0b1a9e350469693051b0503a600c8057001e15440a1861919ba3f8432a8ac30cba342c6a78d411a3a360413e834480ff01940db8019001e03042a684b5084e112c03f8cdd08de3f8431982eb0af607e4149407f889603040078065036e006425a84270062126c2a6857701e203a403f80cd09570a6c051444b8062153422582b70b2d112e18380c1001e01940db8019096a109c07880310a9a0334225846f0c6615ec24dc0090145112e18383090a9a050c2bb818301d201fa213c46d07e20c520dbc00f0aa21424902407f80fe02663db81b71f4901fe0a1890d1b1208047614065803200c4007854d00ca026403f84270b32015c0a1844b00722ebc25a8021190a323c63f8c8318fa1d64644444b81820abc9c1828d021a0bfc01b8ab907e60c542359348884f01fc03280190062003c298851309a20ac414682ff22ce2b0c34080c10aa218441949383016e32b2194c05700722ebc25a8021093501fe032800f00fe144c268858d158501fe0328019001e03041b4814307da0fa41f58ac305ba01fc1468213002a0c24183818281330064007836d06e219441978ac307d62962032c019001e019404c8371065e0e1452c409980ca006402b800f0182127c04c84b507da0ca42688369862a0cbe23880a28653015c24f809902860cbc158828d05fe2ae419480cc865f001476f43298432001481640cd921224c4023889e8133050c1978d0a80cb026400c80570062003c2a680cd065216641b48039175e01921b4c54d0182166414682ff15720cc49c1810d006e0fcc92e846b085611344524345a12a08642c5872086531534018859c819b00c42a682b10b390266018801901320c2415882af098e033204cc00f08da09cc00c80570062030414682ff06022ae41a28099084e131c1f48b87065243bc2c68ba50856112c908849f06b62f541b4800d0969109e00c8031019a022c051436982864dfc68e90991b01026601880c10132025c0868369001600da1b4c3410032015c00784370aa200b45c3839b096a1024252434588da015c21b80c1021603341b983e9170e45f418a8ba509e20d140d684b4868b342c9bf8d71068a35d2066c057007246ec032c4b500423232018c019001e03042a880cd006200ac032846d07e20c54284851309a2196c06f82bb21da06b600580a281e322844a680471215019600c8065002e03c408186a880cb0334018802b005e01c407881ad00c6006400780c10aa211c433683150a22142428984d106da019432d80df0b1e0aec2dd90ed158603a4308903f1f4a3d647ef8d7b1d0a41542c481b7243d06b600780c119ba11bca5d8c4c81e3033401880710a9a006400780c10aa203c42bd85770012060423783150a12144c255865a81e3158c066803100c601c4017854d001e03042c784d1062a11bc2be8181084e0da4550800f019a00c403880c109a20c54238846b08de00ac1d585d1035a1154017801b003203c4255d23d0145127e7e98113122503c61d5830f1452381c0784369819a00c400780710182) (q (ReplayFast.packedGroup 6 0x6dc13dc0c105f60c5212cc019036e023400e8031001e0304341867f288e07841b4424983f2004a0f0c54d03c2175425741e1a88e435404ac1430b8e060a046c01d0062006400780c10aa2050c31a8095045e092403b81e104f608ac55c8295056a0adc32a867f1fc2028c238808d062a09644598893117e2284460846109a61794125829b25ee159c45e42598a9a09642cb829b8b5e16c41f5832884b304cc476895f119a251c43b895103be1a6412c82c709aa4e1a13dc09504920064a5341e182864dcc117801d0b3e0064007863509e61444284851309a206dc15083450b7a287c765829b05b2072c2c684db020f00ec0638107115626bc6ff8aa8812b00742cf80310032003c060863503c22a44161853309e6142428984d1036e0a841a285bd05b207c41b1858d05260a340e58095048e031c01d8107053e24ba083c10705e6046437a86f70eee200433d89c704f627da083c8af1172132c13d835f020e1dd2179c13305e60b5416689c7140627dc4b183cd0fd209842348868853f22ac47989af11a604cc14f82d515590b0e00781e108da0304018854d062a0fa49dc42398bd6108a0f0c01d03c2173c1618239003a006400780c106d20d1628885130b6d0b0e0f08301047a00720f0c01d001e03040f0847105860bf41508315047b0054143806b04790b0e00781e108e20074060834505261a0c1e283150a220b0a1e2c01d0d060bea1c3c5b906ff0f942de43458176078217dc01d006215342e6843b0b6d04f600c800f0a1204f2161ca55036d078611c81e0854b19fc88c42a189a20ac40db41f7857a07da11cca73001d01fe8818dc0803b08e403f830d05fe073400e826104be0c1c00791cd0492314c0188019086e03042a682a1054a16642ee857d06822a44213805706da06dc03a828d0f0a00e4079937d09e2088416180cd0f06245c459804713650b0e24f8143094a0a9c9b2933d106d0a9e49885ab12110a960e68019001e0304152805700ea005c5c4802d170e04f609e81b6854b03045488016854301fc00e826104be004211cc07f0dda007203fc00f003a473401880c100fe0c041228451013e112418a854d0bb60174078c2c30b3101fe00e800f018215440a182a505260b5c0db86550cb601fc0788239001e050c201809f271908e629f824308a503c618a88a508e24e3203fc2a50182154400e829305ae195432d81b705be0b04124800f18a600c400c854d028618d404f807f0cae043c06384b9096e08e42cc803707e6229403183c5093e03c43c18837122e26cc45988090542011c67b42a184361fca078c909019a03c211cc54d02862e1c2c6802d0aee02be0c1801480ff027c62980c10a9a0374057807f170e0a82057c23906fe2e8203fc54d0072027c060830f066a01fc18a846d002605c401d8455088e0d343258907109202bc36886ef0552226c153949c8553141c08d407f8a9a166401c805d07ca0fbc25a807e854b007400780190182154417e824508a2027c224844f062a0aa415882bd0cb6037425e82fb05490aa600e82fd048a003c22880c108920c54227809f0aa2194c32a8289097a0aa417dc3ed05870fa400942a9803a091400784510182112418a809f054b0db4548935c8493003c2a8814326e609749fd8a630456183415b865483c300640514197809a073a03fc143045e00842a68331192e32646518ca11926326c2c18a45213e23ac40a892d10ea24bc3d682a5032e0c7c1ec85f2803b0304007801d00fe1444018801906d215340f041e38f6e32040de8c8283c30f942cc41c39d6606ec7504187816e043a074c511077d01fe00c800f003a144406083e106d1019600386a4803b00c400c800f0182153400e81cf0de2014c16c81b706d201761f99494803b00c400c814300ae0194063807f01d2061c474889b1226242c4098133059a14141e981e102321bd437786b100ba007443980a303c6242414f82490e762e7c5ca8219171d061e03f8065277a00640188635038609cc02b81870359070e02b81ad0386031c06e80f103c6028a153c185112d03c64958931113e03c447541e3856a0a6a074c07f00ca4ef4063801900ae00c4007863501d2038c06e81b70902127c15381e303590a9e0608143121624341008909045e0ad4115826501122e220f1d37f0386078c15388c32102349a153d37f05f50a8e1548d5c83c72284476894d128e03c62828299030a4b0a074c01900ca01fc063828901d2091c66e81e3095603c20c3c18700ae044c9bf909883c709cc00c805700ca4ef403f937f0286078c68981ad20e5078e0748cdd00fe019400c80570062070c474889b1226242c0f189231b120a7c282869904d64bac42341c3822608640c340f18032015c01889091262227c49488eb128206b409982cd0a0a075c34c94270dea1bbc38e873b054e066c4a181c30c9216ac4a240e980fe0194063801900ae00c455c8b7903f207f407480f1030e06b410c893f126224a454a88ca835b050c1518d1c830f0b0c6c040f191d2226c489890b121223244908133059a1414124829f185e1bbc08c40e9828634540898d89121101fe03293bd0032015c24f801901e2019402b814300fe09cc10080dd019a08bc9b982b5053608ac0798265279901fe00c80f1096a0194018807f1136244c48682cd051206b40f1818701d2) (ReplayFast.packedGroup 6 0x10f21b4c00f098608c47278369094a25ca21ec70b001e08c4396869d12e5087e385800f0462087c21e8fc10a6f14dc4b984971c9917de385800f0462389c0a080848a6f003c34e443d843e1c2c007823106ea51c40a08425800e3c6a1bac0071c4d0da63858e4f05063db210fc3f7043e1c2c007823101821204260850d0a1e1424278840d06d2393c7b68fc10b0e0a0c4b5853712e10da6206821f0e16003c118858506ea27ac4b8869d0c724cec4f483690e163dc41418e5286eb10342a883750c1e33745448369001e08c43858377043e16142a685371ed63c6483f837306c616747e3819517090dde4b589c70c7227121b4c00f018219bc1b182fd0612073402b836886eb10342128375138e17f42fb894d1382098c14f43758e16161410f85371846309c842874906ea0ddc21e4537866e1d22212c5371e49087e10f870b001e08c406085510c62392c7da8f691e2e25ac0a084c10a1a1424299853112e23ecc1d183371f7225942db835b0ade28d43078536872f03042a6910d066a11b483a4291872e1c2c3be82830ede0a421cbc00f02860e5c753421f8e16003c118872f0e761dac10f872d084a25ca396c491092e3942212c72f0e761dac385800f046210940a086bf9e06123e003869c884b389c1a7c0071c99087e38585510a9a050c212813b08161cb41178775043e24ec498863f06be25144978513069e1afa10fc72d0e16003c118821f1eea050424747758e16003c11889731256125c3b7c21f1ca91dae385800f046215442a681431c9e3db41418973094a10946ec822f0ed63f5239dc72f0e16003c11880c10aa215340a184c30982143428484250276103411787690e76393c7b68dd917863f523b5c21f12551da60a1822f001e08c434e80b912551ceea38870b0b0a050c117800f046250ec14182911caa087c3d289450f3a29fa397c00f046203040a18ea7072e1cbc4b584c10a1225c419e8ebc8e5f1c2c00782310286385c75381411d7d1cb6385800f0462363c0a08dc48e4716f41b4471f8aa2282c22380ef81de0292385c00f1e4e001c7e646ed8fca427a374d0e722911b9ea198fb48dc7183c84186168db30fbc18a46d78bc231b425484088da70b7434846d18cba1652367c3e315190ee61d983b883831b3c0e081bf1e111b3e69381bd1a751b262cf8ee903824d62217c52f0a6210ba363c36d06de0ec422b46c3a91235d235fc4e51d011ace18a846f08ea1fb2358c04925311a8e20e84568d3b1a747b593ed1c7d1a76349866d05063f32349ce4d04fe39ca340c04b002519de1f4835a8cdb0a0413e8f928cc74ad472d465f866a2e1c886438f871e0e1452c8ba48727003c61e434f87260d3c8d946598e4647f232bc37305e519462f1864f862e003c862464b8636003c98346498d1e072c2de44578952115a323c38f070a0c52322cfbf0c6318c4141827f1c9518c687e8e3c8c5f524414946238c4e0604994461d80c64132306d0391b6502a623580a88be707b40c145eb83e646622f2d19b26020eec26f91cb2769176e9a884730629175604d80508ba3104c99991b88b8f104ca3445c18b9e16e22d4d06f0f9251222d3c007199d166e8dc87d11701162e0018007190d107e20f93c48afb44ac04b452b801e43e2292c413067514862ab8e3089cf124c86044db88e2296226bc3ed14b1135622c94ca89a300bc92744cf8a0a045a21ec4fd066e116421e44cd8aae2eca263c61b0f9d12e696780dd01c6138c8e443b987720c52257c0071c3112ae6bb80031ea512962528fdd092e3f3a252c493092a3f5a24fc0031af912762c385892005118e11d816d0d39118616d8050854711841518d2288c33e040dd81bf1e5d115e24e83148877146407743fb8ba615e21f9c511078104c609890fa83df07ac0f7939687b30b4c38f43c588c61b0a17bc13705ed0e1e22b87b8847f093411f429d853a1fda1b4c1d3093d0cb616a8a5e865313fc19642fb882e5012179c58525f5078620681e085530b541544259945e0962150c51914490a7e23a862e84f7142ca54425989be468a11cc47321dd07de30985130c21070e2378314836f16247a6419385ca0b7c051413d8a9a004c35481970b6615da083c24d04b6257a081c25d048903460038e12812b001c6a4408d84fa03440c940318a22144c2de401d8f6e050c0e1401991d6210c03e88f6801f00740078019006211bc9d64031811a00c413d408d803211440074019820600c40fb808d003a167c00c800f028618d409e8095036e0a8427985110a1213441a285bd03f60b640e585cb0b1a060c083828c83ef0bf40fb4095853e003a018c08d003a006433f8bb521aa003c00e867f011a2ed4289810300620064197809483c308e421185e51281025606083150b8e02542ea830903da07e42dd8a9107c21aa401b8186827b33749084103811a007400c81e1020619fc5da80a28207006404681e1020600740078019011a09640f0813d054211bc05193ad14dd0a860608315058e0a841c342c7876a1acc29141e184b2023400e8019001e030423881e10012148c09e8c630b720a8616c886c827b003c28882a114aa04f20f0c08d003a00c400c800f0182144c341867f03c20c52161c46b265d09660078259036e0a7e23684710032023400e82490146050c12f94c503050a6e0b88012836f)))) (q (q (ReplayFast.packedGroup 6 0x304a4684db071e14c4254850d0a1e1a7405585db0b7a0e2c56183a90b22109489a8a8f0c8a31ac2168399044229842d58916884b18c42d5853681970bb48d7835b002902be08880af06da0dc40658213870a0e3a065c00f046204444b580af06da0dc4065890d042625c4254850d0a1e25fc2de820f293a011c6b38d75087227fa1c7c00f0182154425f8a0b0629084e238838e819702bc1b8836d0222073c10985b701960fac26d4213801e03042a8850d097e282c32340cb815e0dc4a3c8212815f003c06085f7015e1304212850d0196084e2ed80aa819702bc060800f0982143411885f7293a25ac48685bd041e011c9ab40af801e08c42fb949d12d60444060814312e61b1c23880cb0a260c54267890d008e135c34586910c0e0bfc18086d906be25a410983ed07d202ba36cc1c11ae1135e0608471062a16ec6318286899f144ca4e896b001e073c2d8929505ce167c4bb8607183e18ac4bd870b1031032e088800f046225cc4b585f7293a14144bf84d705aa073c89085db0b3e251c14f88010dee032a14fc00f046225cc09d855121c217d411d85f91c5a25ec14f84088197507416a800f0462030415484cf007e032c40c887900160024907810a8d8f003c11885f7293a02ac36385db09ad1b1e363800f046225ac4b88551081625cc403833712ca04442fb80ab04c25274304897b0db2073ca0e800b17564c542cf881912ee1c2e467803f0fd51b663638111001e08c44b589710aa2102c4b98807066e259423d836b0506030448681bd0e1616ec34286d88d8f04442fb80ab04c2003c118949d0cca091417184d68bef003c11886db12e6044410f836b236225fc4b58551013a026c4b88617128e201c2fe86c70bee51f482846c79a1a0e9473c45f78282125481d421f8aa202742054111801e08c410f81110d8e1b5c2de85f712d65274486820f0db625cc7ab870b1f5a3e5c24b8e448e17003c11881bb1a1635c40a08d848db7003c060850f09811b5e0e7819317b917de363821f0bee16f41c546c7801e46c4340c0a5181e028a2fbc13b001e1a0404286c705023e746a28ed50bed044610f813b001e044405280a3084a303c2ed85bd09ae0e2c34086a305021b1e7208cff0f6e17da351c085001e392476a80cf12391a0609d800f04fa09fc73d8e391a1e06f42fbc3a712250e2e09d800f071609f413f8e8c8bb7073ca0e9121175616da26bc00f046225ac48685bd041e011c6858d711b0a05046a043298652251a212c00f01825292208c28119fd0e2e09d800f1c8a0a047d6436b801e0a4466c8e48852352140078e428507003c261813b046238b4042897304fa505210fc00f01820dc410f84bf271e44ca10fc37106da0304254821f062a2dd49cf421f86e212a438f4197915a253203dc07b10f104ee00780c1043e109409d81b1032e044c141836d0b7616f41f5850d062a1c7c25f42838276065c0898425043e003c060850b04f612fc38f86c6832f04ec0d88425043e003c0608551298612fc14183b91416065c21280c1001e04ec0d894c3097e087c1418551080e176c340819701490a0e0cb8551084a0304007813b0362530c25f8407043e08c41b68055052208e41f6896512d625c418a833717821da20cbc13b0362109410f800f0182142425f819706d60a0c02a844709ad0a0e10f8425032e0dac09d80c1001e142425f84030362050c08985bb0b7a0fac26d86d70d1e0bf417f822b0276109404b92e5061e0a0a00cc01903620614424838392da01f449542839b8a36dc0dd8cf0832f087c21280c1001e142425f813b0bee0db4a5c83b1022504ee0cb821f02760db41c78425032e03040078509088e12fa09dc00f04620a0c21281970182142425f840312da15442a6813b04f62a444b48965063e4a0478b4197801e08c4141890d084a087c0608551032e0e0c2858435097e283c18a4383801e08c4141897112d60cf41c18341043e0db41b9870b1c9a3dac36d87170e9e0c8c1c58fb287070a0c007823112d6087c1b689710d4625fc27f8695084a065c486870b0aa215344b28459066e0f3c6118e4d1ed61b6c38b874f216a0e0c886840712da3ecca3d8fc30822527416a804522d90e0e1b9840d08ea47dc1938fc31f660e0c22b46a3884a065c00782310506243410f80c10aa214349ca84bf06da101c23a8646832f003c118828312e22434212821f018215442a6897b032e14349ca936d0b6212fc1b6896b12ee101c11c89650aee0cdc2b28fc4832f003c118828312e22434212821f018215443078a350e5a142c21a84bf062a101c351879514163ef44b2819728ea3f2a396c97112d60cf47e546bf8c1e1992318c9eb066e26620cbc54d0aee16cc0cb80128bef111c18a43759222245c18f890e8507003c385869d0bee0a0c1ba45db87c6176a2fbc00f0d7d0a460078425018212fc2a88407043e0dac11c8647001e1a740a18bc1045e0a443a945379226246c19b890e894b11f40514425884a087c1b4870b001e08c41ba84a512e60a0ca3844a5892a1e4a212c21f06d21c2c00782311c9a1a747e1849512e50da62a88ba90815087e385800f0462087c1b484250a6e10f600780c10a161302212cfc106d3109410f80c10aa2003c1b48c410a22130421e4369801e130c1b4843d800e17da10fc00f043e130c1b485f7000e) (ReplayFast.packedGroup 6 0x1943b441e3803e004a08bc0cf003e02bc06081cf224210d40c983b7025e0c5405280a308920912067c01f015e033c1f9811188760292067c01f26be02ba00fc0af019e14648d89299003e0f040e983e50b71007e06791b10aa202bc28c809d0136185c94c801f0182044408b8735001e1e8c1d88481000638cc71c810d1c6e1edc3394111803e078a067c01f019e04440f1c0850283001c71f40cf819e02bc00780c10aa2073c9ca8435076e0c54238847d0d7d0446067801f015e045c08880030219044600782310182243422081bb0f6e0f9c7198201076e0da44b983151c5e11c423b8110822f007c057813b001e08c40608d0f19fa09fc48681bd1a160edc1d88201062a0da44b9847108ee341c088c97107f225b2067c01f015e003c11880c10aa210f40678117293a25cc486813309f60b440a081e31a0a343c08c8cfd171a124424486ef037a35e40888c4107822a4468183cb07ce0f944b28743103225dc1a391ac83c70504067800f0462045c48680af088206ec1f3828302220f020a0c00f046202bc21e811712e6033c00f8cff06d6110408883e70781045e00f810d287a003c00f8410819f007c00780cf0d3a001c086c13b001e5054042410980364a32067c00f046202bc21e8973293a06c400f83a1019e25a41f083c102220a0c1b585412835033e0078231015e4e544bf82d50266073c2d98977087a25cc26583d70212033c40c4109801e4e544bf81cf0b3e4484a0e83e7001610141e08965128e144426a8970819f003c11881cf015e16cc4bb939512fe0b542cf801f03d2003c11880af087a25cc27d81170dea4534803401f815e04ec0078231018215442a6801f04fa0424067843d078225cc1f383e307c2259419889690282087443c810d08825074085808b081230344b6410d801e08c400f813b04fa033c057843d12e604241e083e707ca25dc1f1854d07c20cc44b4814103c6167ca4e84fb043a21e4265881903d21a6c09c83cb0182154418e88ef0572042c086808b003610244b6916f1cba103c6bc41e39032003c0e7890d08820a8c36c8379092e13bc6994141815e042406783c107ca46c494c85b903a5033e084813b003e09f4057800f046203042a8854d019e0fdc5058369062a09ec1f283e3086a0ec4198896912ee259448682a3063e25b4201897108b2078c8d881410b4a25fa0f1c13b003e09f40078231015e03040848551019e282c18a83e312ca0da413d8969076215341988435121a0a8c18f896d080625c422c83e512ee0f9c40c949d088214040f18bdb0ac6311c1bd87bc83c725944bb854d12f615dc2b2851e819f042409d801f04fa02bc0078231018212fc0f18973062a1154238847708fa25c44b6897b07f20f1c2cf8141043a21e422580cf0bd212aa0a0c13b003e09f400782312362026c194897e821304ec00f827d015e003c11880c10a6214442858519022225c44b9821d10f205041db836f039e243410983f912da022c216838d0211084e36486c28283003c118813b04fa02bc285897302220a0c1098141092a505a109c0af02220a0c0078231027609f42858973000635cc2498d78803f04ec057800f0462021400f8213087a0a444b9828100063512109c01f027602bc06081e30402084c1408735001e35140578519076e073c1c587b70d46226a109c0af003e078c1008085001e08c4060897304260c541db81cf121a088424a8ed51f5908863648f9e8427007c007823108e211dc4b8896d07f234f40028f888403142c1c741e3801e030429984bf0f45007e057813b001e08c406085510286282c088831507ca084c24084c1086a0ec41108977121a007c0f1801d1a25078e10c82011f5215fc2d28642803f02bc1d8843507c20f9c0078231018220644b4892b121a112c43c848d003e078c6654221810a087e007848e842702bc06085511416044418a800f04621e8c204821f043a088410980cf237a1cda067c92b113e033c49d42218276003c118814328223ae4756849712e5084e2a884090276003c118821704320804140897310f2125c0458dca8403003c7d841118aa2434a057c13b001e03040a18111015e084c100839906a2504413e82810442130c36d84f1115e032443f844b011624c410b8dd286a30e641008213001e10941a884c306d626ea1a8c00f1c92050c70a813b0462154427884a9126246f41bb844d06a112a610c8e46884b02bc0078411827609fc68780031c710e66057800f0d3a084c09d8399082209fc68783a51cf5104667f83a51c810e66007827d05023e741d28d448403084c057813b001e08041cc827d05023e746a283a50cd90e66100800f042602bc09d841104fe343c1cc8e7a8823084c057800f19fe39041ccc3a50d390806060800f04261304057813b13760884100828306d609fca1642018182003c10984c1044226ec0578111027615440a184090816282c18a820110be39246878e390376244c0e79121073236e42db867d1d1205b446a43998182003c10984c10aa2102c22792948403003c31f863d138e271460791bd179e080449842219376084c0578111027609f4067836b043e22ba109c11106da0dc4109822106e202bc09d800f095214342878509138e22bc4db869d0156176c2de891307161b243db8439186a10446a2422186e20db40578111001e)) (q (ReplayFast.packedGroup 6 0x233c3fe880305da07ec35791d912f6188430f8563042a060c132892a8223003c118807b259e25fc02f81090b7a007c1dd843d12e613e4486804b1032076c36590770b3e00ec06083d9050617e4359897a8213003c118807b003e013c4b5804910320f4c01d81090d6a452c5c9885119ba233c4bd81e522f10426007823100f6007c027896b259e25fc02f859f007603044a3810902220c546028965022e25c420d8b0b02a5045e007823100f64b3c4bf82cf013a045c4284111801e08c403d92cf12fe0b3c00f804f12d6012440c83d30272140c02f85b70d2a167c01d83ef07d625941b689690db625cc26587e909aa119c4b8809d109d042603d812b003d01ee007823100f625fc08492950a261992084c00f046201ec4bf949d00be007c060890d00ae014442283bb077a16bc546843d230e25dc22a897303ba13ec0078231128e2434168805f0b3e007c01d813b02361bcc37a86d50e3a071411a815d119e0024059885080f7003c118949d00be167c00f803b018219c428382d500f60aa437a86f70e3a200433d8109121a015c42285b907760ef421e831512e618dc4be858f11de075c0e2811112e2029423e8a348223030402f801f077a0c540078231077610f44b9844726e104260078231293a007c01d807b0212251c15486f30daa0b7c3328245013e3374428897b08d242ca084c00f0462527416a85070ce2017c2cf801f007603042fe85f9055225c44bd86f708de337440081110a460b1c02683150a120dc414f407b801e08c4a4e82d50a0e017c2cf801f0076508202fc01f00f6017c08480af0155042600782310212066c345897f00f625c40f18a350bfa33748a5894683c70424007819b0d1601ec02f823112d625c400f812903c60cf481741e392fe083c2d1822312ed066e00f812b00f6017c0cd80aa8213017c03d801f0aa204240cd86170a361a2437880568337007c09580ae821317d402f807b003e154408486170c1e02bc04d819b0d622904008419b801e08c400f805f021225fc03d897112d613f401d80c1121a015410782d321c21ffc3bb815312ca0fc423c83148213003c348936d14d9017e03d801f001e03042a8805f02124fac30b93950a2e444c1748845094a0c52084c05f00f6443c007823100f625c402f8947042625fc2fe84ff0d2a08440cd801f0076030473b896508b208741dc8315087a078c1e583e707ca0f844b9890d103225dc4b48109027207a4265916e843b01ec23e80a68427145c3454211801e0b04167911312fd066e007823100be25ec0cd884f00f625c44a385fb049e116c00f813b018202ac027804b121a206409c821103c6076c10083b90e6624aa0f1c07b001e08c42a8843d18820a0c0f189728423050c7528efd037a3ada100c69904320844896419b80f6519a02fc01f0336012c170809b00be511c008405f801e08c403d89710336026c428845d003e013c48682e1222625fc16984ff009620640ed8519007603042a885f527d639dc4b283dd00be1af417b90ff0f0219e421f83f7090a12fc4b9419b801e08c403d801f018215440cd920b27d6029423e83b9087a31040f3c28326e225ca0cdc00f046201ec4b8949d0a02007c01d855105820bf417f82e305be046c4bf890d108a1bbc37b880103360294100840b12e602f400f800f01820ee4141836b100e078c0de8439153e39f424b9036833725fc34a89710a0204cc00780c10aa2050c2fa93eb21c216944bb82ed119e08ac33781d91256381ca4d40af80ae0b7c378407b815e142429880c1174a01ec226828280f7003c11880af0a2625fc00f803b0a2a527415486f71002144403d890d0de20b7c4a382fd05aa14244b984f30276030411d86790c6e19bc4be40af803e0304057831500d6003c118819b00f6243400f80c100a614b404e8b88833703040578315001e08c403d890d26da25fc00f803b07ce0f941f08313103225dca4e810923261af437782a8821315340a18108815f003c118807b121a4db44bf847110a202bc4a382cf022d02be007823100f6243416f80a103361bc203dc01f0076003c11880c1036202bc60780a112fe015c4228051293a0444288845508e211ac237885112da25ec12d819b05fa111c15483bf097e1bcc1b786d5182201ec8a2419b88e214440608449288e2e22057c1b1003e003c11880af109e11c404e81118182015c4228511062902be0078231128e0b2c0d8801f027603042a88143015a04dc12680a3195a04a4a12897f0d2a045c18a80af0222130411d815d12e6233c27c81e3089e18441b58e1b037a06cc870880323b20a540cd85eb11dd078e00781e3177a06f482c84971d15078e7cd81bd2085045e09d800f0462030422a8449088e11ac237846d097e0e5c4bd896512e617e411f81e3022e398c80784952009078e7389035092a408a08bc24d0686079a088c00f046225fc0d8801f018202bc26089731eae083c2d2896b07ca25da057d4b907660fb402a406587b61594389401f803e02bc088801f015e14440608b89015e144400f8065014604bc18082ff01822a440a1818300260f9c18a846f019f51dc1e34065815e0304548801f26ba02bc28880c11522045c00f83150e3e1124032825f002d019606780af0a22030400784bf06de0c54235854d15225134118824505fa078c2688c110586) (q (ReplayFast.packedGroup 6 0x3c2a8847b08e61e546028e83014a047c09d807d04be511c00685f50c1e20ac2e182550042279c43289d7038a096406d80d7006a286c03d888d02a202c44a04021803e0304548847b1d0601f438d8473014a301412f800d023e511c2fa800f0aa2183c2e1825502761e540a181d50232096406d803506b2060c0f9873100f6008449a830f0fbd0756551847308f6007c06a80d706de4b7403d89d312da245c42c88f703ba0b148c0407b8f2a11cc23d8455001e03040a1835906a6060c18487310cde09e40f0801900f5071655189e713ae27e44f8883307be0e1a03ec47b180a11cc0a1807d04ba012c11541b9801e066e155828e80fb03045488c05003e11ec74180a5023e04ec3ca8473018e003c2a8809700fa017c06a828f14de0ab430785c306a61eec3d8413b801e15449ca91210c1e091203ec4730aa2007c0608a9108f6029408f8c0504663a0c007807d0b86183c8a583070cde046e08d813b02e7078421185e713ad04ee2a8860f012e054c0b981370276290c48d41738aa2183c04b8971146a213c1c18e0e82a7050c6e88f75042e3ad209dc18502763c8c0dd8d508277003c0a1827f1e02479c7084137801e3fa482d827f1f5d046e49c892b126a242444889451286078416284d3053901f62a6847308f6025c00f80c115223a0c3ca8455154615e403e83530f76242449a81431302499413c816d0f8501f646788d711c2210446488cb03ba04dc12982c5052e01f495d411987c6007c00780c1028603841b080df00be0c2428c818306b20c5208bc37d063e0d2a088c3e70701043600f850b0a32038a00cc0191092245c03e89088213001c05c407b90921fe44ee890280bf003c17f8307051d0136007854d0b6e15dc312868e80970ad41d54049854e251200fc049043e007a024c01f0276021413e810c803f007c00780c10aa2017c03d804b009a1a1434380490d960c54224870f107d012603d805f009a1a1c342800f0462012c4a3859f003e00ec09d80c10aa216d42d881c712ee1a6c084883f19ba0a4c14a81110e1e045c0248315103204e408c811b119e092c3a0823702a615a44b283e906da1b6c205828282a7003c118805f003e01342d889770222012440c803b0b3e46b208dc1430306158c8d64119801e08c400f81110092206402f804d0b6225dc2cf87fa8223003c118805f009a16d44b5810912e213f403d86850aa2012c343883f128e167c00f803b01825274166811b0dea1ddc0a9896508f252fc18a4109801e08c402f804d0b6a25ac2d8897707a21a6c03d86850096251c2fa859f003e00ec060860712f6093c084949d00a604cc28282cd084e259499184650fa61f743b986ef0f3e0eb408c835d091613044b94109801e08c403d804d00be16d434280c102e612fc9c781e6809b003c118804b128e01ec2fa805f0b3e007c2a8897f0c2e184434a8109059e337448681c703920a4c14a804d00920274027881910a225ac2db90e305da233c415824d100607948ec404d801e08c44bf8109121a012c2a8807b0c22185c2378947059e17d402f859f003e00ec060949d0a46141c02690e112d6200437b929a809701ec2fa805f0b3e007c01d800f0462012c177811112f6066c60780a112fe52742839420822301ec00782310c1204444bf419b809601ec02f800f0462154430c860f03364e542d7890d03ba25da0cdc00f046225ac03d805f0aa21864307868512e2116c02585f50b3e007c01d80c1048201944b2819b022e0294a5f847b0629066e0ea8143121a16ec0ec88cf0ae6060a08bc05f003e003c11885b1009225dc0f48818809701ec2fa805f0b3e003c1188143022e25fc607860912e225ec0cd809b10a2090402585b50b6225ac4bb83d10e26158c2b385f3119d012e12d81370d32116c03d805f0d0e1a142fa859f003e00ec0078231018224343658315009625ac37d84fd05260a5403289650f2a11cc25f85e512da25cc14183f906d610fc0dc91d90f19019627e833702a61e2c221404b826e1a6403d85f500be167c00f800f04620eec2d7804b087a25dc40c897307be01941c3896508e625b20cdc00f046201ec08b897f0c1225ec607897108b6007c02f8685018202940cd86cb0e69066e03d85f500be167c00f800f046216d42d8896b00a625dc00483d1119e42f42b38710822f01ec2fa805f0b3e007c01d800f0462154433881110c1e0284a4e8507022d044602f801f001e08c403d85f50b3e00ec305897109fe0444095949d022f0b54a1041118ce2017c00f800f01821544088840b080e130423a83b906da115c1f585b68223007c02f800f0462030425f897326022882084c67100f617d402f859f003e003c11880c103620b4c36585bd0b720eec1de843d062a25cc27c90e10ffa1abc0848e7705da1d1a084c00f0462017c00f83bb087a25cc06083bd062a01ec2fa85510a9a25ec3078a9108e21684222896510a23974403834325fd01ee02f801f0276003c11880c10aa2050c03d92cf12fe042448690770d9616f416983150776012c22a843d103225cc09c81db0222251c050914b12e231041238cdd04ba386c4bd8a35040224aa088c00f046201ec967897f00be04242de801f077610f44b984f9121a012c40c81db0272030483b86cb062a115416985b90d2a167c09d8143022208ec11a815d21c2) (ReplayFast.packedGroup 6 0x474053831508d61124967822f0dae05cc2de808101ae03541b8872327e203ac09b8111010a3d9c76a90568103050c1178173061e440c6de407f82860ae401588948033007c007801901be038c15780808033016c0268021003e003c060854d028602942848ba10cbe043418a822f02e6028c03f830f01b2112422384bb06da4b7400c82df288e005a00cc143045e04ec00c8152810b02140a1822f047609fc0a98928810b021413f8f2281d70e0c427405b803e050c02d80eb01ae041c04b9353271904362849248820f007c02d80eb01ae2e8405240eb81d6007c02d80f5001e03040a180e3020e4b3c28d82e9062a11241858293271a11cc124801f01d6038c0078107259e146c06083150892050c18584872719041e00f80eb01c6043402d80f30242473c08381bb02a20c349e6410781820c5400f805b01e6029c602829a81d7007c02d80f5001e0354040c28f05ae028a02dc01f001e03040488081062a039c0dc8cab024e016a073d48b003d0206049809102860b0c04093fb245d02062398531001e1544307943f05c6097409a86908097050c0258228809b030400780eb01ce007c026811901c1013602680eb0102041c00780c1022612ea026c04d01d6020408380c1062a003c34885510f2a282c3378307026b51dc354411381d604f400f811d02260c24007802106da03ac04081070d22072c2c685ba8227003c060866e820f146c2868134810303ac073804d0042007c060855102e2061c30881c5010214541cb831508da11c408e86d7020e044c6af80051ff1044e2a8804d030e18440108081018205c428a831508e2007c07581c508da047436b85bd01ce041c08981390006360a09cc551009a061c308808102e214540e2802101820c54236801f01d611c408e86d701ce041c0898ac30b1a0dd40de8bbc82273cfc0028d30820f00842de800f0222044c08381390476021413f8f630f6e34ca083c021001e03044a6884d12be258c4a88949079e041c34c8503078a046443b4081830e05c400f80c1024202020e2c18702e2007c06081c5024252cc053418782e203ac02681870375071628a88a48377154412280a10c1d061e00780c1060e19ba0b8c0eb027b039c00f800f0182046406e413992f617e44bf40e7801e039a09ac01f001e037c07182bd051d045e16b8cac8223249c49185f91215043608f801e81d7030400782fd0cdd036e5619356803b0084066801d042e36246e781bb1b7d007600781431dce007476f8eff1de228b475940cf804212c400f407d8042007c03dc12500a5016e28480a4809b050c50f8cdd0042007c00780c10aa2153433782fd06120af415882bb01ba0384287831508f211bc23e8475142e101c886830f09760db4586858d069a1aa402686250d1a0734561813b1016382a010c0cf00fa036c03d805b00423374060831508de03dc05240cf80f603aa03ec07b00b60084060807d0a2211bc9ae831480fb01ec02d802119ba007c06080a5014e048406b914b00fa1e8c3d0831480fb008466e807b00b6007c05280a7229618240908e830782074c1f2813480f700840608a9100f639da02dc02108fa007c00780c10a9a0434288809d062a0f941f083e700b600d406e87370b320ac403e405b8182008423e810d0a220c541f083e50a9a016c15c859880b7008466e87150182061c2a680c1004211f40868511062a0f941f08599032a033c00f809d027a038c24083e70796027c6218cdd0742050c00d81a5002a060c2b1805b103a209c4188821102a1bac22f8111063e045c0d8820d1ed1016e007813900b64e540b881e90b9201868ca806082e3274c4fe8991117a26a434a85070c05016e02d8111117a00f4490413d8182008423e810d0a220c541f2809d003e003c15780d9051e2e9461082dd0b7221140e9410d804211f406080eb062a01ee086807b055e036a075c0eb001e030439b8119857a19ba088c4990b921f04362877100c2207441387bf104103ae1f3801507c20f942a68143006a1cdc2cc82bb0a85036e00f81210a16037a067c3e107ca003c2a687b480f7007c007812107120432010c111023201ec22a85310a7e008400f80c7001e030400b80cf060e097c13280a3014e047423581710e36006c1c892fd0cde035c07540cf80f6008400b80db023207f4298853f003e050c0c1813d023a033a0b9c1e102e624d20a8c5510142183c5c9413d8232008400b8143027a01ec00f80c10a9a02940518c4308d61124223944714de0bf406e8a37012e043c01586a5021204ee49a892b121223ac0c28278823300840098111817a01ea076ce6501c5036e01080db284601ea06dc54d004215dc03d85310a7e007c00780bd00261aa4663825f0146029c08e8449078e4b3c2dc407b8042007c060807b02420c541f38013002a09ac2a680210182007c03d8121062a0f942bb83e707c200540a181830a9a03b203dc021018201ec02f810d062a0f9c088801480f7008400f80c10a9a01ec08680dd062a0f941f38577002a0084060814303061aa418484a3030d01ee010800f018215340a1807b0a220c541f283e70aee00540c180b186020c24147407d8e4e0c04147407b801e03042a880ab05ae29bc147860f05621cdc5464021803e03042a88a9107c6008454683150c1e048460e810c80430304548801f018e))))) (q (q (q (ReplayFast.packedGroup 6 0x1340e784b500af036c00e80190a66007c00780c10d161a44369824301c602ac22784ba809b008400f800f0b6e16eca0e82e7051e4c7c07180dd006e4aca024c02106da00641fa806b001201242db85bb05ce08f2024c54d0af6008402b82a3009226fc4c188d50ad2026428f404980ae15342bd804d00b623444498343008e012202dc1cf0042016c4538149008e34b40b6806680b70d0c2b48049008e22f202bc1cf0a9a15ec01089131242243c4648569009b35bc026903f074a409a026c3a9074e404a025c0190286012a024c1f51acd0076010809d003e047c04d811d0032154405d801d0c2e01240e58065009a15ac302830506ae2b0c02b80031ace353c11d819680af34b40028f3a809b008400c8143017e2b0c025c2870bae19f2024c5510c2e006401082f90b6e073c56180490c0a15ac05f4049803201cc0bf8b1e803b008400c8533001e15442a6883f0d220c142dd81cb263e07b433a823c8033007c060801900b6007405580bd073d0076010807500ae176c2de801904c2016c026801f0182050c05b80bd01360c5428e80cf095a1c8c03e82fd06020b5c121822901ba043c00e8ac300921774a1c842d207220dc0b9880927e225ac10b804a803b006404d801f00fa0b5c06e8261016e050c17e82290042015c03a85db00b6030405e8315019e1c8c28e84ad0b7a02cc25a807f0012007203ec02100ae01d42ed805b0182006405e8315019e1c8c00f809b0a3a12b405b85bd04c215440a182450c1e021406e80af0162032c371922900fa04ec0458837096a14dc00487b70039032e0a18bf88167015c01080750bb616f49ab40b1815e006404d801f010a037402d855100ea0984122860f00ae02f405b804d0a9a4b7460b833501961652057c0190136007c02d80750042030405e83150a3a12b405b842e810b00641308245001e02c4531828f055a016c2a880750c1e008402b85db0182006405e8315019e1c8c00f809b0a3a12b405b85bd02861b8c03e80850012022c066801d106e1edc29b408b8182006405e8315019e02dc010807500ae176c2de805b00ce4d943a980491acd0216026854d235e165a03ec04d140901d600c8261003e030405e809b062a143407180df01621512032c021003e003c090811f0c91016e02d80c1003211c418a845100c9016e02d80c1003211c418a85090a2a007c07180df055e022c087844d178e4e62032c0570042030400c8471062a144c2848515001e007c0718c210b7a033c03a84b500ce02c402f80df0a8a31d4032407581820064238831500ae142428a801f01c6037c058804d0a9a01d403f802d0b39016e060801908e20c542848515001e007c0718c210042016c00584b480b7015c060801908e20c5401085130a121454007801f01c630842de80cf00ce113402d80df016e0cac032c01f0182006423883150a2a1424071805f01be0abc38a80210a26003c61085bd00ae013481c936502e601246c0405b8182006423894ba80af0064010801f001e030402d8471062a145428480571842038a02dc0190182016c23d8315001601f202dc019009a008400f80c10166016c66e847d062a13cc073812500fa038c02b80090a1a1994010805700fe00ec2a885f50c2e02bc202859f052a0ad4042869701ae036403288a71332259431c832c80b702cc00c801f0182154402d860f01aa473a02dc021003e03ac02d812300ad016e07582df00b503ae00c805b04c2452c90540b38166008400c801f001e03042a8811d23961994610860f01ab143439a40b38162017c01d8019009a008400f80c7001e030423e831509e602cc09282ed00ae0b6437885b11d960a3c2cf8295055a016c53785f5010a1a5c06b80d900ca24b4453899911a2035447840d98042007c06389c7115e24c446a80d511e9035e00f80c7116e27ac49c88fb11b60356099811505aa09440ef921c810b00844e2899713d2019622c806480b7474400f40198032337404280b1003e030402d846f01020c5428a80df0a8a32b202dc05b010a0b6c052405b810a006466e805b05da01342a68b830b2d02c600780b080b7016c00b40b38042007c007812500a6015c16c8c210de2143462c405b803211e466e8633003215bc0608479062a0214007805b009a15341568596810b007c04280e3003233740608121062a11e423780f6810b006466e80c1010202142878257062902160608019014a020628481c280cf00840a18d1d035a346468b83a31225016e08b828e8097003c0a18ec71e0209fc75a401980ce013402d8081010a090402581730182007c00c8121062a028423f8551001e0b843078691023a00840a18359016603542dd867d00222ebc0fe829301f20c3c6de86ad02da36ba06acc1f262a0042059c49f1eb5019e00c801f0242030418a805b028611cc1178081003e006408e82e100ce307c00940678042020400c80a10aa2003c170801f0242021430786910b76005c01080810032028402d804d00ce021412085f50182007c090831508aa047417080c702864c440fd867d0026158c03a801b01f2035405c825319a602cc03c86e51b190356010875312622504496825b079e0d22042c0c1003e006409083150102028408e8233009a008400792cf1726452c36b805f04ba121c08d40818032016c0268021003e003c06081430242) (ReplayFast.packedGroup 6 0x22a0a0c0210282039e030800702e205a4010805b02e6061c07387591fed039e2c4827d0926039c85390310b964b0454192e2830f09f4249818720c63fd20c3c0e720c640b20b9c17102d2008402d81731ef6124c7c782190826430c2ab85cb16ae0dcc36841739ef6124c7c68581219a3e3a0b8c00700423fbc010805b02d205ac13e856302e250242e59017082642542ae87290cba1d3c8644171a0c640520b5c0211f0d05a6003806100423f040a185890042016c2498fb3219a3f220b0d0c106e6058202ecbbf00ba13320b0c0630002317c62e803509d227420a9c3792185050e0038f6a812b001c7e04085800e2f64010808500b6025400193550b12054c0af81490416050c67941498f5e05245f5415f842e1db40b08bea82a7321c0a8c19d0b121ebc5f686ab02be2a020a7c7030e524f6a0a4c70502c205320a1c0b7298105061c9901081a3085c20a813f0e061ca49dd814f02d605a4068413f8e9e42d4193832507fa04fc1ff40d1840a081c11b80d0827f13d4265845907aa0eba09ec41527ed04ee0039402827341f41b240958006025209bc3e1078104d61d1813e810b02cc04241338cfe0dfc97141279516319a090c43718d5046e1f283c08233039483892d0810b001c04240d781ae319a07bc2332461021608380f7000604642498d390b12021408d8d56810b0e6c042411b8b1243346b441198042500a089c69f202d03de030811301ed045e04894ad012d045620a84131bf5044e01080030b1635846b183790926430c6b44111800e3e22087c0071f85030e1ac80c30eb903c62ef80f0821b2e147bd41078006358a07bc0031aad033e20680ce81ab105406040d185322872066c659250a501205fc5cb0b2d01ce2c08072815f03fc0194099892216142a39081216a01fe19e8c1480e70e8c3ab833b07f2420202ec19503622a0202dc05700e601fc02d805d1c7212442c282f306e602165b3916080bb016c039807f00ba38bc05780f680b7015c039807f1c72161402e8e2900b602147178e291c7238ac02b858526824cea02dc0731c52015c03f8e390b0a016c042c491219a38d202dc0731c5e01742f0831b00e6148402d407f80ba177c327808500e6384c03f805d0bbe38a471a8e2b27921d443a6872b0efe1eb499b8e26810b01cc02e8e2f013201cc709807f00ba38a402b8e351c4a162471382190f4a4d049b1407f80e638c402e85df00fe193c714407f80ae01fc71a84131c56033419d407f872638ba039c0d5010a015c03980d1017e041c0b687a521360d3c9a2807e820f387c7438e891ca608642c2849117d6427c56482330efe365ca5a840080e701cc04c805c81a3034470c40d594b60214039805d01aa03de2f08c3b089e108420e840b01d6130206ac05d010a0352075c50d0dc5021607b807300ba015c04c8084815f178407540998bbe193a039c07314b901d685a8233296a3052039c07300ea02bc02b84910b0a0262073c219082642da04cd0cd00fd01d6039805d01ce03dc02b809900e903de02e8557001e296a073ce1d22ca003a039ca5d00ba01cc07384ae801f003c51c40f1801e43ca075c00f0ab1039e02b80e70b120502073c5df0a8e1ebc84f90b50e561eb40038e4d266e39ba06dd08b25490366a5e915c81af18642f6407394b6017403980d5895e003c2ef80d5089e152206ac05724b2160403a40cfa11a0cd2066c5891c4902c61799213267102160579339081a48a202ec06100b901f600783172189017e73f923928ed0176042807d00ba02c402b805f1c72032c715405f80ba02c402b80af0b0a1244a25909f0e561dfc96580cb1b263934844805f24d1032e2c284390f5502c6058807c81830de48a940bf8b0a02ba058c05d016238bc059c00f24ed02c602b8099095e1ebc39581410162001c3498e6f04063932058c23b069d02be0038e72813316142c48e4881170de4842928b22a5021652e8e2880ff001c737405d80ba01f673880071c6d019e05b875c80bb015c0338e131c5238ac03e8e310686017471785c71c6901767158e291c620d0c2f18e271c6a086402e8167083e16a46c5407d9c260e4c71784391c4e1d5c71984391c6a08642e385d106821864a3b406780fa01fc2578a5d0aae001c7378e4d0826019a03fc07300fb12bc0038e6b1cde118c72640758f5e1c140038e6b1cde42ac7264073801e30f452d4067847608649a590c70e421974538405f881a017a032c12900a1018600791c28003003c000405f8416497202ed2710dfa053202dc00f0aa9015e9eb8e66809b09fc910404b844a1d9a024c6e308f22622010c00f2161007e10b92c8803b11dc239801280331894a2a400f8032007417a800f00321534038805d00320fb42a68270801f012c007801d0032008400f91d7039e2b0c02693b10026008400c83e906da0d041e581431bc6012439c81f303060c1c02f825f035e1cfc2a9801b03d201842e2404d803a00642a680f0809300640a182ff06024ec40c1400f803214cc007869105d20122025c01d0032008400f85b70b760b9c024811d039607b46f14049803a003c340401d8032008400e804907d20fac1f68015009616dc2dd82e70c55012e00c8049070a006402483ed003a008402981cf096a0fac02b404980321534142801d0176012c010836d016e006402494bf0016)) (q (ReplayFast.packedGroup 6 0x4e1406c4049824e012206bd09f230a1eb48b8843701ad033611d80cc83fb00140fe424ba8be33c2124c58527b106462c38190847b4e4ca40853c846f104c7e44223882a407a110c4812119087e1008ede843b034c76c40fd894e2de407e41258cd2289a08ac115024a379a0f3c1e71f81064613f91d2829f053c0c88f6c83eb4e840fa421ba78242ea10bc0611ef5085621c83028427137c25d421189020812107c063002108262af8b8b0b310816071854501bd08062cf82008407018476642018166034c03082010b02369c76d8ecd082a3af47558e9900061d6c83190891a2e04fc70c42019db63b347558ed90b06369c20a92cd21121d3c99a41f9892e07e20fec0031d3107e61b386e1217507d628584ba83df509430841e789222c24909908883cb02f42248e82826b29e419340d38166034c7788eb303ca16240308ed3026a0cea0f2c0d300423b9a09ac4131df5034e9ea80d300c207bc2c081f481ef160429a40d383de16041d1835d03ca016c09a84930ec61b74a37827d227e0f2407b80d283cb01840f793b303ce079405b8581000e3a0c21b906b1d45079e03081ef2766160400381e683eb3aa42f7833a83df001c0108e9a83cf517c6cf41e5800e48fa0f1c4130181078625d84e301b9077e92880dc83bb2fac747874883ab065484891ea838b0de417941c384fe423a0ddc23318e906e68f78206836f429c140903c835f137c27193f2834b2d940b18c38832f0c340e640fd81fa03820c3c587036d06160c28217030d06462c485871fad062e10b8dba830f086c75141859b3e08646e04173844a447a0b4c5890b0a3e120b2d49702b505862c485851e29053e2c485851ef10536394871704fe064410381951509052618481ee82730f8c1f9410d87ce0a8200fc145003d030e29f82c6810302045274085803e490a034c007242e007e0038069003e030c059901c80d302cc0a480b300d2001c00f8f8880d3001c09c816d021a007c06180850042162403490a70f4e1ebc3838169030a0592034c17300b6408c08e8def00c231ac63a844904824f140c185f300d2014209cc0b30272052600f8021022504e6059810d003e053c0884113800e4042086c0070166007c7e140d1892609f44d8913f24364f0a067c493019e422200fc06101a2007c086811302da04e40a48589000e1db466d814d1bc905260a08139800e043400f80d10272052410c8ce301a2052441b814d8b121ebc0b48195010a00840318197147a06e209cc113021a007c0428cc902da03440a68dc9016e1d741a08085029a06940c393fd229d044e00380d1021a030c7c58149043240a2086c01f004204e4086800701a20214010816d19be05346f680b70eba0d0408987510e0a42a410c9016829b085c20a814c803f001c00f81511ef6034400f816102a205b41bc93a5030f37240d28085004243040d781b882c305440618f8a803f001c09c80d100423e1c0ce92e10e061bfc38090712122061c13e8fef010a008402d90b50e9e05b400d80d1018605846f68415003e0ff40568bb0830f08240b1818a82c302dc0898341241e004c0fc81831856097c601413981860084003901281a3001c03080d11f65049620b8ffe81a304940108f6b1f8210540c3858900ee02140108ccf00c605848eb83a102720dcc8ea819501a1058620a807700b6124c0b041878b120de40ce81868373124c02d4125824a02140108dd703723dac0e1805b199e02dc08e80f303761d747418b8701bd070e0428493032e333a0dcc0c31ed616247e2816d17d9065e2c490850f5e0dcc9cd8168824b00847e0410d800e3fba073c181269d034605c8bd2818702cc0308007010a039c0688125032e336c07980c300c606ec51e8195021a06e47fa4197832e021407380d1024a050408e8c75046642747fb41b9823a46d42728522832f04949404141800e3dea092c007024a034404280e7032e05046704197837205440cb4125824a065c0dc80d102a2001c07380850b12047405b8c6b18ea10dc1198bc901e641ac6714125832e06e409280d0837703cc9f94125800e02140738151199e03cc0618063024a0e5401a41b98222001c0cb808501ce03440dc8141199106e60428379034a06be8b98437035b02dc74141a588263e3a0cbc007032d0496259812501bd065e068808501ce00847c38fef032e337c0a0c0f300c600d40198373032a02dc0a041979f82067408e8c750466478480b413f84e64672068c00701a204fc7c48def1f86053e10b81498b12052209fc0d1010a039c0a7813f032e162441b8148832f0214073813f1f6602146eb80e7082a333c031811d23ae01441d0813906e651cc0d891d5006a06540d280fb041a148c24081cd0516473a09fcdc91ed63dec10b841502be16046648063027e3e348eb835906ae047429183bd094e06320a7c151029d061e19381690ea1053e7bd83791b92105419387510e563dac10b9431274903460738021000e034209fc75d254a02b40b392c881a318d406380d11bda3f0410b90111fde031c6f6841518963f04624815f027e053a068cbe31efa3db47ca8c0901a2372a0a6c14d16261c0c1a086cd27561d720b8d3af239d039e00380e68283018c8a8875c81cf05040b8802100b6039c1c98f8902e71d64810417181ce0e4c7e141698e0a1aac8a3408b8b12) (q (ReplayFast.packedGroup 6 0x756010901a838716240d2856d1bed06f60be8a75224e08b413493288367001c112414d8b0e05320d3c419267505a60038cc8824f0de420a86e90505039634a869918ae08ec2ff40878416081c85b872909021b3404380e501c2037c1558123051d01369ef804c82270e941d38ff481d714c428480ea822305f473f404d80420132046c589038501d634384b8809b157c0d38075022601340888587024e054c04681ab265a19bc0d981691ca106ce38c8b72834f01d4088827f0b0e067e84f87af21221aac8ee4169a5b6088430a4113809a044a09ac66f0b2d01360268075022204d4093942b034a06ac2c381690cae18520b4ce5527b23f2209ac04d00ea04440938251256e082c0468413012a054c13f8119033e42da08cc58728310446088808d04e1044603a804d024e0444046824f0b12023420980030a8e42d485281351aaa046472c41358f5e1cac95b820b03560234844926917d6081c240823304e6450406c8e908223023412a4075822205a40268127026a12442c28075219a3dd203ad2b7041616142a3807517d504d60268169024e3e647b68413256e082c9988057024e06ac30a8373256e082c02681351f31067e02b848125b505a6046825682a7089c0d3815a809b054c0de8061011a05a409381d503564adc105804d1f6e47fc5b28e5f02323562026c01b028a013400182f3277e351a026c49104fe081c92387290e4a1d94838878705064d340268641079a06cc0cf41d5811a01840038ffa837b054c0308f7f011a3e142488f8302d2049c84f81bd0fca3da20dec0611efe02347c2849102d201847bf808d0c8a42240d6c0f30509054e09380611efa0184046849d20064adc84b820b0dcd049e2af8153000e3f240038153024e3f0c7e08ccf011a053c0f14153824e02340038153035a06f40d2904e837b023480b81bd06f208dc13f84910506421c0ea8762846f023481941ad824e001c0a981ad011a08960d29024835b023420981ad0b12078c99c8ce4835b0234a28940320d647fc21b81ad00ad054e7c78f89011a104c7c38153267233320a9c08d02a612447c941bd834a33ba093c061000e3ecc00380611fee085c0308ff100c2023424e81bd04fe049c0308fee837b01840468ffa82ef0de49208a06827f0aa4736408d811a043e2f1831b18dd023609f808d021d04fe09f808d02ee001c11b8f6b0b12000c2a38d490e9e42d43508e4d02324fdc66741778042023404a416b800649f209fc08d020f018494040a98342055a046c08d0abe001c054813f1f12408c80e9021047602dc01090110b12041c8ff8601176239a209fc08d0152001c2af806102d6089409f802104b21624001909f23fe42440bb829104162fac9348207046606f473841779ad635a411d90a704e605da12cd017203208ec2cd804b016e10dc8ad413f8abe40a481580212026162400191df214e43346b2813f1cd508960308ff9047600847f7858917d6082c148416b8abe01847c58f7b1f223e3c11d859b086e2f440258c6b22ba04a412240a9800e02a40b5855f004240442c4810723fe39a408e8061044904660d58063147902a60b580070abe018408c82590b12000c14f804b01520894113812905410a7e14f8d6884b30234003816b04b20084030946d0abe012c054821f044e090c150cb8b17fe0a4a12cc021000e157c00180611ac20a8412c4119800e018408c800700c205ac2af8589000647fc6ab8e5b05430474112c0a927de31d20b5c061000e3e2404682a102d63e3c2c08f8d054a332495b931b044a089c10f824326222ac414942a580c23dec1bc8153154e124c00184371c7e06b469c42a19ef63e247c7829fa0d610dc05493ef22b90a462af804b016e157c0ad92b70122025c0d48b8b1dda13a4215846b023e029210fc5df054902a62af815b03524adc02580b71716024404b8eed023e090c27480a9085506f613982a082ef1e943ce84130c36433426385ed0902488a032c1c900c902360468165004202340b981bd02ee0b94104c2df18e905de2ad8b8b2922072a0b2c1730ab605943418b8b02ae056c0bb9496837b172c9818291177e1a0c1e083e10411059698181730ab607240e38b8b02c9023614f8007054e023480f81bd0b061ebc3558021202249bc540408d80420234154902d28da156c83590cd23fe10dc240821f1cd90aa69378b84811b01847fa8ff1011a04660108fee811b160c0de8061011a396c08e855b02fa498c63a408d8b0606f4249827d20ca046404642a7800e0a7c7c48f8f1f1a05ac0308f7b0b0241ac86684370902124c71f821f843e3a0a150d379023a0224051421f823a473c06f828b0112087a14fc021039e156c03081d30276001c5e88589053e000c6b58d67047606f40be9260853f16242ad85f50a56000c6b18d571ace2e646b48b97037a104c83590cd122a1e94241835f20f61364190429d9f22162480c429b971618ba14cd1ff2819096612c8f86852f001c0834291977e145c9814287800e5142142c40d2369096612c8fc0850712448ac427b9f8e4d6c7264271800e409212dc765216a45648c4914884b347fc02b4257800e3e4a12ac007203509460039016849f001c819424d8ac2482207ec30701f9087e0b98a1282f7034c10f417382f605ca061c53b018507f60fe8c64824f124437640d9a65a) (ReplayFast.packedGroup 6 0x6602f80190092003c010801f1db2017c00c8049001e007c2c48eaa80bf001c00c4049803200841434019829602b42c480210166017c2c48f43030e177c03e858700923d1407885570b960064215866709ba10a2024c5891e92061c2ef807d1e56053402483fd0ef24f8c79b40f19e86177c03e8f2b029a19fc2fa859f1e8a172c07883632606275479b89df000a349c8d6832d18b2013c406414d88263d22024c589030e177c03e8f2b086e43941198f1b029a090c63382630c3201247a28f4902ba3a6c10c91e1031206e20aecb8b24d901262ef852b0cfe3cdc633807d1e56158c1a18048829b3d242af855708263a6c7a2920d04324f8202fcf431e96017c21c8f3680bf3d2c7a1805f1e8a05340a7c0611e5505367a4946b1e6d017e7a48f4b1e86053479591b90ef61de43e5907b00be0d0434f405fa8ee017c30c91970c1902b6010814b00c23c14784816101663c2c0a780ad19660de4193874d0efe1a847128be51a3e047478380611e0a0c9c3a6877f218245cca2c8481086e3c4c06f8c6b23e610a2056cf0726d2052c78480b31e1605747868169068239fc0be8e9300c6004c0568167016e36d49d18f1082d3057478680611e0a053ca39804d20ba3892026c063023a475c0268523076a058e0d7818c82bb05840308f05029e0d0c0028d1f00c643443a5874d0eaa1dfc3508e252406475c0e483a1186e0cfc05d8bb0829b48a41aa947708ea017a0a5c14b0299053e2098f10829b3c3c2c080211e11052e2c1858900423d1a0a1c007028318d409d413f829a124412d413d801e3b3400f8ffa8277003c755801f1f25049e0d2858700b9046678b8f1d1b6e3c9410a8f1e822b018478b41078a8e1d3c19c405d8042041c08c80071f82045400f8fcd0f5e51745fb82f30e0a1aac6eb83a106e60de4667813b00ba3f1400181271a9104ee7e3827b26862e12093c16d2736052a08cc00701663f0a06dc7af0e0a454c3a483730682036a08ac00f0dbd039626181af009a12ea035c31500d6148a06acd4d1a9219846a340c38516030a03dc2df152501b68eb8053029201b202bc1a117fe0732026c063077a01ea007c021009a015c00792b7263606ac132822d056a2c3c5ec4095856a2c3a02bc00f00ae04ec95b804d2636099411682b503562c3a02bc55f00ae003c05992b7009a4c6c132822d05560ad40d585890006001c587829919e6358c6b4863b1591015e059800f009a4adc98d81ab04ca08b415a82b700ae2c3ca058589009a000c6a6824b1a8d015e0d5839b0b3900962c4819e801f00940078142804b00940078094804b009406a800f000e0394030805681cb16242f1906d0a8e1d843a7865102ee3eca012c55f27be009206ac00f0b4d0336003940e8187157c150408d85b2021e14981a117fd015e0078007009a3ecc6eb8fc31f820de420a9142804b008400785a7000e003c0a780251f9a079c7e14025801e01340038fb31f9a375c7e181271f81003e2af802124aa021c02b8025000e01347bd8dc919923e1ca288e3f06f216047c681bd1f1602342f1800f1f2203347c7408d9ef63e2413c84e6810f001c02b8025009a3dec6e48cc91f0e38fc0438f7b009a37241bc94010c963e22043ce3f0d3a07e47c94057804201840128bd9004a015c00380b3009a3dec6e48cc91f0e3e24a288379082a478c86084370902047404691d103464abc102405780c200840598025028200940b485470e9e01340038f891b9204f47c3402991b2254c0ae8918804b157c0308007009a021c0128cdb1bca00a42c185891fea3fbc18c852b1ff2000c6ab879b2602396c240827d04364282014c025010e00a48ff8e5a805301340018d57011a065401492b500ae0a2c10581590ece2e0a014c2890051023689e815702b605d45bc92b5056a4de202bc04d0006491c9228d5704e6198a012c007004a015c2c4802119bd015e0268c9d000647fc6438ca9016604746708415230a42243a4843709020d0474191d1233e02ec1024025a7be00940468021009a070c199827304fa09dc13a80c3202237b402b841502e1030e1bc80c304161ebc2a391c7210a454c5f586ab0e9e13dc24084c9046a058c1918a81079e117c0cc91cf17722eec3a240c3809a056c0ca8b8522a6088c6f84025810e0464001804d004a1624061827304fa00846b081b300ae06a4334800111324de2061c0030042013480990111bda3584061829d05f6405a061d011022a37b406180d504164f3a06ac5f502b61d9c09f82431715030e33f85df00ae079408e8125018606cc1ad919f16f21d9c1338179273900960cf802104fa09cc02681c303aa035411d87a717d61f2c10580e502b606540128057036600a615c9378804b1ebc35d80250a8e1d943a78379238e458c50391530052009c1ee84f708be1324973920683ab315424085470eca42d45039011259637b206ad0231bea035480c41c380060a5ca0180d519e506ce95a8056827f00843b3821f05390466026817d24da29d40ca820b000606f40469247248a09cc0d98119027d06ce0ca8d6319e6359c9588415214602b4a4387168233449c02692b4811b0084a364087a7be06cc93f81b3000e01346708ce5193a09fc0018415190e04640108ca919be021c8ed808c836706cc00381a51ff506ce02681b3000e06940ea83790385)))) (q (q (ReplayFast.packedGroup 6 0xc5c215852f24e90366a60939304161034215932d032a0356275927881a3062c78d409f86360c5c932822f086224dc04f81850a5202e478b8f2302b236da065c31b062e499421889d080bf0c6c18b8431002201c4001831b062e499402f806b926e23640a388f880cf02ec17f800306360c5c05380a319aa329c29c846b025e2e249c9818104ca499403c8936809b153c12081e326c1000e00c804d00ba000c18d831706323dac7b68f691ede3a9c00f8f7928ba092406d8dc5035a016a026c00300c60c64065806b009a034406a907900a214649d083bf07c20f8c0338c5e81ab03541218a41039a06a410740d580c60c6406a81290326014c63a80ab017a4e84228839518bd035606981cd173603640a440d385fe065a068c06306360c6490191d703ea008c8e7404d80d6032c001831b06320394026805b046203440d9814b037103460358007063640940d28f88809b0794026406b8636007c068806b2485034600f80cb0006018c901811d03ca01340bd80b718ea2904107406b803e000c18c805b00d608cc06a80d3043a03440a040d58196000c06a8b6908f24eb206ac019019601ac119831900b6000c0a1827d0fae43a40ca81b123aa2c3c83c81a7026613b4360831480d7007c065800300c60c5c06a843702be112409d8451017602dc04e805100d607240a481af052619ac214413b841e04ec3ae415f8032007c31a80d3027a41ac770413b862e153c33f8bad0aea184206ad15d21ca05ea065c00300c60c6c18c8069005202ec05e80cb019a047466a80d502be007c09d8ed91dd610e411d895682bf006418d831900b6057c0db903a82bf057c18c805b02d237f4823942f1dd505a618c831b098608ec4ab895b0872201a0afc31b062e0c647678fef1ffa400400f8439098639744f140d5823a0c6402d831b01aa007c0a19243031a034411d8ee281ab006418c805b0636130c06a8e1b12b608ec77193d91de9035600c83190636130c003880712b608ec0af8df4819b0c6c02980ab0a22114a014c063041e1d740149235014e1be4065c189048900a6095802880d3018c18d80b7041e1d7405f846d19aa114c014c6c100a5000e0148069019a000c18d83191a9635246a68d550196354a066c00300522f7c00c80d5063600a484f877f019a02dc18c823b214e2fac0ee820b0682530404b801700b6103405f827d086e28ea06ac31702d5033606680031aa6006418d831701aa33c2066c0cd03f904d618b93d12739042618d8317086102b605b80ad017e0424653922504be004c037818282130c6c91a8c250026025c03793a8817f45745c98c6a815b02dc18b93c5002e14c42368473272603ba014c02905fa0bfc1158029048602b418d83170a9e02dc04b8091287e4d9a056c1c3017d00a609a802903de02b40de80bf86360c5c2188279021224da056c029026a01a40568293056602fc11740ad80d2153c12080bb03c602b413280a703ee04bc5c480fb02d200e40cd84df01c105a60ca820b02d107be014813500d2153c0f981f905660a4c31182410176078c0f780a683f300a409a81bd0385027e12080bb013d07ce014813500d2070c2a781bd017e0a4c12081e3015a039c0fb812f047a08e430a40bf816e0c6c18b854f0a960c1c07f82b7271a00e4272842b0a62189422480bf180d06f605b8bf50526090404fc1e328c900a60348029013e06f40e18bd8819b006406641c3803201740fe80cd82be03320dec3170a9602dca609393237a03642cb82410cfa48dc00b409f80d206f2014c019026a07e4034831b062e07cc0fd8451089204bc0ff80bb016e027c0c18431005209e40e1805c83ff0c5c9ce80a30482060a0fdc54f03f603bc05285310a361b8a0fdc31900d20c6c261805b03fa153c05d80b717b60a4c87a861305720ab404d8a5300064d920f9c195026a01a418d83170a9e0c640f9829303060ae415680dd2916038425d85390c664e7404d809d0c2507ce18b854f048202ec0f1861308924e740b38019182607f20dec48f037904d6037830900d2152c0ff81f303f604d20ffc1f900de005400880bd03fe0c345cd41ff862e07fc01b85d90ced07e6034854b03960c2403781eb03e204d601b803309da04d20f3c31700de07ac00a8677006d078e18b826d04de18a4313939c83ab09b4137820e83870c6402d827d0379008e16c8023051d06f618c831b098608c40dcd37112e906ce11883190636130c2498975031a1a720d5c93d11be051c47f41a9816e05220d3c0630ba9067e0cf81a384c2097c107419f85ae151414982ad161d066603182ab03323b2c23082928333099c132820e831b00649ec418985be0b840284187800a01ca0bbc31b0632074c774891482d305840fe40f79e5a3ce41a18f4e81af36d47848f071e0a3c3c07b8f128133006494740738166006469480211a4e01846918d21013234cc0b484131a4a14d469880d700e634b204ccd25016634a401080991a4d03de20a80f682e300643d2416d8032151a0b4cd69000e34ba0b0c01917a5056600c81a680d3003c034414b84fa0a047ce413b9e86003c00f8ee4823304ec78340f58cd206a411380f5057d03c6133826b02b102b612e94a680fb080475040798172061408c405f845e083c00881fd182e007c932893710b6220c0c280791b6d01264ea91ad1051) (ReplayFast.packedGroup 6 0x1d400b83592382029c635824504ba53048d840758636060405f8293238203fc1614013802615cc008406b85ce072c0378a0c809b000c011800d0b7a16dca0e81f12626072c1728c7505ca0b6418d854f0632064c05580bd08a6142429780e30cb6016c0858e2d0121008e00680030636153c18c802300d60134041807500e6496c01a90770a16145c055824505ae196c7168975000a1a7203ac06b010601d405b800d0b3e000c01d806301124a84024c31b062e0424932822f126e01242b18078811301ac0418075017a00341da83bd062a06bc18d84530046018c0d3803b016e167c0018317021249940658919139a20a44ef895309ea076c2fe83d8810701ac011800d0006153c00d80830076018c1de83b500a203142dc8089089202740508315041e1d7430885712495031618c859f06364a8433f84c31c5a20bc057c4c513dd02260318051062e153c2dc86170c1e026c8d78a570eb9020e026831900d6008c006800306360c5c2a7871b00fa00d429790770a2e1b040558c6b0b72183c0418243085a0224037800905260a54057856324ca08bc48c88b5126e277c46c82d10d2a076438440af8a9e1b8a048c975117603244444089a35e48940aa403586320f04077853b07ce0f8401a407d8632114409c83c10a760f9c1f08013006b00d49ba8526809b0bfc0358307051a008c006800306360c6405d80750bea09040f1804d098638b44f9891f12ea256c4308469058a08fa03ac6c10052496c077406b8046003418c806b00e201bc031810d078200c4285808901761b02035c0232406008c006831900ea03cc035803520ee04da03ac023001a0c6c18c807d05fe0c0404882dd0d0601d2048c3190b720f941e090770062142c044c205015501f618c871b0046003418d8317011201f4048803501f650a435383e30d9e4c0c504409187c20e742c88a8d0b7101f618c871b006600dc07d83e1222a2a341e085b920ee01f4076408986321c6c011800d173600dc019839501f2145c2e0829280fb153c950873c80d703cc18c81d10a1601ac038916a80d700d4028911480470e8400681b10b66013c011806b0076018c1de83b5038e072403e80f3290602440cc91e880fb00342cf80030632006c02d808900fa51fc057828c8113006418c8f1b1e1209f40dd90e880fb0c6c03e8f0b1e3a09f440d84c512f101f600c849302420f22035c04f004608240e5806f06321c6c0fe804f004600342da80030a9e072c98f81ed03ce28f40198011002a0d5c1648b6f0112196c06d404f86320b94086804f0a324c7c25083c08047003418c806b00e201bc0318023078101ae006800306360c5c03e80c50a5e14c41de850b085a07f4a0e80e305b2072c98f830d03da08a4932806a818b00342d985b50b3e000c18d83170a960c64062871b222250741e08015002614ec1f0826b03da10b414985950582499433788b5105227544ef86350a0e04c2062c07d001a16d418d8319076a071c0e480910a46034c07280d5018a0a4a06ac54f0249031606281a30145034e07180ed033e2de406280a2812314e40b1407d801a16cc2a5807d073a00d4634859480fb003418c831b00060524011807d039216cc2a584bd18be02440198c690b2d024618d83190b2651fc8848e2d019501f6a0e83c10a760f840858034804716cc1de8345262602aa006c319001a02440e993a100c602d4027802318be05241f081cd077e062488b4023863202440e9800d016a013c18b831b01a6018c9d0800300fa0354019938501f20efc11485310a1610b4071802316f249940f6806a81ab0c6404881d3062e0c6c00680b5009e034c031803b0006006c0f58b9b05b2038c28583bf24ca0f941f18431002a20a44ea81830ac6311a05ac31903a6018c9d080510a320efc1f0920318bd0246001800d063201b4048807280db018c0369078801b02dc006409783a602460e78077122a0014047c3c31e7500b60e08f46801b000c18c809701b201bc0318073001a005c0b381830ac600b403bc0771e6e0e9c79d407787520e947a3402d83fa007418c81d300e601dc4c28857005a0dcc1ea831f136a023c4998253000a02d2047c08f21ea00e2016c99f005a29ec048401d839e0c640e98073062e3cac15181131229003606c806300060c6c03981fd001a0c5c1a080d501ce00b400e809281ab065401580910126082c20680d481cf003404b803902024e3418d83170855036e18d83190275036604b800d271a0c6c18b80d9295a00d206cc097001a4e3418d8317003b1394215400d812e0c6429f8531077e003400e801300224e4c236835903064aa4077400d8a9601bc03180d908e60d640069393012646dc06d40d98632018c001807303fa01bc04b80d90a620c5c2a5801702ce060c2bb85bf271a103423580ef2982082c87a861506e6455c79582a31e5e044c2d640d988ea4e3204bc0d9012e099412e8c05002d025e06c853101a6045c17f94c1012e04bc2358c6a81b3034c08b80e701b1045e18c907903461d749d08a91014d039e18d831704d2045a06cc54b01b2005c00980e704ca1ecca60809101b72864016859881b30bfc1a080d90302099412f9225298249ca06cc003063601cc0fe8317002201c406c80db022d04ee2618e2d0355036e2a7825d01b6024c080831503ee019a06dc2ff0636)) (q (ReplayFast.packedGroup 6 0x152c18b831b00060514007800905fe091c0bc80f124a644f43b3820f08624994134931f1232216c46c89d903b211a40b78b910e1900262a58003001e0c6c18b800d001602a40d08087004600540be815b052a089ca0e82b50c5a10c49328033123225bc47c89d900120b140eb93ff10b5002e0068003001e0c5c18c82c1002201cc005811f025a0b9417082e90026457401a85bd00ee05dc48a89c9129e26e406b85fd037e3d82009c07306360c6492d809d19aa16f422a846f00ee270c4e4894f10ae17e411f400b801a0c6c033802d0036000c007831b001a0044039854b062e0c6400980ab0936028c63a832f02ae002c229802f005614bc28480df085a00a400b85bd003a01dc4c2899f063e26d2014c31b062e153c18c865b005225d44e889a7131e0c7c3224013863201cc17e84050b7a004a016c01b001a0044001925b014a002498d401b8006003c18d800d002201cc2a78319003602ac16f82e305ae00b40e985b907ca0f042858029123e22ec01e882e805b0c642de802c80370034178925b0006003c18d80730a9e0c648e084530a12006c0148017006200b603b8915104a00f445840298cb6038c716401b937a22ec01f882e8023018c094818901560cbc066400d801a018c0088065002b000c2a581a1010e02540ad4011801a018c001854b002a006c02880b50252004200dc319001a00549d083a100c600ec001800f062e006c0d8804f0052062417382d9015631d40748a9107960f841f292a518be47540be80c7239e0654240802d006e00e41a18f2b041a3c1201ccf37041a3c1a01bcf45041a3c32016c993103e266c4b388a903d2141c18840298a96015c001401580c6152c001907900a601b4172801182a6021a006c003001e0c64039800d0022074c0e7807702ee2454016808f295e3c540df8f6280230034001831b0a9e152c18c8011005202a40d08087004605f40ad82b5002a03ac10980388053153c18c82430d0e185c2de85b90062046a011c0030a9606848928086802b00440068003001e0c6c2a58319002a0684043815b044e0ad402f40158a9e090c343861705d616f408f807c80230034001800f063601cc2a5854f0632507400b808705ce0b94121861708a20044071807d1c5a26f445d803f105e126c98d401186360c6426184bb01f60372006c54f002a19fc0088017001a196a008c0150cfe000c2a58319002204cc2de8c5508520f0415880310c9a021a00ac0150005005e2a58003283a0232006c54b0006003400a8011283a0b9404340158632003c04b8072801b0c64001800f00e6003400881d3002701dc45880431229004618c867f026616f428583c0801b152c001854f039e507433f80870caa01ec121819309c202040388bad002a05f488c40038a9e000c00680230052012401d80110b7a16dc0f881cb26260b9416c8617065e1144009865b153a13842e6831480270c6c18c801303c2130a009c3190636038c71689bd008a22ea008c029001a1a1c008806f0d0a004c05d829300e200dc33f80490076008c001831b063202dc05e8315020a005c02680e1236238b44de891f008e22ea026c105007607f418d831706320ab4155803909ca01aa00bc03b03fa0c6c18b831909be2e8c026806a802700a400b82410052003400b81e30026008c01b85bb0a9e184c2e58134802f004c00b801100de003401486850d0e0a4c03480ff17ea024c87a8239007101a61178029001a1a1c008806f0526004c00b80230d0a19fc024803b03fa000c0348075173600e203ac03b03fa0c6c18b8319047201ae9328937136a02e41d280d080d303e450c80da8027003401180370b76172c009405f81960384716404da5ae4472009c00d004600dc2dd8029009200ec0fe80030cfa097c13280a32362530404f4011801a008c01b85bb00520c5c2a7805f07de0134009801106b6295c33e846d04be184a02fc00d004600dc2dd93e70d4e00542e58182809b003401180370b760c5c1f7847b0b960d6a01bc00d00521a1434380490076072c0f681eb00d601bc00a8033006e11ec1f494b0809300a4011800d00060c6c18c801b00e6018c83c805323ae013433f804928f638b4417404d801a008c83c81c700c6014c2db804d0346026c10780130305013600680230b6e018c02980290a9e185c308809d03aa46bc33e820e80930c642cf831b0cfe16c4a3d8e2d015d00a60068023009a41e40e481c700c6014c001831b062e153c18c91d700d200a409580bd01760a4c30e80490b6e16341f58109062a49940d789d10ca638b2024c04d001a008c83c806300d200ec2cf80030b620122026c31b009a017c174806785c601e405580bd2381017e033804d01060244011800d039616ec02f80710369019e02680830122060c12f806680bf008c006804d010602440e580890a62192405e807503fa005c602810300bd022618d8317238202241ad86f90176005a048c023001a02442e785ba812301ac0f680bd03cd020e03a804d0046003418d854b01060c04186806f02fe174c1fd8245002a16ec23c8357029207ac8e08033015603ec1cf4083809a008c00680830b760b9c0e54089863647041228293015641dc8d892cf01fa0c52041c5cb001901e617482e3014501d60268023001a02dc056806b0b76174c03a82e905c631d203ac0b70636) (q (ReplayFast.packedGroup 5 0x11e059800f1e7100be0598033001e00bc79c4033816601047c38f89008e3dec2b080b100663e4c0008e3e808f02cc0208f871f123e3c20980150efe1a8471f800126723e4a020c35d007b008401c800f1f0e3b6400f8127203500be09f8026805b049c672402980c23c140108003001200dc659401980323c5a006c2730019009e0308f35004e3d0401080370011009e0018cc4802f0004715400b9c52000600b800100c2005c78b80270086002a013c017004d002e00b80010016155c00b864b1e39005e007801f002e002c2ab864b2485005e00f800f002e000c01080071db232bc01f8ee0802f018431a80070279002e05980610c6a002c013800f0042007c09e80171db200760b8907b000632bc1bc832708263b82005c007001600060108000801700840308f171e3e0024005801b800632d200bc00f0109002e1bc801c8003000c01380610016157c00b80011e0a4edc8e78273005205e404c400180c200f4000800b021e0024932802e802f018401e80010012120425b9265005a018425b92650902005c7964001804e061c01e800b0012009c00d80430002006a014c2890185000603080270082157c025800107420e8c797855f0096047463a91cb23ae071c2028b7901e90006000811d016e31d46358437026a00a40ba82108083157c013806102e605940248f2f01ea0e8c14d812301c6120409080288037018400d80b31e59006e0138379003601047a892910ebe1adc83d91c51e9e157c025926d02ba01240ca812303bd01061bc8165003a3d3a00dd297081a006a01ec00b007a043c65e403d804e01840218cb68017009c030800b196e02cc0218cbc801700240308027001600f401d400ba2ca01840138e970076002c3258e9c807b086401b8161033a3c12013c03d009a3ce40308f290076104c010802f001100461d080270022016402081b1008d01360308f290bc610cc0048f070006022c65c404985120a2c14d404780aa01ca022c0191e31010e005803a807f104c017403d800632e201dc03900763cf40018037198100ee0308f308073008400440198032017201bc019020d00d600c8cf480670064067403180320932017c019018100b600c8a1480570064a2f402980320f22011c0192199007600c92a6803700648a940178032422200ac019213d004e00c906c802300640c7400d8032424a004c14f001200447a14009829e0024009800c8013053479b80190011004e9ef8f371e9200647a18525147e3caa008d3df001b3a6c0598f431e6e000c65d800d0032517c6dd80b700321ebc19d8705081a15f2006c19d1e11002e00c852480134cec7a240038002) (ReplayFast.packedGroup 4 0x403080050006001c2af800f004200240068007001e002c00c400d804a3c5a005c00704fe09f40058f348007001400780130042003c00480b3001e00440b6874f000632f41bc91630be20d0407b81111ea100160028e970166004c74e400780220004003800f00520042003c0071d2500060088007000100160038010800300140068001004e00e400a877f17ee305419e8010800b02cc002400d81660034002c0051e15004e0218010801b00e40a2835d00b6063400840058072004400280b3000632f401b80611e5900161ae81450022004c00b8005031a01cc02d800300c2047465b802b006a32542408c75239e08cc00640178036004e008835d028a004c00b8027031a000402d40178922064438b8765216a01fc9a64013806e0452008c0170006007c00e8e991e0e06740308f29007a0de48e380130d7241c4008401d802e008c10180b3002e008c01e801d1db5008e01e80230006054400f40238166000c00f8f89023200f40e28216803f005c65c8cc9195e007c0164017816601040198003002e337c6708ccf19c600bc67280011952124c0188022805f02cc00b800319c63384667804119be00cc09f84910047008c66d4017802e01140194017808e00ec0198041001e00247948031002e00ba01dc0470082003c004803f0075)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37711 : (runProg 6 (evenMask 217) (s37711,get4 s37711 0) p37711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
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
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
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
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h68 h69 h73 h75 h83 h85 h89 h99 h115 h117 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s37711 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3885,Z7746,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1255,Z4722,Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6456 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7275 u122 122),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4162,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1485,Z5215,Z1485,Z1485⟩,⟨Z2295,(R Z6888 u83 83),Z2295,Z2295⟩,⟨Z3249,Z7472,Z3249,Z3249⟩⟩,⟨⟨Z715,Z4354,Z715,Z715⟩,⟨(R u96 Z1645 96),Z5493,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),(R Z7071 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3493,(R Z7565 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z1035 68),Z4554,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z1950 u54 54),Z5864,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2693 49),(R Z7167 u122 122),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3704,(R Z7648 u85 85),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z263,Z4014,(R (R Z7779 u99 99) u122 122),Z263⟩,⟨Z1328,Z4953,Z1328,Z1328⟩,⟨Z2167,(R Z6492 u85 85),Z2167,Z2167⟩,⟨Z3077,(R Z7408 u122 122),Z3077,Z3077⟩⟩,⟨⟨(R u75 Z557 75),Z4206,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1531 32),Z5353,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z6913,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7497 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u75 Z763 75),Z4406,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5607,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3553,(R (R Z7584 u83 83) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z1133,Z4594,Z1133,Z1133⟩,⟨Z1977,Z6177,Z1977,Z1977⟩,⟨Z2791,(R Z7203 u85 85),Z2791,Z2791⟩,⟨Z3763,(R (R Z7670 u85 85) u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z310,Z4058,(R Z7812 u122 122),Z310⟩,⟨(R u75 Z1396 75),Z5006,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2213 u11 11),Z6556,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3130 u57 57),(R Z7426 u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4246,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1572,Z5398,Z1572,Z1572⟩,⟨Z2345,(R (R Z6968 u83 83) u122 122),Z2345,Z2345⟩,⟨Z3394,(R Z7515 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4458,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R Z7114 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R (R Z7604 u83 83) u99 99),Z3617,Z3617⟩⟩,⟨⟨Z1167,Z4638,Z1167,Z1167⟩,⟨(R Z2025 u99 99),Z6345,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z2861 u54 54),(R (R Z7224 u83 83) u122 122),(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3831,(R (R Z7697 u89 89) u99 99),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4104,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1445 96),Z5116,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6613,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R Z7450 u122 122),Z3181,Z3181⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4298,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z5453,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R Z7002 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3449,(R (R Z7536 u99 99) u122 122),Z3449,Z3449⟩⟩,⟨⟨(R u3 Z944 3),Z4506,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1874,Z5738,Z1874,Z1874⟩,⟨(R u113 Z2558 113),(R Z7137 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3665,(R Z7628 u83 83),Z3665,Z3665⟩⟩,⟨⟨(R u32 Z1215 32),Z4674,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z6393,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R (R Z7245 u89 89) u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3868,(R (R Z7720 u89 89) u122 122),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3978,Z7755,(R u68 Z184 68)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4734,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2134 u73 73),(R Z6463 u85 85),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3032,Z7281,Z3032,Z3032⟩⟩,⟨⟨Z497,Z4172,Z497,Z497⟩,⟨Z1502,Z5222,Z1502,Z1502⟩,⟨Z2303,Z6893,Z2303,Z2303⟩,⟨Z3256,Z7478,Z3256,Z3256⟩⟩,⟨⟨Z719,Z4370,Z719,Z719⟩,⟨(R u96 Z1649 96),Z5543,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z7076,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3510,(R (R Z7570 u83 83) u85 85),Z3510,Z3510⟩⟩,⟨⟨Z1051,Z4564,Z1051,Z1051⟩,⟨Z1955,(R Z6065 u99 99),Z1955,Z1955⟩,⟨(R u49 Z2700 49),Z7188,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3719,(R (R Z7653 u85 85) u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4024,(R (R Z7784 u99 99) u122 122),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1354 u89 89),Z4979,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2180,(R Z6504 u89 89),Z2180,Z2180⟩,⟨Z3088,(R Z7413 u83 83),Z3088,Z3088⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4216,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1535 32),Z5371,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,(R Z6937 u99 99),Z2332,Z2332⟩,⟨Z3326,(R Z7502 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u75 Z767 75),Z4422,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1749,Z5624,Z1749,Z1749⟩,⟨(R u48 Z2465 48),(R Z7100 u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3560,(R (R Z7588 u83 83) u99 99),Z3560,Z3560⟩⟩,⟨⟨(R u118 Z1139 118),Z4606,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1996,(R Z6198 u99 99),Z1996,Z1996⟩,⟨Z2803,Z7207,Z2803,Z2803⟩,⟨Z3769,(R (R Z7682 u85 85) u122 122),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z334,Z4068,Z7819,Z334⟩,⟨(R u32 Z1414 32),Z5016,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2225 75),(R Z6569 u99 99),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3135,(R Z7433 u85 85),Z3135,Z3135⟩⟩,⟨⟨Z621,Z4258,Z621,Z621⟩,⟨(R u32 Z1576 32),Z5410,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),(R (R Z6973 u85 85) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3412,(R Z7520 u89 89),Z3412,Z3412⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4474,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1843 u4 4),Z5671,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2508 113),(R (R Z7119 u89 89) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R (R Z7609 u83 83) u122 122),Z3632,Z3632⟩⟩,⟨⟨Z1194,Z4648,Z1194,Z1194⟩,⟨(R Z2029 u99 99),(R Z6353 u85 85),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2866 u54 54),(R (R Z7229 u85 85) u99 99),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3848,(R (R (R Z7702 u89 89) u99 99) u122 122),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u68 Z385 68),Z4118,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1452 96),Z5163,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6628,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3193 118),(R Z7454 u99 99),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z692,Z4314,Z692,Z692⟩,⟨(R u96 Z1608 96),Z5463,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),Z7023,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3455,(R Z7543 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z990,Z4518,Z990,Z990⟩,⟨(R (R Z1897 u5 5) u33 33),Z5745,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2647,(R (R Z7142 u99 99) u122 122),Z2647,Z2647⟩,⟨Z3671,(R (R Z7633 u85 85) u89 89),Z3671,Z3671⟩⟩,⟨⟨(R u32 Z1221 32),Z4686,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R (R Z6406 u83 83) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,Z7253,Z2962,Z2962⟩,⟨Z3873,(R (R Z7730 u89 89) u122 122),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3990,(R Z7769 u99 99),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1312,Z4768,Z1312,Z1312⟩,⟨Z2141,(R Z6469 u85 85),Z2141,Z2141⟩,⟨(R Z3047 u115 115),(R Z7291 u122 122),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4186,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5241,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2312,Z6899,Z2312,Z2312⟩,⟨Z3261,Z7488,Z3261,Z3261⟩⟩,⟨⟨Z724,Z4386,Z724,Z724⟩,⟨(R u96 Z1654 96),Z5564,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R Z7082 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3519,(R (R (R Z7575 u83 83) u85 85) u122 122),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4574,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u118 Z1960 118),(R Z6120 u83 83),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2776 118),Z7192,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3735,(R (R Z7658 u85 85) u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z293,Z4034,(R (R Z7794 u99 99) u122 122),Z293⟩,⟨(R (R Z1358 u89 89) u122 122),Z4984,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R Z2186 u122 122),(R (R Z6521 u89 89) u122 122),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3103,(R Z7417 u83 83),Z3103,Z3103⟩⟩,⟨⟨(R Z588 u11 11),Z4224,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1549 96),Z5377,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,(R Z6956 u122 122),Z2336,Z2336⟩,⟨Z3335,(R Z7506 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z777,Z4438,Z777,Z777⟩,⟨(R Z1761 u66 66),Z5642,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2473 112),(R Z7105 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3572,(R (R Z7594 u83 83) u122 122),Z3572,Z3572⟩⟩,⟨⟨Z1148,Z4620,Z1148,Z1148⟩,⟨Z2006,(R Z6301 u85 85),Z2006,Z2006⟩,⟨Z2822,Z7213,Z2822,Z2822⟩,⟨Z3794,(R (R Z7686 u85 85) u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4080,Z7832,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1424 32),Z5045,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2234 75),(R Z6580 u99 99),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3147,(R Z7437 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4274,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z5434,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),(R Z6984 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3432,Z7524,Z3432,Z3432⟩⟩,⟨⟨Z920,Z4486,Z920,Z920⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨(R u113 Z2519 113),(R (R Z7125 u89 89) u122 122),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3641,(R Z7614 u83 83),Z3641,Z3641⟩⟩,⟨⟨(R Z1198 u85 85),Z4656,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),(R Z6365 u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2872,(R (R Z7235 u85 85) u122 122),Z2872,Z2872⟩,⟨Z3856,(R Z7706 u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4130,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1463,Z5193,Z1463,Z1463⟩,⟨(R u112 Z2275 112),Z6665,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R Z7459 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z697,Z4330,Z697,Z697⟩,⟨(R u32 Z1630 32),Z5472,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2399,(R Z7042 u89 89),Z2399,Z2399⟩,⟨Z3462,Z7548,Z3462,Z3462⟩⟩,⟨⟨(R Z1014 u4 4),Z4530,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5751,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2672,Z7148,Z2672,Z2672⟩,⟨Z3677,(R (R Z7637 u85 85) u89 89),Z3677,Z3677⟩⟩,⟨⟨(R u96 Z1236 96),Z4698,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R Z6422 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7261 u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3877,(R Z7734 u99 99),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4006,(R Z7774 u99 99),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1316,Z4926,Z1316,Z1316⟩,⟨Z2156,(R (R Z6484 u85 85) u122 122),Z2156,Z2156⟩,⟨Z3052,(R Z7402 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4196,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1521 32),Z5343,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2318,(R Z6906 u89 89),Z2318,Z2318⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7492 u83 83) u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z748,Z4396,Z748,Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5597,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2436 112),Z7087,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3525,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3525,Z3525⟩⟩,⟨⟨Z1098,Z4586,Z1098,Z1098⟩,⟨Z1968,(R Z6135 u99 99),Z1968,Z1968⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7198,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3759,(R (R Z7664 u85 85) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4050,(R Z7800 u122 122),(R (R Z298 u66 66) u69 69)⟩,⟨Z1373,Z4995,Z1373,Z1373⟩,⟨Z2203,(R Z6536 u99 99),Z2203,Z2203⟩,⟨Z3109,(R Z7422 u83 83),Z3109,Z3109⟩⟩,⟨⟨(R u75 Z595 75),Z4234,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1559 96),Z5384,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,(R (R Z6962 u83 83) u99 99),Z2341,Z2341⟩,⟨Z3375,(R Z7511 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4446,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u3 Z1772 3),Z5653,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2477 112),(R (R Z7109 u85 85) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3613,(R (R Z7598 u83 83) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z1159,Z4628,Z1159,Z1159⟩,⟨Z2018,(R Z6313 u99 99),Z2018,Z2018⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7217 u83 83),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3827,(R Z7693 u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z353,Z4094,Z7851,Z353⟩,⟨(R u32 Z1431 32),Z5093,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),(R Z6596 u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3156 u117 117),(R Z7443 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z654,Z4288,Z654,Z654⟩,⟨(R u96 Z1600 96),Z5444,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R Z6991 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3437,(R Z7531 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R Z933 u66 66),Z4494,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u68 Z1864 68),Z5716,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2551 113),Z7130,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3654,(R Z7619 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R u32 Z1206 32),Z4664,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z6377,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2879 118),(R Z7240 u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3861,(R (R Z7715 u89 89) u122 122),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z471,Z4146,Z471,Z471⟩,⟨Z1480,Z5202,Z1480,Z1480⟩,⟨(R u112 Z2285 112),(R Z6701 u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,Z7466,Z3234,Z3234⟩⟩,⟨⟨Z705,Z4344,Z705,Z705⟩,⟨(R u32 Z1639 32),Z5480,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2404 48),(R Z7050 u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3467,Z7553,Z3467,Z3467⟩⟩,⟨⟨(R u68 Z1029 68),Z4540,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1931,Z5786,Z1931,Z1931⟩,⟨(R Z2676 u115 115),Z7157,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3697,(R (R Z7642 u85 85) u89 89),Z3697,Z3697⟩⟩,⟨⟨(R u96 Z1244 96),Z4710,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,(R (R Z6449 u85 85) u89 89),Z2084,Z2084⟩,⟨Z3006,Z7265,Z3006,Z3006⟩,⟨Z3881,(R Z7739 u99 99),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3886,Z7747,(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4726,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2110,(R (R Z6457 u85 85) u99 99),Z2110,Z2110⟩,⟨Z3028,Z7276,Z3028,Z3028⟩⟩,⟨⟨(R Z482 u9 9),Z4164,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1486,Z5216,Z1486,Z1486⟩,⟨Z2300,(R Z6889 u85 85),Z2300,Z2300⟩,⟨Z3252,Z7473,Z3252,Z3252⟩⟩,⟨⟨Z716,Z4358,Z716,Z716⟩,⟨(R u96 Z1646 96),Z5494,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),(R Z7073 u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3495,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3495,Z3495⟩⟩,⟨⟨(R Z1037 u83 83),Z4558,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1951,Z5866,Z1951,Z1951⟩,⟨(R u49 Z2694 49),Z7168,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3706,(R (R Z7649 u85 85) u122 122),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z267,Z4018,(R Z7780 u99 99),Z267⟩,⟨Z1333,Z4954,Z1333,Z1333⟩,⟨Z2169,(R (R Z6497 u89 89) u99 99),Z2169,Z2169⟩,⟨Z3078,Z7410,Z3078,Z3078⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4210,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5357,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(R Z6914 u122 122),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7498 u83 83) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z764,Z4410,Z764,Z764⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5611,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2460 48),(R Z7097 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3555,(R (R (R Z7585 u83 83) u89 89) u122 122),Z3555,Z3555⟩⟩,⟨⟨(R u118 Z1134 118),Z4598,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1989,(R Z6182 u83 83),Z1989,Z1989⟩,⟨Z2795,(R Z7204 u89 89),Z2795,Z2795⟩,⟨Z3764,(R Z7672 u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4062,Z7813,(R u3 Z317 3)⟩,⟨(R u75 Z1405 75),Z5011,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2214 u11 11),(R Z6557 u122 122),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3131 u57 57),(R Z7427 u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u68 Z606 68),Z4248,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u32 Z1573 32),Z5402,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,(R Z6969 u83 83),Z2346,Z2346⟩,⟨Z3395,(R Z7516 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4462,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z5665,Z1821,Z1821⟩,⟨(R u112 Z2484 112),(R (R Z7115 u85 85) u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3618,(R Z7605 u83 83),Z3618,Z3618⟩⟩,⟨⟨Z1172,Z4640,Z1172,Z1172⟩,⟨(R Z2026 u99 99),Z6347,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R Z2862 u54 54),(R Z7225 u83 83),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3832,(R (R Z7698 u89 89) u99 99),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z380 68),Z4106,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1446 96),Z5122,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6616,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),Z7451,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4302,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z5454,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R (R Z7006 u99 99) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3451,(R Z7537 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u3 Z953 3),Z4510,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1885,Z5742,Z1885,Z1885⟩,⟨Z2628,(R Z7138 u99 99),Z2628,Z2628⟩,⟨Z3666,(R Z7629 u83 83),Z3666,Z3666⟩⟩,⟨⟨(R u32 Z1216 32),Z4676,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R (R Z6401 u83 83) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),(R Z7247 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3869,(R Z7721 u89 89),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3982,Z7757,(R u68 Z185 68)⟩,⟨Z1307,Z4736,Z1307,Z1307⟩,⟨(R Z2135 u73 73),(R Z6464 u85 85),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3035,(R Z7287 u122 122),Z3035,Z3035⟩⟩,⟨⟨Z498,Z4174,Z498,Z498⟩,⟨Z1508,Z5236,Z1508,Z1508⟩,⟨Z2304,Z6895,Z2304,Z2304⟩,⟨Z3258,Z7484,Z3258,Z3258⟩⟩,⟨⟨Z720,Z4374,Z720,Z720⟩,⟨(R u96 Z1651 96),Z5547,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z7078,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3512,(R (R Z7571 u83 83) u85 85),Z3512,Z3512⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4566,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u118 Z1956 118),Z6088,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2771 118),(R Z7189 u83 83),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3721,(R (R Z7654 u85 85) u99 99),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z287,Z4026,(R Z7785 u99 99),Z287⟩,⟨(R (R Z1355 u89 89) u122 122),Z4980,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R Z2183 u122 122),(R Z6509 u89 89),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3099 u122 122),(R (R Z7414 u83 83) u99 99),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4218,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5372,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,Z6945,Z2333,Z2333⟩,⟨Z3328,(R (R Z7503 u85 85) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u75 Z768 75),Z4426,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1752,Z5636,Z1752,Z1752⟩,⟨(R u48 Z2469 48),(R Z7101 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3561,(R Z7589 u83 83),Z3561,Z3561⟩⟩,⟨⟨(R u118 Z1140 118),Z4610,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1999,Z6205,Z1999,Z1999⟩,⟨Z2807,Z7208,Z2807,Z2807⟩,⟨Z3771,(R Z7683 u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z335,Z4070,Z7821,Z335⟩,⟨(R u32 Z1418 32),Z5020,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,(R Z6571 u99 99),Z2227,Z2227⟩,⟨Z3137,(R Z7434 u89 89),Z3137,Z3137⟩⟩,⟨⟨Z622,Z4262,Z622,Z622⟩,⟨(R u32 Z1577 32),Z5411,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),(R Z6978 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3417,(R Z7521 u89 89),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4478,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u4 4),Z5679,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2509 113),(R Z7120 u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R Z7610 u83 83),Z3633,Z3633⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4650,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2030,(R Z6357 u89 89),Z2030,Z2030⟩,⟨(R u118 Z2867 118),(R Z7230 u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3852,(R (R Z7703 u89 89) u99 99),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u68 Z386 68),Z4122,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1456 96),Z5173,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R Z6641 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3194,(R Z7455 u99 99),Z3194,Z3194⟩⟩,⟨⟨Z693,Z4318,Z693,Z693⟩,⟨Z1624,Z5466,Z1624,Z1624⟩,⟨(R u112 Z2388 112),Z7025,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3456,Z7544,Z3456,Z3456⟩⟩,⟨⟨Z991,Z4522,Z991,Z991⟩,⟨Z1899,Z5746,Z1899,Z1899⟩,⟨Z2648,(R Z7143 u99 99),Z2648,Z2648⟩,⟨Z3672,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3672,Z3672⟩⟩,⟨⟨(R u96 Z1229 96),Z4690,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6412 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,(R Z7254 u122 122),Z2965,Z2965⟩,⟨Z3874,(R (R Z7731 u89 89) u122 122),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3994,(R Z7770 u99 99),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1313,Z4769,Z1313,Z1313⟩,⟨Z2144,(R Z6472 u85 85),Z2144,Z2144⟩,⟨(R Z3049 u115 115),(R Z7398 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4190,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5242,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2313,Z6903,Z2313,Z2313⟩,⟨Z3262,(R (R Z7489 u83 83) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R Z745 u11 11),Z4390,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1656 96),Z5565,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R Z7083 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3521,(R (R Z7576 u83 83) u85 85),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4576,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u118 Z1962 118),(R Z6121 u85 85),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2780 118),(R Z7193 u99 99),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3737,(R (R Z7659 u85 85) u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4038,(R (R Z7795 u99 99) u122 122),(R (R Z294 u66 66) u69 69)⟩,⟨Z1360,Z4985,Z1360,Z1360⟩,⟨(R Z2187 u122 122),(R Z6525 u89 89),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3104 u122 122),(R Z7419 u83 83),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4226,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1556 96),Z5381,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2337,(R (R Z6959 u83 83) u85 85),Z2337,Z2337⟩,⟨Z3337,(R Z7508 u85 85),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4440,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u66 66),Z5644,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2474 112),(R Z7106 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3589,(R Z7595 u83 83),Z3589,Z3589⟩⟩,⟨⟨Z1149,Z4622,Z1149,Z1149⟩,⟨Z2007,(R Z6304 u85 85),Z2007,Z2007⟩,⟨Z2823,Z7214,Z2823,Z2823⟩,⟨Z3823,(R (R Z7688 u89 89) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4082,(R Z7837 u122 122),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1425 32),Z5060,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2236 u99 99),(R Z6588 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3152 u117 117),(R Z7438 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4278,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5436,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),(R Z6985 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,Z7527,Z3433,Z3433⟩⟩,⟨⟨(R Z930 u66 66),Z4488,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u68 Z1859 68),Z5701,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2520 113),(R Z7126 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3642,(R (R Z7615 u83 83) u122 122),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4658,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),(R Z6368 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2873,(R Z7237 u85 85),Z2873,Z2873⟩,⟨Z3858,(R Z7708 u89 89),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z398 68),Z4134,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1466,Z5194,Z1466,Z1466⟩,⟨(R u112 Z2279 112),Z6672,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3222,(R Z7460 u99 99),Z3222,Z3222⟩⟩,⟨⟨Z702,Z4334,Z702,Z702⟩,⟨(R u32 Z1631 32),Z5474,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2401,(R Z7044 u99 99),Z2401,Z2401⟩,⟨Z3463,(R Z7549 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R Z1015 u4 4),Z4534,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1924,Z5764,Z1924,Z1924⟩,⟨Z2673,Z7151,Z2673,Z2673⟩,⟨Z3680,(R (R Z7639 u85 85) u89 89),Z3680,Z3680⟩⟩,⟨⟨(R u96 Z1238 96),Z4700,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z6428 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7262 u99 99) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3878,(R Z7735 u99 99),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z4008,(R Z7775 u99 99),Z247⟩,⟨Z1317,Z4940,Z1317,Z1317⟩,⟨Z2158,(R Z6485 u85 85),Z2158,Z2158⟩,⟨Z3054,Z7403,Z3054,Z3054⟩⟩,⟨⟨(R u75 Z544 75),Z4198,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1522 32),Z5347,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,Z6907,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7493 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z749 u11 11),Z4398,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5598,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2437 112),Z7089,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3533,(R (R Z7580 u83 83) u89 89),Z3533,Z3533⟩⟩,⟨⟨Z1100,Z4588,Z1100,Z1100⟩,⟨(R u118 Z1969 118),(R Z6136 u99 99),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7199 u122 122),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3760,(R Z7665 u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z300,Z4052,Z7801,Z300⟩,⟨Z1375,Z4996,Z1375,Z1375⟩,⟨Z2206,Z6540,Z2206,Z2206⟩,⟨Z3114,(R (R Z7423 u85 85) u89 89),Z3114,Z3114⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4236,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1560 96),Z5385,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,(R Z6963 u83 83),Z2342,Z2342⟩,⟨Z3380,(R Z7512 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4450,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1774 3),Z5654,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2478 112),(R Z7110 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3614,(R (R Z7601 u83 83) u99 99),Z3614,Z3614⟩⟩,⟨⟨Z1160,Z4630,Z1160,Z1160⟩,⟨Z2019,(R Z6315 u99 99),Z2019,Z2019⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7219 u83 83),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3828,(R (R Z7694 u89 89) u122 122),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z375 u4 4),Z4096,(R Z7852 u122 122),(R Z375 u4 4)⟩,⟨(R u32 Z1432 32),Z5095,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R Z6600 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3157 u117 117),(R Z7444 u99 99),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z660,Z4290,Z660,Z660⟩,⟨(R u96 Z1601 96),Z5445,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R Z6992 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3439,(R Z7532 u99 99),Z3439,Z3439⟩⟩,⟨⟨(R Z934 u66 66),Z4496,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1865 u99 99),Z5719,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2552 113),Z7131,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3656,(R (R Z7620 u83 83) u122 122),Z3656,Z3656⟩⟩,⟨⟨(R u32 Z1209 32),Z4666,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z6388,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2882 118),(R Z7241 u89 89),(R u118 Z2882 118),(R u118 Z2882 118)⟩,⟨Z3862,(R Z7716 u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z472,Z4150,Z472,Z472⟩,⟨Z1481,Z5209,Z1481,Z1481⟩,⟨(R u112 Z2286 112),(R Z6703 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3235,Z7467,Z3235,Z3235⟩⟩,⟨⟨Z706,Z4346,Z706,Z706⟩,⟨(R u32 Z1642 32),Z5488,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z7068,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3488,(R Z7561 u122 122),Z3488,Z3488⟩⟩,⟨⟨Z1030,Z4542,Z1030,Z1030⟩,⟨Z1942,Z5787,Z1942,Z1942⟩,⟨(R Z2677 u115 115),Z7159,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3699,(R (R Z7643 u85 85) u99 99),Z3699,Z3699⟩⟩,⟨⟨(R u96 Z1245 96),Z4714,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6450 u85 85) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3009,(R Z7269 u122 122),Z3009,Z3009⟩,⟨Z3882,(R Z7740 u99 99),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3974,Z7752,(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4730,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u73 73),(R (R Z6460 u85 85) u99 99),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3029,Z7279,Z3029,Z3029⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4166,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1489,Z5217,Z1489,Z1489⟩,⟨Z2301,(R Z6890 u89 89),Z2301,Z2301⟩,⟨Z3254,Z7475,Z3254,Z3254⟩⟩,⟨⟨Z717,Z4362,Z717,Z717⟩,⟨(R u96 Z1647 96),Z5498,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),Z7074,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3496,(R (R Z7568 u83 83) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z1044,Z4560,Z1044,Z1044⟩,⟨(R u118 Z1953 118),Z5867,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u49 Z2698 49),Z7169,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3708,(R Z7651 u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4020,(R Z7781 u99 99),(R (R Z268 u2 2) u5 5)⟩,⟨Z1347,Z4959,Z1347,Z1347⟩,⟨Z2171,(R (R Z6498 u89 89) u99 99),Z2171,Z2171⟩,⟨Z3086,(R (R Z7411 u83 83) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4212,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5363,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,Z6915,Z2330,Z2330⟩,⟨Z3318,(R Z7499 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z765,Z4414,Z765,Z765⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5616,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z7098 u83 83) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3557,(R (R Z7586 u83 83) u89 89),Z3557,Z3557⟩⟩,⟨⟨(R u118 Z1137 118),Z4602,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1990,(R Z6185 u85 85),Z1990,Z1990⟩,⟨Z2796,Z7205,Z2796,Z2796⟩,⟨Z3765,(R Z7674 u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4064,(R Z7815 u122 122),(R u3 Z318 3)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5014,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2218,Z6561,Z2218,Z2218⟩,⟨Z3132,(R Z7430 u85 85),Z3132,Z3132⟩⟩,⟨⟨(R u68 Z611 68),Z4250,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1574 32),Z5403,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2347,(R Z6970 u83 83),Z2347,Z2347⟩,⟨Z3397,(R Z7518 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z883,Z4466,Z883,Z883⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨(R u112 Z2487 112),(R Z7117 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3619,(R Z7606 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z1173,Z4642,Z1173,Z1173⟩,⟨Z2027,Z6348,Z2027,Z2027⟩,⟨(R Z2864 u54 54),(R (R Z7227 u85 85) u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3842,(R (R Z7699 u89 89) u99 99),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z382,Z4110,Z382,Z382⟩,⟨(R u96 Z1450 96),Z5158,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R Z6620 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u54 54),Z7452,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z671,Z4306,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5455,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R Z7008 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3452,Z7539,Z3452,Z3452⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4514,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5743,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2645,(R Z7139 u99 99),Z2645,Z2645⟩,⟨Z3668,(R (R Z7630 u83 83) u122 122),Z3668,Z3668⟩⟩,⟨⟨(R u32 Z1218 32),Z4678,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R (R Z6402 u83 83) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R Z7248 u99 99),Z2958,Z2958⟩,⟨Z3870,(R (R Z7727 u89 89) u122 122),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3984,(R Z7763 u122 122),(R u68 Z186 68)⟩,⟨Z1309,Z4737,Z1309,Z1309⟩,⟨Z2136,(R Z6465 u85 85),Z2136,Z2136⟩,⟨Z3044,Z7288,Z3044,Z3044⟩⟩,⟨⟨Z501,Z4178,Z501,Z501⟩,⟨(R (R Z1513 u85 85) u89 89),Z5237,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2306,Z6897,Z2306,Z2306⟩,⟨Z3259,Z7485,Z3259,Z3259⟩⟩,⟨⟨Z721,Z4378,Z721,Z721⟩,⟨(R u96 Z1652 96),Z5550,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z7080,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3514,(R (R Z7572 u83 83) u85 85),Z3514,Z3514⟩⟩,⟨⟨(R Z1064 u17 17),Z4570,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1957,Z6111,Z1957,Z1957⟩,⟨(R u118 Z2774 118),(R Z7190 u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3724,(R (R Z7656 u85 85) u99 99),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z288,Z4030,(R (R Z7791 u99 99) u122 122),Z288⟩,⟨(R (R Z1356 u89 89) u122 122),Z4981,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2184,(R Z6517 u89 89),Z2184,Z2184⟩,⟨(R Z3100 u122 122),(R Z7415 u83 83),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z565,Z4220,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5375,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2334,(R Z6948 u89 89),Z2334,Z2334⟩,⟨Z3331,(R Z7504 u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u75 Z769 75),Z4430,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1759,Z5637,Z1759,Z1759⟩,⟨(R u48 Z2471 48),(R Z7103 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,(R Z7590 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R u118 Z1141 118),Z4614,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2001,Z6209,Z2001,Z2001⟩,⟨(R Z2810 u51 51),Z7211,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3773,(R Z7684 u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z336,Z4074,Z7828,Z336⟩,⟨(R u32 Z1419 32),Z5028,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2228 75),(R Z6572 u99 99),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3138,(R (R Z7435 u89 89) u99 99),Z3138,Z3138⟩⟩,⟨⟨Z628,Z4266,Z628,Z628⟩,⟨(R u32 Z1578 32),Z5432,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),(R Z6981 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3418,(R Z7522 u99 99),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4482,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1856,Z5692,Z1856,Z1856⟩,⟨(R u113 Z2510 113),(R Z7121 u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,(R Z7611 u83 83),Z3637,Z3637⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4652,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),(R Z6359 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2869 118),(R Z7231 u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3854,(R (R Z7704 u89 89) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z389,Z4124,Z389,Z389⟩,⟨(R u96 Z1457 96),Z5176,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R Z6644 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3204 118),(R Z7457 u99 99),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z694,Z4322,Z694,Z694⟩,⟨(R u32 Z1627 32),Z5467,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),(R Z7034 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3458,Z7545,Z3458,Z3458⟩⟩,⟨⟨Z993,Z4526,Z993,Z993⟩,⟨(R (R Z1920 u69 69) u117 117),Z5748,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7145,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3674,(R (R Z7635 u85 85) u89 89),Z3674,Z3674⟩⟩,⟨⟨(R u96 Z1232 96),Z4694,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R (R Z6416 u83 83) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7257 u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3875,(R Z7732 u89 89),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3998,(R Z7772 u99 99),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1314,Z4922,Z1314,Z1314⟩,⟨Z2145,(R Z6480 u85 85),Z2145,Z2145⟩,⟨(R Z3050 u115 115),(R Z7399 u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z508 u73 73),Z4192,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1519,Z5331,Z1519,Z1519⟩,⟨Z2314,(R Z6904 u83 83),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7490 u83 83) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z746 u11 11),Z4392,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1658 96),Z5587,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R Z7084 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3522,(R (R Z7577 u83 83) u85 85),Z3522,Z3522⟩⟩,⟨⟨Z1095,Z4578,Z1095,Z1095⟩,⟨(R u118 Z1966 118),(R Z6127 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7195,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3756,(R Z7660 u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4042,(R Z7796 u99 99),(R (R Z295 u66 66) u69 69)⟩,⟨Z1362,Z4990,Z1362,Z1362⟩,⟨(R Z2188 u122 122),(R Z6529 u89 89),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3105,(R (R Z7420 u83 83) u122 122),Z3105,Z3105⟩⟩,⟨⟨(R Z591 u4 4),Z4228,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1557 96),Z5382,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,(R (R Z6960 u83 83) u89 89),Z2338,Z2338⟩,⟨Z3339,(R (R Z7509 u85 85) u122 122),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4442,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u66 66),Z5645,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2475 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3591,(R Z7596 u83 83),Z3591,Z3591⟩⟩,⟨⟨Z1151,Z4624,Z1151,Z1151⟩,⟨Z2013,(R Z6307 u89 89),Z2013,Z2013⟩,⟨Z2833,(R (R Z7215 u83 83) u85 85),Z2833,Z2833⟩,⟨Z3824,(R Z7689 u89 89),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4090,Z7838,(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z5090,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,(R (R Z6590 u99 99) u122 122),Z2242,Z2242⟩,⟨(R Z3153 u117 117),(R (R Z7441 u89 89) u122 122),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z647,Z4282,Z647,Z647⟩,⟨(R u32 Z1582 32),Z5437,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z6986 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R Z7528 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z931,Z4490,Z931,Z931⟩,⟨(R u68 Z1860 68),Z5711,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z7127 u89 89),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3644,(R Z7616 u83 83),Z3644,Z3644⟩⟩,⟨⟨Z1201,Z4660,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z6372,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2876,(R Z7238 u89 89),Z2876,Z2876⟩,⟨Z3859,(R (R Z7709 u89 89) u122 122),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z403,Z4138,Z403,Z403⟩,⟨Z1471,Z5198,Z1471,Z1471⟩,⟨(R u112 Z2280 112),Z6696,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3232,Z7464,Z3232,Z3232⟩⟩,⟨⟨Z703,Z4338,Z703,Z703⟩,⟨(R u32 Z1634 32),Z5475,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2402 48),Z7046,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3464,Z7550,Z3464,Z3464⟩⟩,⟨⟨(R u68 Z1027 68),Z4536,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1925,Z5767,Z1925,Z1925⟩,⟨Z2674,Z7154,Z2674,Z2674⟩,⟨Z3682,(R (R (R Z7640 u85 85) u89 89) u122 122),Z3682,Z3682⟩⟩,⟨⟨(R u96 Z1241 96),Z4702,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2079,(R Z6436 u83 83),Z2079,Z2079⟩,⟨Z2999,(R Z7263 u99 99),Z2999,Z2999⟩,⟨Z3879,(R Z7737 u99 99),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z4010,(R Z7776 u99 99),Z261⟩,⟨Z1322,Z4946,Z1322,Z1322⟩,⟨Z2164,(R Z6488 u85 85),Z2164,Z2164⟩,⟨Z3074,Z7404,Z3074,Z3074⟩⟩,⟨⟨(R u75 Z545 75),Z4200,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1523 32),Z5351,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,(R Z6908 u99 99),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7494 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 Z761 75),Z4402,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨Z2453,Z7091,Z2453,Z2453⟩,⟨Z3540,(R (R Z7581 u83 83) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z1101,Z4590,Z1101,Z1101⟩,⟨(R u118 Z1970 118),Z6155,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7200,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3761,(R Z7666 u85 85),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z308,Z4054,Z7802,Z308⟩,⟨Z1378,Z4997,Z1378,Z1378⟩,⟨(R Z2211 u11 11),Z6541,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3115,(R Z7424 u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4238,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1561 96),Z5389,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2343,(R Z6964 u83 83),Z2343,Z2343⟩,⟨Z3392,(R (R Z7513 u89 89) u99 99),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4452,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u3 Z1783 3),Z5656,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2479 112),(R Z7111 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3615,(R (R (R Z7602 u83 83) u99 99) u122 122),Z3615,Z3615⟩⟩,⟨⟨Z1161,Z4632,Z1161,Z1161⟩,⟨Z2023,Z6320,Z2023,Z2023⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7220 u83 83),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3829,(R Z7695 u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z377,Z4098,Z377,Z377⟩,⟨(R u96 Z1440 96),Z5096,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6604,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,Z7445,Z3158,Z3158⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4294,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z5447,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),Z6994,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3446,(R Z7533 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z941,Z4498,Z941,Z941⟩,⟨Z1871,Z5724,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7133,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3660,(R Z7621 u83 83),Z3660,Z3660⟩⟩,⟨⟨(R u32 Z1210 32),Z4670,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),(R Z6389 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2891,(R Z7242 u89 89),Z2891,Z2891⟩,⟨Z3863,(R Z7717 u89 89),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z475,Z4154,Z475,Z475⟩,⟨Z1483,Z5212,Z1483,Z1483⟩,⟨(R u112 Z2287 112),Z6886,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,Z7470,Z3236,Z3236⟩⟩,⟨⟨Z707,Z4350,Z707,Z707⟩,⟨(R u96 Z1643 96),Z5489,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),(R Z7069 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3489,Z7562,Z3489,Z3489⟩⟩,⟨⟨(R u68 Z1031 68),Z4546,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z1945 u54 54),Z5797,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2678 u115 115),(R Z7160 u122 122),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3701,(R Z7644 u85 85),Z3701,Z3701⟩⟩,⟨⟨(R u96 Z1247 96),Z4718,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6452 u85 85) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7270,Z3018,Z3018⟩,⟨Z3883,Z7741,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3976,Z7753,(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4732,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2133 u73 73),(R Z6461 u85 85),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3031,(R Z7280 u122 122),Z3031,Z3031⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4170,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1490,Z5219,Z1490,Z1490⟩,⟨Z2302,(R Z6892 u99 99),Z2302,Z2302⟩,⟨Z3255,(R Z7476 u122 122),Z3255,Z3255⟩⟩,⟨⟨Z718,Z4366,Z718,Z718⟩,⟨(R u96 Z1648 96),Z5502,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z7075,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,(R (R (R Z7569 u83 83) u85 85) u99 99),Z3500,Z3500⟩⟩,⟨⟨Z1046,Z4562,Z1046,Z1046⟩,⟨Z1954,Z6061,Z1954,Z1954⟩,⟨(R u49 Z2699 49),(R Z7170 u122 122),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3716,(R (R Z7652 u85 85) u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4022,(R Z7783 u99 99),(R (R Z270 u2 2) u5 5)⟩,⟨Z1350,Z4960,Z1350,Z1350⟩,⟨Z2177,(R (R Z6499 u89 89) u99 99),Z2177,Z2177⟩,⟨Z3087,(R (R Z7412 u83 83) u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4214,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1534 32),Z5368,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2331,(R Z6935 u89 89),Z2331,Z2331⟩,⟨Z3322,(R (R Z7501 u85 85) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z766,Z4418,Z766,Z766⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5619,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2464 48),(R Z7099 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3559,(R (R Z7587 u83 83) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z1138,Z4604,Z1138,Z1138⟩,⟨Z1993,Z6193,Z1993,Z1993⟩,⟨Z2797,(R Z7206 u99 99),Z2797,Z2797⟩,⟨Z3767,(R Z7676 u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z320,Z4066,Z7817,Z320⟩,⟨Z1413,Z5015,Z1413,Z1413⟩,⟨(R u75 Z2219 75),Z6568,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3134,(R (R Z7431 u85 85) u122 122),Z3134,Z3134⟩⟩,⟨⟨Z618,Z4254,Z618,Z618⟩,⟨(R u32 Z1575 32),Z5407,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,(R (R Z6971 u85 85) u89 89),Z2348,Z2348⟩,⟨Z3399,(R (R Z7519 u89 89) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z894,Z4470,Z894,Z894⟩,⟨Z1826,Z5667,Z1826,Z1826⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7118 u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3620,(R Z7608 u83 83),Z3620,Z3620⟩⟩,⟨⟨Z1184,Z4646,Z1184,Z1184⟩,⟨(R Z2028 u99 99),(R Z6352 u83 83),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2865,(R Z7228 u85 85),Z2865,Z2865⟩,⟨Z3847,(R (R Z7701 u89 89) u99 99),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z383,Z4114,Z383,Z383⟩,⟨(R u96 Z1451 96),Z5160,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6624,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u118 Z3192 118),(R Z7453 u99 99),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z676,Z4310,Z676,Z676⟩,⟨(R u96 Z1607 96),Z5458,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),Z7014,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3454,Z7542,Z3454,Z3454⟩⟩,⟨⟨Z989,Z4516,Z989,Z989⟩,⟨(R (R Z1896 u5 5) u33 33),Z5744,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2646,(R Z7141 u99 99),Z2646,Z2646⟩,⟨Z3670,(R (R Z7631 u83 83) u122 122),Z3670,Z3670⟩⟩,⟨⟨(R u32 Z1219 32),Z4682,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R (R Z6404 u83 83) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,Z7249,Z2959,Z2959⟩,⟨Z3872,(R Z7728 u89 89),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3986,Z7768,(R u68 Z187 68)⟩,⟨Z1310,Z4740,Z1310,Z1310⟩,⟨Z2138,(R Z6468 u85 85),Z2138,Z2138⟩,⟨(R Z3046 u115 115),(R Z7290 u122 122),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z504,Z4182,Z504,Z504⟩,⟨(R (R Z1514 u85 85) u89 89),Z5239,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2310,(R Z6898 u122 122),Z2310,Z2310⟩,⟨Z3260,(R Z7487 u122 122),Z3260,Z3260⟩⟩,⟨⟨Z723,Z4382,Z723,Z723⟩,⟨(R u96 Z1653 96),Z5555,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z7081,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3515,(R (R Z7574 u83 83) u85 85),Z3515,Z3515⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4572,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u118 Z1958 118),Z6115,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2775 118),(R Z7191 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3733,(R (R (R Z7657 u85 85) u99 99) u122 122),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z289,Z4032,(R Z7792 u99 99),Z289⟩,⟨(R (R Z1357 u89 89) u122 122),Z4982,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R Z2185 u122 122),(R Z6519 u89 89),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3101 u122 122),(R Z7416 u83 83),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4222,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u96 Z1548 96),Z5376,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,(R Z6950 u99 99),Z2335,Z2335⟩,⟨Z3333,(R Z7505 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z774,Z4434,Z774,Z774⟩,⟨(R Z1760 u66 66),Z5638,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2472 112),(R (R Z7104 u83 83) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3566,(R Z7593 u83 83),Z3566,Z3566⟩⟩,⟨⟨(R Z1142 u85 85),Z4618,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2002,(R Z6221 u122 122),Z2002,Z2002⟩,⟨Z2821,(R Z7212 u122 122),Z2821,Z2821⟩,⟨Z3774,(R (R Z7685 u85 85) u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z346,Z4078,(R Z7831 u122 122),Z346⟩,⟨(R u32 Z1420 32),Z5041,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2231 75),(R Z6574 u99 99),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3141,(R Z7436 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z634,Z4270,Z634,Z634⟩,⟨(R u32 Z1579 32),Z5433,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),(R (R Z6983 u89 89) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3420,Z7523,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4484,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u68 Z1857 68),Z5693,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2518 113),(R Z7124 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3639,(R Z7612 u83 83),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4654,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),Z6361,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2870 118),(R Z7234 u85 85),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3855,(R Z7705 u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4126,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1458 96),Z5177,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6660,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u122 122),(R (R Z7458 u99 99) u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z695,Z4326,Z695,Z695⟩,⟨(R u32 Z1629 32),Z5468,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),(R Z7035 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,Z7546,Z3460,Z3460⟩⟩,⟨⟨(R Z1010 u4 4),Z4528,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5750,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2671,Z7146,Z2671,Z2671⟩,⟨Z3675,(R (R Z7636 u85 85) u89 89),Z3675,Z3675⟩⟩,⟨⟨(R u96 Z1235 96),Z4696,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R Z6420 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7258 u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3876,(R Z7733 u99 99),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4002,(R (R Z7773 u99 99) u122 122),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1315,Z4923,Z1315,Z1315⟩,⟨Z2146,(R (R Z6481 u85 85) u122 122),Z2146,Z2146⟩,⟨(R Z3051 u115 115),(R Z7400 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4194,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1520 32),Z5342,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,(R Z6905 u85 85),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7491 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z747 u11 11),Z4394,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5588,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2435 112),(R Z7086 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3524,(R (R Z7578 u83 83) u89 89),Z3524,Z3524⟩⟩,⟨⟨Z1096,Z4582,Z1096,Z1096⟩,⟨(R u118 Z1967 118),(R Z6133 u99 99),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7196,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3758,(R Z7663 u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4046,Z7799,(R (R Z296 u66 66) u69 69)⟩,⟨Z1371,Z4991,Z1371,Z1371⟩,⟨Z2189,(R Z6532 u89 89),Z2189,Z2189⟩,⟨Z3108,(R Z7421 u83 83),Z3108,Z3108⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4230,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1558 96),Z5383,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,(R Z6961 u83 83),Z2340,Z2340⟩,⟨Z3372,(R Z7510 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4444,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5646,Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z7108 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3595,(R (R Z7597 u83 83) u99 99),Z3595,Z3595⟩⟩,⟨⟨Z1154,Z4626,Z1154,Z1154⟩,⟨Z2017,(R Z6308 u89 89),Z2017,Z2017⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7216 u83 83) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3826,(R Z7690 u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4092,(R Z7850 u122 122),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z5092,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),(R Z6595 u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3155 u117 117),(R Z7442 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z648,Z4286,Z648,Z648⟩,⟨(R u96 Z1599 96),Z5442,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R (R Z6989 u89 89) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3436,Z7529,Z3436,Z3436⟩⟩,⟨⟨(R Z932 u66 66),Z4492,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u68 Z1863 68),Z5714,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7128 u99 99),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3649,(R Z7617 u83 83),Z3649,Z3649⟩⟩,⟨⟨(R u32 Z1203 32),Z4662,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z6373,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2878 118),(R (R Z7239 u89 89) u99 99),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3860,(R Z7711 u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z459,Z4142,Z459,Z459⟩,⟨Z1477,Z5200,Z1477,Z1477⟩,⟨(R u112 Z2281 112),Z6700,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3233,(R Z7465 u122 122),Z3233,Z3233⟩⟩,⟨⟨Z704,Z4342,Z704,Z704⟩,⟨(R u32 Z1638 32),Z5476,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2403 48),Z7049,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3465,Z7551,Z3465,Z3465⟩⟩,⟨⟨Z1028,Z4538,Z1028,Z1028⟩,⟨Z1929,Z5768,Z1929,Z1929⟩,⟨(R Z2675 u115 115),(R Z7155 u122 122),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3684,(R (R Z7641 u85 85) u89 89),Z3684,Z3684⟩⟩,⟨⟨(R u96 Z1242 96),Z4706,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R (R Z6438 u83 83) u122 122),Z2083,Z2083⟩,⟨Z3005,(R Z7264 u99 99),Z3005,Z3005⟩,⟨Z3880,(R (R Z7738 u99 99) u122 122),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z4012,(R Z7778 u99 99),Z262⟩,⟨Z1327,Z4951,Z1327,Z1327⟩,⟨Z2166,(R Z6489 u85 85),Z2166,Z2166⟩,⟨Z3075,Z7405,Z3075,Z3075⟩⟩,⟨⟨(R u75 Z548 75),Z4202,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1530 32),Z5352,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,Z6911,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7495 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 Z762 75),Z4404,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1723,Z5603,Z1723,Z1723⟩,⟨(R u48 Z2456 48),(R (R Z7095 u83 83) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3543,(R (R Z7582 u83 83) u89 89),Z3543,Z3543⟩⟩,⟨⟨(R Z1121 u54 54),Z4592,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1972,(R Z6159 u122 122),Z1972,Z1972⟩,⟨Z2787,(R Z7202 u83 83),Z2787,Z2787⟩,⟨Z3762,(R Z7669 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z309,Z4056,Z7804,Z309⟩,⟨(R Z1385 u11 11),Z5001,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2212 u11 11),Z6543,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3121,(R (R Z7425 u85 85) u99 99),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z601 75),Z4242,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1570,Z5397,Z1570,Z1570⟩,⟨Z2344,(R Z6967 u83 83),Z2344,Z2344⟩,⟨Z3393,(R Z7514 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4454,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5657,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z7112 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R (R Z7603 u83 83) u99 99),Z3616,Z3616⟩⟩,⟨⟨Z1164,Z4634,Z1164,Z1164⟩,⟨(R Z2024 u99 99),Z6324,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2840,(R Z7223 u83 83),Z2840,Z2840⟩,⟨Z3830,(R Z7696 u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4102,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1444 96),Z5101,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6608,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3180 u54 54),Z7446,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4296,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),Z5449,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R Z7001 u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3447,(R Z7535 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u3 Z942 3),Z4502,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1873,Z5737,Z1873,Z1873⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7135,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3661,(R (R Z7627 u83 83) u122 122),Z3661,Z3661⟩⟩,⟨⟨(R u32 Z1212 32),Z4672,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R Z6391 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),(R Z7244 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3866,(R Z7719 u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z478,Z4158,Z478,Z478⟩,⟨Z1484,Z5213,Z1484,Z1484⟩,⟨Z2292,Z6887,Z2292,Z2292⟩,⟨Z3248,(R Z7471 u122 122),Z3248,Z3248⟩⟩,⟨⟨Z714,Z4352,Z714,Z714⟩,⟨(R u96 Z1644 96),Z5492,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R Z7070 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3491,Z7563,Z3491,Z3491⟩⟩,⟨⟨(R u68 Z1034 68),Z4550,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R Z1948 u54 54),Z5800,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2692 49),Z7161,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3703,(R Z7645 u85 85),Z3703,Z3703⟩⟩,⟨⟨Z1250,Z4720,Z1250,Z1250⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6453 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7272,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3884,(R Z7745 u122 122),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37711 ok37711)
