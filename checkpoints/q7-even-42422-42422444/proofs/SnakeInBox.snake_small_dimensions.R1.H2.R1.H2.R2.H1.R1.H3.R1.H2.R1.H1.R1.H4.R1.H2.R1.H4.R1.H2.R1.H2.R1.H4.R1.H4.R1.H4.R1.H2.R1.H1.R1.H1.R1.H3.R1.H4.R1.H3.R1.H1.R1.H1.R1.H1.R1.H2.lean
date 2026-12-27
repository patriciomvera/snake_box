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
private def s12548 : Store4 := (node (node (node (node (node (lf 581647) (lf 14027448465) (lf 86871082516496) (lf 1107966880113049620)) (node (lf 121508719730843) (lf 14967038111) (lf 9298086850338686091310) (lf 1125990074983792676)) (node (lf 16040452239) (lf 139654554370230) (lf 8657649734) (lf 135247850012714)) (node (lf 12684992669) (lf 3277107) (lf 78070291972110) (lf 1126035154961088586))) (node (node (lf 112161729937549) (lf 65426781003847) (lf 102266258800686) (lf 84667093303322)) (node (lf 270353) (lf 2900074) (lf 88520216051726) (lf 1044925280483360804)) (node (lf 1482805) (lf 14020102025499227422780) (lf 1157562558757945448) (lf 5503533106)) (node (lf 96718788214909369626001440) (lf 3293515) (lf 78070023749646) (lf 96718788214909369626001440))) (node (node (lf 11879456909) (lf 51133398278219) (lf 6420178589958019465240) (lf 84667361968154)) (node (lf 1491118) (lf 7181262891) (lf 90164517175329) (lf 127550328553514)) (node (lf 16577454263) (lf 2105593) (lf 76971317280780) (lf 4966629444)) (node (lf 47834058006599) (lf 3514795) (lf 8781695092272004923406) (lf 47834058006599))) (node (node (lf 1253525) (lf 6241755165) (lf 7379508364282998194206) (lf 90163309264932)) (node (lf 1417261) (lf 139654017433774) (lf 141303216980010) (lf 137447141326890)) (node (lf 94905178124558541550665754) (lf 3522847) (lf 666610815679496206) (lf 135247849668678)) (node (lf 12249052440094493409292) (lf 3252619) (lf 1071938082556952596) (lf 12249052440094493409292)))) (node (node (node (lf 13490266257) (lf 185823237144659) (lf 95667712540696) (lf 1125981278891032596)) (node (lf 8117288054694580748428) (lf 106390194915959185433296928) (lf 9298140900131284402234) (lf 1071946878650187812)) (node (lf 11879702701) (lf 1153058410315055288) (lf 8657993798) (lf 4966613042)) (node (lf 4228243487) (lf 3506487) (lf 78073110544398) (lf 4228243487))) (node (node (lf 5301854223) (lf 5973401685) (lf 116560312827956) (lf 84670180311066)) (node (lf 1319057) (lf 66527500509225) (lf 78073983221774) (lf 1125990074983989284)) (node (lf 64324987412517) (lf 69827243729007) (lf 8559928838321111941132) (lf 135247849668658)) (node (lf 1548473) (lf 3195219) (lf 78070829072398) (lf 1548473))) (node (node (lf 99516339658901) (lf 67626072694811) (lf 9371657641756916432920) (lf 84667898871834)) (node (lf 15637749925) (lf 138554572898476) (lf 1157555957124677668) (lf 137447141163050)) (node (lf 12416639129) (lf 3350935) (lf 1044912086343794700) (lf 130849266286660)) (node (lf 1646665) (lf 3260771) (lf 693635709294297108) (lf 1646665))) (node (node (lf 1270064576834273307) (lf 14832803997) (lf 8855220874082240544808) (lf 90165456748580)) (node (lf 12684992677) (lf 16175194289) (lf 137447611514922) (lf 7785234474)) (node (lf 137451705696443) (lf 3309861) (lf 693632415725469710) (lf 137447141425222)) (node (lf 43435743043599) (lf 3187075) (lf 81368558485524) (lf 43435743043599)))) (node (node (node (lf 13423149208) (lf 64327135158341) (lf 94568603549726) (lf 738675005847797786)) (node (lf 1302559) (lf 1826977) (lf 9150666037728258162766) (lf 90164920107044)) (node (lf 11879686313) (lf 69827377979451) (lf 127552006717514) (lf 137447141310514)) (node (lf 12819292335) (lf 3178821) (lf 78070023602190) (lf 12819292335))) (node (node (lf 95668115996815) (lf 16711885015) (lf 139654083887216) (lf 84667093368858)) (node (lf 160532187676709) (lf 136355549880488) (lf 81368424128532) (lf 1107975676206137380)) (node (lf 103366442524836) (lf 140204578824383) (lf 693631316213841932) (lf 7785300018)) (node (lf 2105529) (lf 3342675) (lf 1071934784022331406) (lf 2105529))) (node (node (lf 116560313417877) (lf 138003676356763) (lf 7895963155152276619294) (lf 84670180638746)) (node (lf 15637881001) (lf 69826572574767) (lf 17247535146) (lf 130849266237482)) (node (lf 16711622809) (lf 3293453) (lf 76973599178764) (lf 7785300036)) (node (lf 58829979623499) (lf 3244399) (lf 738671707447132180) (lf 58829979623499))) (node (node (lf 119857371906203) (lf 8523604059) (lf 9150512894450206359592) (lf 1107975676205809700)) (node (lf 1433647) (lf 1675407238955171892) (lf 17247551556) (lf 7785300010)) (node (lf 8389107765) (lf 3260715) (lf 738668408778031118) (lf 137447141425226)) (node (lf 131406606491791) (lf 3375485) (lf 81368827084820) (lf 131406606491791)))) (node (node (node (lf 95118293082253) (lf 120960776315028) (lf 112160789856286) (lf 738675009069023258)) (node (lf 1318945) (lf 2105561) (lf 76970511835148) (lf 90167738679332)) (node (lf 32439284441139) (lf 139654890217658) (lf 135247849668641) (lf 130849266253874)) (node (lf 516129) (lf 3211591) (lf 1071934784022134798) (lf 516129))) (node (node (lf 1187857) (lf 16711885001) (lf 6862873421732043227152) (lf 84667361951770)) (node (lf 12282355881) (lf 7449960523) (lf 81371645354004) (lf 4563812394)) (node (lf 1396180759832100919) (lf 1056893) (lf 76971317215244) (lf 130849669234738)) (node (lf 1459212463857270853) (lf 3375457) (lf 1044913185855520782) (lf 1459212463857270853))) (node (node (lf 14362591384) (lf 6241869901) (lf 7895981169550786134046) (lf 9076870025646728658970)) (node (lf 58827831877675) (lf 140203907735727) (lf 5503270945) (lf 4966629418)) (node (lf 32439015923739) (lf 3277083) (lf 1107962482066604044) (lf 5503533126)) (node (lf 1679437) (lf 3178869) (lf 81368424202260) (lf 1679437))) (node (node (lf 15944730714125) (lf 14967070927) (lf 9371846805035894243374) (lf 90164919943204)) (node (lf 16040468655) (lf 1684412239320891446) (lf 141303216980036) (lf 1108013059601661994)) (node (lf 12685107357) (lf 3506479) (lf 738668411999256590) (lf 130849669234762)) (node (lf 130856783569038) (lf 3383707) (lf 1107966880113016852) (lf 130856783569038))))) (node (node (node (node (lf 17583095822) (lf 16174948557) (lf 85772107743256) (lf 1125981278890967060)) (node (lf 103914386137229) (lf 778273) (lf 9371873826633658515502) (lf 90164651655204)) (node (lf 1071961176731410574) (lf 2039929) (lf 17247584326) (lf 137447141703722)) (node (lf 16980091037) (lf 3309875) (lf 78070828843022) (lf 130849669234770))) (node (node (lf 112161730035853) (lf 12618104422856315822150) (lf 113261375242286) (lf 84667898609690)) (node (lf 1319071) (lf 66528037642313) (lf 141296774184974) (lf 1071946878650236964)) (node (lf 31339638579237) (lf 14020102025498824769596) (lf 639588116256112652) (lf 127550328750130)) (node (lf 1564861) (lf 3342667) (lf 78070292185102) (lf 1564861))) (node (node (lf 7674638256168252850316) (lf 52232909905995) (lf 6641539518842936737816) (lf 84667898839066)) (node (lf 1384489) (lf 16913400012) (lf 90164651393057) (lf 130849266090026)) (node (lf 2023607) (lf 2105585) (lf 76970512121868) (lf 7785201732)) (node (lf 5839069255) (lf 3162467) (lf 1071934784425279502) (lf 5839069255))) (node (node (lf 12416393365) (lf 8389369885) (lf 7600869293167915466782) (lf 90164517224484)) (node (lf 24741897609229) (lf 1974385) (lf 7784972321) (lf 5503533098)) (node (lf 138001394393243) (lf 3178789) (lf 666610817961197582) (lf 137447141359686)) (node (lf 120960239378572) (lf 3277175) (lf 81371645427732) (lf 120960239378572)))) (node (node (node (lf 11275534480) (lf 185823505580115) (lf 102264782405656) (lf 9076870022348193775636)) (node (lf 8117414157133615939732) (lf 1827037) (lf 8855365006862502707272) (lf 90167738662948)) (node (lf 11879702697) (lf 1153058409375531192) (lf 141304022384710) (lf 5503483954)) (node (lf 8523341855) (lf 3359035) (lf 1107963581577904142) (lf 8523341855))) (node (node (lf 43433863667727) (lf 5973401673) (lf 119859250413626) (lf 1107970178647670810)) (node (lf 29140078370853) (lf 1621361844068098088) (lf 1157552657113350158) (lf 1044925280483426340)) (node (lf 64324987412501) (lf 115457138711704186097745982) (lf 9076437672385918910476) (lf 137447141359666)) (node (lf 1548465) (lf 3227987) (lf 78073110773774) (lf 1548465))) (node (node (lf 98966516727957) (lf 67626072629275) (lf 6420223629252828135454) (lf 1044919782925221914)) (node (lf 1450153) (lf 16913105068) (lf 90167738400801) (lf 4698177578)) (node (lf 16711622839) (lf 3547567) (lf 76973599145996) (lf 7785234500)) (node (lf 57729259987013) (lf 3309923) (lf 693635709831168020) (lf 57729259987013))) (node (node (lf 1270064576834289691) (lf 14832738461) (lf 9150368779262130241576) (lf 1044925280483098660)) (node (lf 11611185293) (lf 68727329169461) (lf 4563812385) (lf 135247849668650)) (node (lf 1126004373065261210) (lf 3326245) (lf 9076491716680959082510) (lf 137447141703750)) (node (lf 61028197556239) (lf 3219847) (lf 81368826920980) (lf 61028197556239)))) (node (node (node (lf 1155085) (lf 46734814781461) (lf 95668115193886) (lf 738675005982015514)) (node (lf 10551960982613844549646) (lf 1810649) (lf 76970377617420) (lf 90165456977956)) (node (lf 11879686289) (lf 13946297033705294348346) (lf 141302814277706) (lf 4966629426)) (node (lf 12819292319) (lf 3260741) (lf 78070292037646) (lf 12819292319))) (node (node (lf 113260302041231) (lf 14564384921) (lf 5829855753602429288464) (lf 84667361804314)) (node (lf 98967590600869) (lf 131957033337000) (lf 81368558346260) (lf 1125990074984054820)) (node (lf 101167217803412) (lf 140204310388927) (lf 738667309400621068) (lf 135247849734194)) (node (lf 2105521) (lf 3359063) (lf 78073110806542) (lf 2105521))) (node (node (lf 12282224793) (lf 137453853442267) (lf 7379472335485979164702) (lf 1044919783730774042)) (node (lf 1908905) (lf 62129856700463) (lf 4697964577) (lf 7785185322)) (node (lf 1531963) (lf 3277077) (lf 1125976880844455948) (lf 137447141425220)) (node (lf 1486246156383649867) (lf 3285391) (lf 738671707715567636) (lf 1486246156383649867))) (node (node (lf 119859250954395) (lf 6375989279) (lf 7600959373956556062766) (lf 1125990074983727140)) (node (lf 61026049810447) (lf 2023543) (lf 17247584324) (lf 137447141425194)) (node (lf 8389107741) (lf 3309867) (lf 738668408912248846) (lf 1071984262045827146)) (node (lf 130856783577295) (lf 3391869) (lf 81369363955732) (lf 130856783577295)))) (node (node (node (lf 112710479126669) (lf 14497259668) (lf 116558836432926) (lf 9076536759274302636058)) (node (lf 270367) (lf 1777825) (lf 141296639983628) (lf 1107975676206039076)) (node (lf 168228903354419) (lf 138555311210682) (lf 135248588226634) (lf 7785201714)) (node (lf 499745) (lf 3293511) (lf 78073110609934) (lf 499745))) (node (node (lf 9731956877) (lf 16711884953) (lf 6346391609265000529936) (lf 84667898822682)) (node (lf 12215238824) (lf 7449960491) (lf 738675003700289562) (lf 4698030122)) (node (lf 1515703) (lf 1056881) (lf 1125976880844193804) (lf 1108016358136594482)) (node (lf 178125984563269) (lf 3408225) (lf 1071934784022396942) (lf 178125984563269))) (node (node (lf 14362787992) (lf 6241820749) (lf 8043555122140730982430) (lf 9224443978236673507354)) (node (lf 1342130966160048171) (lf 139654084813006) (lf 17247649834) (lf 5503500330)) (node (lf 67623924949035) (lf 3293467) (lf 666610812995141646) (lf 127550328750150)) (node (lf 44535388921925) (lf 3277173) (lf 81368558419988) (lf 44535388921925))) (node (node (lf 86322065875085) (lf 17114587355) (lf 8855355985369596788782) (lf 90165456814116)) (node (lf 131403519221903) (lf 1684415537855774774) (lf 7785185313) (lf 130849669234730)) (node (lf 12685058221) (lf 3162419) (lf 78068681359374) (lf 1108016358136594506)) (node (lf 5436465229) (lf 3441023) (lf 1125981278890934292) (lf 5436465229))))) (node (node (node (node (lf 11342651537) (lf 14027399313) (lf 86871619387416) (lf 1071938082557280276)) (node (lf 121508719730829) (lf 761889) (lf 9150666020136072118318) (lf 90164920090660)) (node (lf 3288719405) (lf 66528440393833) (lf 141302814277702) (lf 1126035154961088554)) (node (lf 4228341807) (lf 3326259) (lf 1044913185855193102) (lf 1126030756914511954))) (node (node (lf 1171471) (lf 16577716439) (lf 119858445107246) (lf 1044919782924959770)) (node (lf 1319069) (lf 66528037642281) (lf 141296774201358) (lf 90167738712100)) (node (lf 64325524299827) (lf 16980598973) (lf 639588117866725388) (lf 130849266286642)) (node (lf 1564857) (lf 3457357) (lf 78073110757390) (lf 1564857))) (node (node (lf 1220629) (lf 67626072694859) (lf 6862900447727854010392) (lf 84670180540442)) (node (lf 1333096279248805924) (lf 16913399980) (lf 90168611094564) (lf 7785037866)) (node (lf 12416639157) (lf 3187075) (lf 76970780573708) (lf 137447141326916)) (node (lf 5839118407) (lf 3195235) (lf 9224443971639603740686) (lf 5839118407))) (node (node (lf 14563877013) (lf 14832853149) (lf 7896017198347805163550) (lf 90164651442212)) (node (lf 11879686309) (lf 13577380161132323012656) (lf 17247928362) (lf 127550328750122)) (node (lf 138001528610971) (lf 3227941) (lf 9224038647673139658766) (lf 130849266352198)) (node (lf 1695823) (lf 3309943) (lf 1107966880112787476) (lf 1695823)))) (node (node (node (lf 13423018128) (lf 185823505596499) (lf 86871887822876) (lf 9224443974938138624020)) (node (lf 8117414157133615939724) (lf 1827025) (lf 9150512912042392404040) (lf 1107975676206022692)) (node (lf 11879702673) (lf 2056315) (lf 17247649866) (lf 130849266237490)) (node (lf 12819325111) (lf 3350935) (lf 1125977980355821582) (lf 12819325111))) (node (node (lf 96217938927759) (lf 5973385289) (lf 139651667968076) (lf 1125984577425588250)) (node (lf 160531650773029) (lf 1621361843598065704) (lf 738671705165406228) (lf 1071946878650302500)) (node (lf 64324987297813) (lf 115457138711701987074490430) (lf 9224011624975863758860) (lf 127550328815666)) (node (lf 2105533) (lf 3277139) (lf 78070829105166) (lf 2105533))) (node (node (lf 116558702772373) (lf 104576584825608357357895706) (lf 7379454321087469649950) (lf 84670180573210)) (node (lf 15637815465) (lf 1957999) (lf 3355787297) (lf 4966613034)) (node (lf 12416622761) (lf 3424519) (lf 1125976880844423180) (lf 135247849668676)) (node (lf 127557846040777) (lf 3342691) (lf 9224065672569438814228) (lf 127557846040777))) (node (node (lf 102815008792731) (lf 16980353181) (lf 7600959370658021179432) (lf 1071946878649974820)) (node (lf 12684992653) (lf 1675407239156768852) (lf 8657600562) (lf 137447141359658)) (node (lf 137451571470490) (lf 3424553) (lf 9224065669270903930894) (lf 130849266352202)) (node (lf 61028197523471) (lf 3244411) (lf 1071938082557018132) (lf 61028197523471)))) (node (node (node (lf 1207006483456327693) (lf 64327135158293) (lf 102265185058846) (lf 738675006250450970)) (node (lf 10671579279) (lf 1810641) (lf 88520081833996) (lf 1044925280483328036)) (node (lf 11879653521) (lf 13946306040904549089338) (lf 141303216980042) (lf 5503500338)) (node (lf 17114325175) (lf 3293509) (lf 78070828908558) (lf 17114325175))) (node (node (lf 113261375783055) (lf 14564368585) (lf 6346364587667236257808) (lf 84667898675226)) (node (lf 11544101029) (lf 136355079848104) (lf 81372518072340) (lf 1071946879053185060)) (node (lf 103366241058964) (lf 9445881518900173848766) (lf 738667310205927436) (lf 137447141425202)) (node (lf 9445588753034933305504) (lf 3391835) (lf 1107963581578166286) (lf 9445588753034933305504))) (node (node (lf 14429905049) (lf 137453719216282) (lf 7527046288075924013086) (lf 9076843004048964386842)) (node (lf 32438747504683) (lf 69826438094895) (lf 17247551530) (lf 135247849619498)) (node (lf 33539064487963) (lf 3490073) (lf 1071933684510769164) (lf 1126030756914511940)) (node (lf 1486246157188956235) (lf 3441009) (lf 738671708252438548) (lf 1486246157188956235))) (node (node (lf 119859250970779) (lf 8523603999) (lf 8855337970971087274030) (lf 90164517290020)) (node (lf 11142328850567594852366) (lf 1684415537923154006) (lf 5503483937) (lf 1071984262045827114)) (node (lf 12685107381) (lf 3326251) (lf 738668409180684302) (lf 127551134302282)) (node (lf 122059751022734) (lf 3416479) (lf 1071938082557181972) (lf 122059751022734)))) (node (node (node (lf 94568470151309) (lf 14765695124) (lf 138549069316126) (lf 9224110711864247484442)) (node (lf 270365) (lf 2105553) (lf 1157552656979132428) (lf 1125990074983956516)) (node (lf 168229171789875) (lf 139654822838458) (lf 7785300001) (lf 135247849635890)) (node (lf 466977) (lf 3162443) (lf 1107963581577969678) (lf 466977))) (node (node (lf 97316511015053) (lf 9150562459341049888920) (lf 6198817661073102192664) (lf 84670180524058)) (node (lf 1425576) (lf 8255266891) (lf 90162772344865) (lf 4966465578)) (node (lf 16577405111) (lf 2105599) (lf 76970511974412) (lf 1126030756914511922)) (node (lf 178126521434181) (lf 3440993) (lf 78073110872078) (lf 178126521434181))) (node (node (lf 14362787998) (lf 8389369941) (lf 6641611579735509680158) (lf 1107970178648277018)) (node (lf 1342130966965354539) (lf 139654084812974) (lf 127550328487969) (lf 130849266253866)) (node (lf 67623924949019) (lf 3359007) (lf 666610813532012558) (lf 130849266286662)) (node (lf 51132458688581) (lf 3342709) (lf 81368826855444) (lf 51132458688581))) (node (node (lf 103914386186389) (lf 14967038159) (lf 8855364992568851546158) (lf 90167738515492)) (node (lf 12819226767) (lf 140204310192311) (lf 141304022384708) (lf 1108016358136594474)) (node (lf 12685058205) (lf 3195187) (lf 78069889318926) (lf 1126030756914511946)) (node (lf 5436448841) (lf 3539327) (lf 81369363988500) (lf 5436448841))))) (node (node (node (node (lf 13490135185) (lf 50033618231379) (lf 94568200896536) (lf 1107966880113115156)) (node (lf 6936696433977169445004) (lf 663585) (lf 8043618184630142189620) (lf 90165456961572)) (node (lf 7583703085) (lf 1153058410315186360) (lf 141303216980038) (lf 4698177586)) (node (lf 8523341879) (lf 3408183) (lf 1071934784022069262) (lf 8523341879))) (node (node (lf 5301739535) (lf 135254830153943) (lf 113261777895476) (lf 1071941381091835930)) (node (lf 1319065) (lf 62129453998121) (lf 78070291898382) (lf 1107975676206071844)) (node (lf 29140480991253) (lf 2089087) (lf 639588118403596300) (lf 7785234482)) (node (lf 2105535) (lf 3162451) (lf 78070292201486) (lf 2105535))) (node (node (lf 1243039678521868309) (lf 50033349713947) (lf 8855148807692109463576) (lf 1125984577425817626)) (node (lf 1384613) (lf 16107798700) (lf 141298250629156) (lf 135247849472042)) (node (lf 12416639145) (lf 3252619) (lf 76971317444620) (lf 5503533124)) (node (lf 1468220762757857351) (lf 3228003) (lf 9224480000436622770190) (lf 1468220762757857351))) (node (node (lf 1269787) (lf 16980353237) (lf 7379481348182792060968) (lf 90164919877668)) (node (lf 11879686285) (lf 16175194345) (lf 135247849406497) (lf 130849266286634)) (node (lf 104466222637210) (lf 3260709) (lf 693632411296284686) (lf 7785300038)) (node (lf 61028197556295) (lf 3449251) (lf 1125981278890704916) (lf 61028197556295)))) (node (node (node (lf 13423149200) (lf 1744981) (lf 92369580261406) (lf 738675004102967322)) (node (lf 8117414157133615890572) (lf 2105567) (lf 9371873840927309676616) (lf 1125990074983940132)) (node (lf 16174686383) (lf 69827377979483) (lf 127550328750113) (lf 135247849619506)) (node (lf 12819325103) (lf 3375425) (lf 78069889384462) (lf 12819325103))) (node (node (lf 113811198713999) (lf 14564384981) (lf 119861129461846) (lf 84666959151130)) (node (lf 160532187643941) (lf 136355549880520) (lf 81366679298068) (lf 90167738777636)) (node (lf 846777897163456660) (lf 140204578889967) (lf 666609716167868428) (lf 130849266352178)) (node (lf 1515697) (lf 3293523) (lf 1044913185855455246) (lf 1515697))) (node (node (lf 116560313385109) (lf 138003542139035) (lf 7600815249972386922526) (lf 1107970178647932954)) (node (lf 1515689) (lf 69826572574799) (lf 4563746849) (lf 5503483946)) (node (lf 12416524441) (lf 3178765) (lf 76971317477388) (lf 137447141359684)) (node (lf 50033081294923) (lf 3211625) (lf 738671707312914452) (lf 50033081294923))) (node (node (lf 102265185861787) (lf 6376087639) (lf 8855364989270316662824) (lf 90167738449956)) (node (lf 846773498580074636) (lf 1675405039931916340) (lf 17247584306) (lf 130849266352170)) (node (lf 137451705688218) (lf 3244331) (lf 738668407033200654) (lf 7785300042)) (node (lf 131405666967695) (lf 3309947) (lf 81368827068436) (lf 131405666967695)))) (node (node (node (lf 1207006484530069517) (lf 64327135043605) (lf 109961766567966) (lf 738675006787321882)) (node (lf 8191210140627843104910) (lf 2105565) (lf 141296639967244) (lf 1071946878650204196)) (node (lf 16174686377) (lf 139654890217690) (lf 17247928394) (lf 127550328717362)) (node (lf 12819226783) (lf 3342661) (lf 1044913185855258638) (lf 12819226783))) (node (node (lf 113261375897743) (lf 14564368537) (lf 6420151563962208682000) (lf 1125984577425653786)) (node (lf 12080971941) (lf 8255299691) (lf 81369363652628) (lf 9224480012531250675748)) (node (lf 1499191) (lf 1056895) (lf 76970511908876) (lf 1071984262045827122)) (node (lf 46734412161093) (lf 3318163) (lf 1125977980356083726) (lf 46734412161093))) (node (node (lf 12215107736) (lf 137453853434010) (lf 7822194193255813709854) (lf 1071941381495046170)) (node (lf 58827026571307) (lf 13503521126143666798638) (lf 17247584298) (lf 137447141310506)) (node (lf 34638576115755) (lf 3244315) (lf 76973599244300) (lf 1126035154961088580)) (node (lf 1486246157188972619) (lf 3482023) (lf 738671710534139924) (lf 1486246157188972619))) (node (node (lf 1286173) (lf 14967070935) (lf 9150485876150976970798) (lf 90164651507748)) (node (lf 11879702671) (lf 1684415537923153974) (lf 141302814277700) (lf 127551134302250)) (node (lf 12685107373) (lf 3359023) (lf 738668409717555214) (lf 1126027458379579466)) (node (lf 130855844044942) (lf 3359103) (lf 81371645657108) (lf 130855844044942)))) (node (node (node (lf 112160656195725) (lf 1761367) (lf 102266124582956) (lf 84666959085594)) (node (lf 270361) (lf 9445732885817342951584) (lf 1157555955514064908) (lf 90165457010724)) (node (lf 168229171806259) (lf 2072701) (lf 1157555961688080488) (lf 137447141326898)) (node (lf 401441) (lf 3244363) (lf 1125977980355887118) (lf 401441))) (node (node (lf 11879456911) (lf 1794139) (lf 6346391613663047041048) (lf 1125984577425801242)) (node (lf 1491112) (lf 8255266859) (lf 90163309215777) (lf 5503336490)) (node (lf 1564855) (lf 2105597) (lf 76970780409868) (lf 1126035154961088562)) (node (lf 178126521466949) (lf 3473761) (lf 1125977980356149262) (lf 178126521466949))) (node (node (lf 1261038684137005076) (lf 6241820701) (lf 6862999530218191224862) (lf 9224480007033692536858)) (node (lf 1342130966965370923) (lf 131957436039342) (lf 141302814277674) (lf 7785201706)) (node (lf 67623924883483) (lf 3490079) (lf 666610815142625294) (lf 7785234502)) (node (lf 42336231399437) (lf 3211639) (lf 81369363726356) (lf 42336231399437))) (node (node (lf 103914386186381) (lf 17114587351) (lf 9150512897748741242926) (lf 1107975676205875236)) (node (lf 16040583343) (lf 139654621749430) (lf 4966629409) (lf 1126030756914511914)) (node (lf 16980091061) (lf 3227955) (lf 78070023536654) (lf 135247850012746)) (node (lf 14027448525) (lf 83572547584016) (lf 81371645689876) (lf 14027448525))))))
set_option maxRecDepth 524288 in
private def p12548 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3ac28282a305a2119c07984a5035b031c0d641b385320a740e68823051e07cc07582d108ce079c0e5830f017a03cc06384ab035b00d40d641b185320a740e682d108ce0aec40384f081d7208c27084f90a2a141c28f81cb036213240d98343067e07640ef82c901d6127a0d8c82309c2145416081b106c60d0c19f87df015906ce16087e8835b0d0c19f829d052e06cc0d683608363030c05e41a7836606c40d681a7093a126c0e5849485470a8c16982a485a30d0c19e82d105a611d4167847888d7038c235482583961fa2007c03b001d208e1a1833d05b9128e13481790119025e0cb809689431284251829e85570c141554809826e2022410c137017d207e0788137070120760bd810903690cc607f8330855b0c1415642f184220bc240dc22700b1206602b8233044d205e030804e8193032405e4815841e08fc1054813800215c2408c31b063206541c7480f82960c221b8c37102392036068813b017d202e03f806e9013048408d480783ce1e1a402c1011007034c05e480181f2033606680bc89bf091c26f47ff81e6036a3fbc1e7038d02460f28091006d1f9e094811a8fab04dc06180be8fa70c1417743c187820a823e8c0c7017d1f1606380b48f6b058c0b281b484db09b40c1808e8f47031c0594795818e02f226fc1d70faa0cda248c1010179123609b8347818202fc07880c3068d122e123833702b20eac3de84778f1e0fd609b80df01e203021a3c34701b50fae3da811a87d31e540e943e7815a036c1edc0c301e202f21ecc39b07be0be21ebc21104110f4e0c487f6879f018402643c1875e08221dbc3c9066d0e363e2820885d70bac08e407380f601ca19dc24702b2075c08f838507450bd619382f48673091c0eb4337848e08320f0c25b03c10cae19b832a80bf027c02f432386720c8a190c33906410b9619d82e486bf0f041af4385871a0e121adc3b706b50d461db8350874b0f5c1d2400387ce000a1dac3f507690f2e1e983da86b30f4c1ac435387a60d4a1dfc3eb079d0ef61f483d885430f2c1504289877e0a221ddc3bd05110ee61dd8288869b0ee41444003869a000a049c09b01250e3e19e880084bb02a4401417181521ffa052c17104b9022e052808a808702a40214089814a0222043c0a5010d0236052808c86830b040ea430b86820c2a19ac33d06690c261a08308860f0d0418340978146025a1b6c3e706d906861c781a08703047c06f837186e20e02236c03b00410fe6110828d848a07e60eb87d5041907de0fc828d03ed0dde1fc837688d70d8c0564469847e1e921d0c3150fa60e82233c4d509be072c26842a7860a0be2152c34308ce0a9c15482a509150a9e1a1834109220a9c24643e387a60f8a151c3410545119e1a1834108d90a8e234847708d60a8c233478d85721e8a1b1c2a10fce0d8a1f0c23f04190b461a1833d05a10f461f083d0890b0af412581d687db0c543c683ec890709241cf446986860d04234448181c6037223fc3150fa2083223bc2a5054e11da234c48508d20aa423a447d812a0172238c09500e911be110839f87920832188c2bf0f210c3e160833f067a120c2408311061e0e7a236c46f08e20a8c236447386860d0423f847d054611ca3efc0e105890f361e682a0891f1f7c162443185821e1a169c2d505a610c2168c473091e0b4424548038226010a400c27b0669018e031804e8fff0814021408f814a023a0f0c1b703fa07823fbc09b03f600ac14487f70125097619c825d05d60c8a096c129025a17a21b0c0ef03c60b221a5c34b06c11ff60af80dc88630d0c19e843086ab0f041aa47fb86860cf408082dc8ff3141428981e70a3d1fde1dc835d87f20d721efc3eb07bd1eee10487bb02351fd6030805a8387070c0de47e3848a1f8a3f9c1bf0fd71fac05747f186860d0406982b08fdf0e440df43c387860a823c3c2a10f0e074a216c33d08591fb607582c487e70fd41f9434585420d141e147eb86d20e561db83948fd306ec1c8c2a107221f9e1f483c28fcb018402b47e382b61ef23f0c09500e11f7e070878884f302941328278892f02940bc818d036909e613c829e892b125424b81b48f130a843c480da87ef0fe41fb47dd8d66091c354435780d60eac1f083568fb7057435c47d982f604c2198c33105b91f5e0c6816686e30f4c1b847a18f4203723eac36507551f4e1db83ee87170fe41c5432d866e0cb23e8c3ab078b0f841f643b387f20eca1cdc3c505410dd61db839a86930d241ba47cf85820e7e0eb87a101bd0dbe1a1833d05b50d961f0839e868f0dbc056834706c91f3610887be86d70d241b547cb83b206fa1a2c34506c602c23e4c2110f8f082c3e2c1bf0f871e4c1d347c1823a1eec10543af876e0eba1e4c3c905411efe150820b07930f241d6c3d307591ef6106811f0f770ebc1db83828f530a843d4811e8f730f2415047b782521eb43dac0b106f61ece1f483628f631eb43d7c7a905411eb6094811c869f0fa41a747878f0e0e7a3d5c2a1023a1ea61e487a787a60e023d2c79903ad1e8e15081e707961e7c0eb47958f2a06ea3d0c3730f3f0edc1d0479d8f3207523cdc0e103b20b223ccc78d073d1e5e0df8795873a1e4e1f48390806b00ec01a439987d60e623c8c2a10f12037a3c7c3e106dd1e361a383c7878e0a823c5c2a10f130dbc3c3c3e1078d) (ReplayFast.packedGroup 6 0x88410682bd0791074610983b1072e0f3423a81d1037d209e16082b90d850ace17382b290471f54334482185720b0437747cb8f960b2a40fc7a705761ee240ec6eb05761dea40dc2110efd1f1609384da88ef056c1e3847705491e563ca86f3056e1bba3cac2bf05761e122e7c5cf0dc60af437945cf857e0b043b845878dda0adc373451581a6161a1fec1d9058d0ece122815b0f9d0d2e09480c68683056c1a042238766088a191c12b06450a3e14785ce818f136c1e640a98152031a196c15d023d0bfe196809306960ff20eac24b03a9031e17f8795018e1f1405f80b70212064428a430f83920c3a403c12b0d311fee09d84f68ff31f5435147f386d60e141de42d181860b423f8c2170bbd1fb616085048fd707ac3b241b3824e06ca2ebc5d7023d1fa615c81eb0f491f7e15c82a08fab0aec28247c382b6047a1f2c3af07c90d5e1ab820a8f7b0574370471183b211b20d9c3cd03660dac38847b58582140a048c0f101211eb60f280368f570f0c3c983e28f430b043cec24705421e941d7879b838a0cda3c5c3af09a10a76108829c8f13072c37247118faa173a345c0010aed05c600581710021178e10985e287c708441f145e38422178a2ebc06b06b60e0a2e7c127015d172e36b863f02b21c422e0c0c1028e02f22c3c0bf103e02f2290c143017d147e09381b285170a2c14a81f28a2f04c40be804c893f127c2db82bf0b0114560a6816e8a27072c15f82c882eb05d4098450d829a04c2285c2bb0799141e0a080ff0181063e0c6818e8a0b05641fac3cd0f520d241fa450382b21ec227ec4fd0b620aec2c044fd85720b042c344f98b5e0ae42e0442d827610b405f418f831e030218bc32f062d13de06780be8043007c0c0802089e7034c05f44f1872e06fa05dc137017513be057828f851e0d9a272c0ed01ce05ba270c39709b70dac1c284c8877b04a426442ef8b260b042bd42a98f661e4c1de80af037a0aa417744d7848e05643e044d5848e0752268c3690706132605780c31042046a263c129068512ae16081d6855b157c160855a843b072c156421b843a0a4c10d44a5825202ba250c0e10045127e15e82c10b1912760e582c8868b091415e87be8677057412487bc8647057412487c085630b0419d41dd828e077214dc2c103a5095e17382b084ab095c14582548523050c060426384c60c8a053c0e30689028e14d82910146029c40d449b85ce0b7224bc2450f39125624a85d704261a2a24ac211042a173a247c0e3015911ee0a1830088f30aec15044758426082a0d3c2b7034d0eee05180a70286015a1a0c1270f550bf6093811c84030d0416087a0805f0804017414d829a051405f420d8492083213fc09508e201bc132808e83bb051405b41db8216043c15840e983b607741dd40e581d203940b741ed84121f0c0de4195832a09fc17e8334819304fc0604035818e032405b87c5017e06440a2803483d307a40f581ed0e2507a639281e90e3111ce3d181450fa10a060a480be805f043401780428377077c0dd40978502025a233c24504150c2e135808e85ff031c17f43018202030217fc0b502f602da118c2ff060208c4185442d829e015a1f1c1cb03790e7e11084de815302a405380c700150b961d88208854b0afc1524107820e0b92041c08300950e4617382de87030b9c16340d181a20dbe09e80be806b00d440e4363806a1ed213cc03504f10a7e01a8496836b00d414f416f806a06d20b6c15b02be172a09ac16d034605ba099c135035204ca0e3c221038d0c460ad831086c30e1408e43438fd606f219fc15f01bd0cf60ad838085a31ecc057429d848e082a147c7a70235008e03d802283eb01ec02841a7865211fa075c221078103661de83c2806b1fc401a81a701b100d601a80f103ea03ac26a41f583ea0dbc3f880d9051e1fe40f381cb09f10a3e16887f108ce03620fac29d051e07cc3fd81f483730b041c040d981b20d8419e81b9057213841b7803502020a7414781f483730d0c19f82c303b213942688211072206e2168c03501e20d0c19f82c1079a1e1c1a482d086c3036426d833d806a03c4075c2c101d50b3e1c287ac81b3143427984d7059e0cf42638363072e0e541b5838509de0a841b080d9016204a428b4363837a084428b43618f5a145a19ec343067e1fb2187c1d903750bde10883c085a7077c3c342d18f36036a164c39103790a960ad87a8854709141064299848a0e7a14bc2f707c61ee20d9c7af023506c615c8786835b04a43f940358fe200d2075c343067e123a01ac29d10460a3c0f98299039a03ac1688035034f144c28181cb09e500d60758299053a0734411828f03e60b4423382bb06860cfc0d881d9059203840d981e7035a13dc0ef81a7006a0a5c3c441ad85320a740e68823051e07cc07582a308e606b414b41b385320a740e68823051e07cc07582d10a0a13c4152847303be07ac0d38035094906c614c829d039a208c14781f301d60b4423382bb067e0cf40d881b3059e00d414b878b01be054c18c429785320a740e68823051e07cc07582d108ce0a5c07982a50942072c25542cf853a0d0c19f829703c60b0a0d9c50b09fa072c29041b185320a740e68823051e07cc07582d108ce0d0c14b81b103660a9418781eb094a00d40f1842d059e11ea152c299053a0734411828f03e6)) (q (ReplayFast.packedGroup 6 0x72c27984dc808f084c023419b8666050411841998106028a064c0fd0191065e10f87c4807b025401e80fb814602cc405403d81f600f401841938252038c1f5418d81c6021a0c1c1eb0572077c0e9418183be0fa2098c0c9027e065c02b404d80c2013c026814d026105f6008800b040a07320b9c517009d04c60be813082df1e0c09486ac82c31a4c0948766828f07640114117822e051c0514151865e0b72015c27500560b5417f4149834606ac081414582e6098a095c46d0302007a089c23b02a20c22088c31501be0c9c07882e0821b125434386af042e1752083c7f10d9e08542ec40ef8bc61b4a072c5ff024e1c9a06dc37306b601a206ac81f0239016604a8058818b018402c40b98196033c05140b7848a1e92045c04b009a048410787ba806b022c01a406d811601b205ac08b09c902ce04583628157022c0da40a3811605ba050c1e70909027e15e828c813b0e8c14d409b825213ba04cc21303d90236093828e81170eec0514089847e07e2043c2c101b502160ec820081030aec3ff406d809203040cb816e80a708e44074049817e042c0604043819603dc05e4035845e099c0da402d805a19041e48758805b00b43b4824b0c8500b612382450c8d00661dc83b50499001e00c8053000e027404d840c8033027404f8403000f010c0038193006a027c04c8019028a05f40b784e7005a044c024402d8086001c0be809f014200d42738193013205140b7808b0222021200cc043013e02841ff801900da05e4016401980da05e40d58081008600d404f80190172022200cc043003205c2016c0810086001c01a809f005a0222036c007010e02040218019032600d404f809900da05bc024c40b00920434045c10b0015021e0218019000e06bc0d4814702e2025431f808680db01b425140898092102a042c437086a035421c40818086006400381930132060408881af03ba03ba021c053000d006e16282cb04d6080c0f14019800e014c00381930132010c00c8041003604ec0b781830595012620380d50811010e04f80a107fd00be0c080ee800f026c04f840500c201241368107000a01240178085008602dc0034043813609a40444007805e041c00380490086026c04080898116023a040c05504d609940408089022603ba044c09b08b2114c22a845b096e115a042c02f020e01240a4804302fa1d1c14a8269025e0264042825d01ca063413f4085813612c422b402f820e00140a480e1005e05f405a812e805f03840838007000a012402a8043006a026c059808902f20214230846508be035422e802f011a118a044c107009200d4047830b04d20222042c09b083a05e404d841501c202cc03382850336066406a808506420fc41c58161018a02ac256812b0995031604d844d08961144017844f011b070424c80e30985021607080b30136056c25f80ab081d0126050809b0802010c0a48049033e01fc01a80990136010414f816f0322105406a84128093028404d80190801010e050809b008602140468049007600c421d80f1021206040ce4049810a0234024809b010e022e0c084108093026c0248411020e06040898019000a02dc07740858086027c04d80e1010a10140be80490116021c135846c810b010c042803b020d0216046808504d609a404680350142026c200808981c2026c00280070166022420b841b036e1062046c09b013e1012044c49301c61302042c0610111010e0628061018a041c0468035008601040428149053e026c0cf80d50829067e04d8410810b041c02180c5008202140cec1490132026c0b78191082502160628107008602140ce82370431067604d84b10835010e043808903560a5402141078142026c200408d8142026c0468400818b027c050809b08660314046c1810032097414a808c818b028404d809f086600d4143819f033a06641418099087e133422280d5088202e40c8810d020610f4166847302de05f422180ab018a0db43d184bb07f60f540af832b020e112416c844688e7026c04f843f006a05142398443015612ec0ac84be84bb006412e44a3810e128c02744b7836e081c27a44b1896213d425b82170a3912c625c84b1042a13ea25cc211042612e2088c18102de044425e44e780da13360bc87d6806b136409b814309ce13342718753006a08842694035806a08223a9c4e30422133a25ec113001500d604c83a907620f7c1c282a702361374094803509791d1e0be808e8647085419140ff81fe032231fc04b009e09a4046463b8c7618fc12382490e9d18fe3a9824b0e8d18ee31f863b048a18e230ec7dd0c3a185c12286148fbb1f7412582490d3d022e024808a85b70b9c16d47f184221fc21e9c27307a51ff615f87fc867f0afc19f4177841e07d20b3c17702cd122e160848a837305640dc47cb82360fac1c180e1072a1f2a41cc2bf01bd1fde11087c58572079c15083c106ea1fdc0db878683a31f140e842af85ce0aba053c2bb014d1fce16082bb0eb91e2e3c5847485cb08443f982e4906f0ae43ce4835839620ce11081ec856b0c0c15a4047813a011a418c2130385011e04f8046868b084c1a2482f828203f4060482d8fe60ec235bc2210d6d20ae11082088b8b171415c85b6834f08840d341c387860f043c981c2905320a43b182c10dc120a615f82bd0db10f261248762872f) (ReplayFast.packedGroup 6 0xae4075404d809a04fc15c81e7052203c4044806d00ae091c18487cd0cf901b6044804d052214840678143027e027c0a4806d032e017204fc143032e11f2044c04d0522148408580cf01e204fc15c81e70cea0ecc34783090c22204c059809508e20c7c044404d827e079c15c82850099022e0308059043e0bdc045867c809b19d418584df03f2184411f809f041e0134086409f813e1a3c10483ab076200043c783850ae211c40a9816302ca037c08f80b901750be63318107038504fe333813f0cf20be402b413f8d0a0aec00086790aea025418b808b1062174a045c09500c21f9409b813f0276010c045807d01450c7e10f805d06150c5e10f822100ba1a9a187c095103211f2185c68704421a32146c15f05190c260ac82470f9d0bfe0ec812a81d3038c17f4003848606fc00180e883ab07542de402982b20b0401442ff891a064a0dbc1df036d098e0f582b9078e020421883d104c5009e1a585a4802f009c00b407780ee0f3a17cc7f90ccd06c60f581b080531ee43d28359005201aa17ac06102e504c6098800b0145020e030808285d71e443d280f10f590b7616082bf0e550b6e0ac82c10f510b6616082c7858e161c15d877c85af023430042d5854a16da132c12704c90b3e15f8476858f0afc2c342c385820ae415e86fe856b0b0415e8672855f0af42e2401f814603e400f41d585720d2a088c1e50221069615e81d482230afc088419b834a066a153c3e5066d0a6e09486de807f00fc0184091848e05640dc82b10122175a0d1c2290345085610a874a85331efc1238056852f0b0415c86d084c70b5c0ec80e104c5013e04a8061009e1f92147c221076d09be0ef87c884b308fc3c641fd80c2012a0dec36900330e541d781bf037a082400c820a83eb07d440a8072803309bc12c822b03fa0062141c7970535037e16080de8503077c278419f83fa067a117c213042217fa0d6c211035905b610886fa82cf1e7c25540bb81e202ea02bc057051e184202bc05b02ce08bc15382af05020a0c41881430522015c07880610b9a17240b68790850711ec1178282850b0ae41034167855e0a041538297050a0cbc0b381430522015c0a7823082cf0cbc24d82e70a0e03e406880a3064a0c640b382c4852f11ec142c05b050a0a0e10382170cad0a0615382af05020a0c147c29700b50a0e02d8283051e197c02d8245057a0a843d283af038a0a8a147c22104fe18dc3e280010cb615b4180822f026e03ac063827b041e048440b85cc819b03dc06641cf839620940e781c68507016c1418299056a195402d8207051e196215ac7ab0cb90a3e0698491051d081e0f387c50386081c3d2428384420ad41608285050603fc41a8625071a203440082e703b2028c19282c2856b08841e680010fee0ad407582f70506093432985690cae14c4412849101fe033c05a8710856b0bdc2b488050cad0a0615782a700b6184430d860f05820a0407542af8c261884318805b0582031c0948644854f016c30b82a70582188a153c635018e04a43284299858218aa14bc63d0c3e0b043dc83cd0f4e0dac1de862e852b014c05f428f800215aa146c2bd074212aa023c1e7008d0a2609482110f810a1e093811a850b0ae41608626850708443144281842218620c5c1e7031509fe15e8221053109d6159830f070108be15e82c10c59025e107883480830794020405b812e050c02d40978fa2016c06586390c921934108861500b6190432581cb0a42030c263863280b7192431c864f00b604dc32682110c820884119882b045e07241d4864b01a60f7c13a405b8c72192405f864d0c8208cc0e5827e80af015c04b805a84ff034c325427d842203aa029c2b300a6095a13dc12704261eea13ac2b505f109c60ad88388197050c2794041855e0b6c18182f480170104065800a84d70b3c1d8426983ce0b4a027c809009d099e1ae809284cb057408e40db81b61aec3de862081b7036c132815f0e3d036e318815b0c8d01e603c80da84cb05740ac86e084c70b8c163425d84920afc0af820d08fe0eac193878f05c203c419f425b8b96096c0af815b0c5d096e3ed861e849b038c1b5834907cd04ae01d812a8477083c24e423984fa00ca11bc31f05e108ce1088832845f0f5c1f282a6845b088424142178422070a0c6c36906e6123c1ed818c810b0e441c081e5042d007e05c80bc803b007400f80e10109088e182829684330c94162421783b20a6a0a7c14f05010816100873504961c82100c24704921caa0f0c15d06c1077612387e883a71fec05141cd84e20caa02ec14300b906de15e849683170af41fc40938316024a003c00709b102062858349010100d60558035046605ca049c275012506d600280568353084c075412d83521c6c0968676835f0c9418c41a98352049c09485f68353201c2e841a384460d320a0c31b04f60c6209ec141027a028a06dc7fd02be036a0c4c163063100ae0c4802a833f096c1168289074a0782083c6690cde084433140ef820e03bc378419d848a0fb204cc1cb0131012e03d804a81b303643e940b7863e0eb43d3832f062e0c6411f815305d6082a047c7e108e205e40474047857a02da003c4cf000e08442714007800e011c3fa821f04120e9c3c9804700c2134c0de81c90396004406984dc808f12bc2698213008e0d4c1c98007037a))) (q (q (ReplayFast.packedGroup 6 0x28402b80a5013e092402386c3011e1b9a023c0470f9a1ba2052c22d013e1bac10386fc814301e4026802100ae035405082070a0a1caa050c79d0ef9024e010800f0cee184c34b87d50cc9023e179815d0492009407b838307de047408f83150626048c0c3813907120e1c1af83f3012602941ab4079804201e2044c159023e0dec1bf87b30f1e0224160848f0aa502260ac84810aa61e742a64079826a095412d863b085501b615f839f0442079412e402b857e00aa031c08f0d21016e0078692804300740108059812a050c3f24021812a0082026c2c3058d00460a7814d019e0044031823502f900ce1a583cd0dbe09342a54021811202ec062401d803a008434987690db617cc38a812702b6016408e80f106f60b4405e4021803a00cc01086e10bb61b6435d82450d96049c3c54021803a013401982f31052008402b8255005a04d406d807900b617ec2f484b509660a84245835b0f3e0ebc034806b090a0694233826104e607ec0d1405b8142016c03640a18e3e049c26b82130e8901e63b185f100b61c4a010c02100990166093815b06e209c2019c8290d3a00cc332404d803a013434987690db617cc38a812702b604741bd83850f6602bc28580c309221d92026c04d003a1b642ed86e1068a1b2a026c01d00f2015c02c8301026e01342f480910be101e60b48059803a20a402c804d0bea17e42f485f10652056c0ce404d80b20074414804d068201d6389806d868a1c1a02dc025024e0a841918265090e0d6c1bf814d025e05fc034806b078a12240a2831504ce0fc202cc01d105201342fd81b30e3d013634e803382161a441228301026e00ae33b815b0f860e0c1bf879f0f1e0f1408881d6803b00cc026805700b6007433486e30bbe1bcc35f826507061e7c050847b0ddd007602d8033009a015c05f847b0b9e0bcc036801d0bfa18143cc80a0803b057c2e7825500b2092c03c802b003a1502015c24b02be0994150837f06b61e7c3c783c500d6121419f802b062901b630481b30e69016e019804d00ae01d402d847b01aa092403681330f1a1782099c0f7070609943ef86c281ef1e7c1d7879b0909035637688370dfd01d6026847b0066013409a805b00ae095416c8075013f09240af842a80eb1e7439581b30c05016e23d800e809b016c2e7804d0cd204fc2ef404d8066016c02b85cf04aa02fc02c804d06021244061807502be092c00e809f08d614ba04fc24b026e01e4152854080eb04dc03a8734809b03540af824b003a013404f860700f21562026c60500f2155200ec03b085600740c7804c81ab1e14304873502b2049c06a409f83ce027a05fc03304aa187430b86b302be023609a842a80b700cc02d808d00ae03dc1808137026602fc2f28705057a06cc36341338dd61bb4110833b0d7903de07b82c3051e1bf4023870481ef1bac37682c7045902fe110833707620e1409b83970bce0a1c364408d80b600cc007860f0ce219cc1808221026e0cec330405b806602fc02d83010922015c09b80c30f42023416e8729045a1caa046c159023e0e0c1d782d704420834046860280b70b6402d80998f3a015a02dc05b0132080439487250e56057c0d3409982b20a8428a83af01321dec3c08601024e078428540998442083404c40bf8066003c180813700ae023c15a80bf0cfe08b434040bf85620714245408f8cf21aa43538221067500ce019802188f60082019c03302d605a4044823f017611f409b808f0f2a177c28f86be811f02fc04785e10bce062c2f2408f811e03dc1438383075e0a8c23a82210da903de361818b0d8d023e38286c9011e1b5a05fc6eb0bba1af4366808f844209ea036c2c70bba06cc35e4033806611ec0b4803280b317f40d98720806700cc16c816b012a01640478089047e1e34175813302b601b2047c059012a00fc406880309e603c4038823f00da0c443c6872e80db1e343c240598eda1dc42fe8721024e056c06a403380b2008641780950286148402e80b9036a089401981f3051607fc1298021011d016604a82d902d6016401fc0f7007d016604a842d00b203c4036830f08fa02fc0da823880b3025421680bd00b2030204cc7770f021d3c30182210131059e12287c30fc60e0c0e2816680db04dc038823f02f201b41528195008e09fc418860a832b1ca40d485ea80db06540d982130e7a1cac036873e832b180c103860c82f305e419e87090e1e062c38641798e9e1d5c3aa81e7044207e20b5c00f08f605a608085c109220c040218059812a01c401880bb000a016203cc0e300f104fe0d986be82671cbc39e85ed0d861c3439b82130a2501d60d98609054a177a038c075053e01c2001c2cd001e1a442e8869300061a0a086c133025a10a2001c00f0cca000c2b980f304c5000e15c8213001e1314261802508f20b243df83c1072a08ac001410b801e1a7400786930ba21a441a2868281bf084435240bb84ee094c1498226813f0ca4125828c811311c43f08179031e05a2026c17902d5003e00786ad0cda02241608689009a070a044c00f0d45013610886b4801f013433d800f1046185a007c04d0d3e19ec334800f009a19a434580610576025423b80590fca1acc0ca87fb008602cc12c831c801f079c15d868b0d0e043421882c903be07240e585350d56034c007404d809a04fc15c82f880db) (ReplayFast.packedGroup 6 0x79c15c870b04d210c42a081d90256018a004c00500b6001c00487650db61d643b381610f6a029c02b804d0a8d002600280090dde1b8c15c81e70d9e09a429c806305fe1e1a004c00500b6001c0048821079a0dac007803d009a155401f878c801f038c058812902de09a43a84009800e1db415d876f0252029c2a7804d0a06015a002c005001211ec00787130d761c6c16087070422006c14c400f8202003c35c86c50d8e08cc0e588030d81003e080800f05820264160801b820217042488301012a00c401b811503ca11a4038400f8e121ca439382330396200c3914009800a001c007882700121c6c383821105421fbc1d781df053a14f402680568013001400788270012006c36182070d71006e41380070042006c02b88370e1a085c39c40218132008439d870d04fa1ce2010c1e70f1a0a841e38431047e090c1ba878f040e13b4275870f0042071c2388025033d0086075870e801f001400486bd0e4a0aec39383cd0e1208443f781d900c60934095853e8013003c33b4005800e00840028057001204041808491026e030c01780350076026c36f403b860204dc16d40358cca1a640ac82b1023e07941be82e107220b7c1df832f0d2a0b8c155869a805f12440618301026e015c34886d902b2047c1bd87b3094a1d7a004c00500ae00241238021005e00d436e82b90dbe1f343654035848e0b040ac82a106b61e7c1d7806909aa0ce419b820b04be08a40ac806b05821ed43c8850907a500be123869705721a643e686828013001402b80210d221b643ae815905761ec43af4005800e00840228101060212442e08137008602540248037006207940f781f1022a02cc038806f047e093c40182790012001401d81e3005e0b2c183826d006a08f4107820b07560ec41b283850956046c14d8664808704042e08491060220bc0a8832f0085012636c8691060204dc0808095006200ec2a281930ebd01160108007008a012402886dd05720d2c36f40518092013e16087b907ea031c01983ad02a604840fa812c80931a5c15c86970006022c34140458db21d7415d84ff0a02019c186874105420064016c2110ebd008601680490042015c022847b0f42091c3c686d10df620b414e404580ae1e84123804502020c0424885c1026e030c027805104160ec41c287e70e021b4c41a86f680a3083c17a80ee809f126c193805f00a9011602b87a1048e1e3437e86d10df60884172404385d2045c05981ae8043001c010801b8086011402c8095009a01bc017826d003501160b180b3027a13da010c007008a0124028802100ca083c077806d079a0e14027406d852e0ae40b6406580ca0a5c15c86fd106a1bd2032c0eb0daa127437c40218042001a028c049000e0b041fa815300a20c94031c0430192074a028c81102820c6406080fd06690086066880d0192008405980a3071e06ba024c02d0092014402b849101860c0409b806301361ba2031c49101860c0409b81010b82056408f837b0f66123c02180af024204a4072855101fe01840cc4051809212441808101000e01444178151065e045c02ec32503110146024802d012a04042e08301092200c4061813701a60014277812901ca05cc3ba877f012e1d2a024c02d00c6012436680510a42030c37481290686032c3c4405184221ba2024c063005a012402b87d50e92148406580c30ee6072c3bc812904220d0a024c00700c620bc02180cb0092083c03680110166028c0b9832500fa019418d814100a2093c0bd80ab058a080c165404980ce0c34024807905761dcc0e581ed043e025402e4079854212742878511003101263a4804908f1018e01680630dd6088436686e9025208443dd8835026e13cc3724063805a018c02b81590a0a207415d82210e921de413583d680c700b4031800680db08bc10a85ee80c7018c40e82bb04421d24172877880c7019c186806300da206c3a6406d808611bc11f802080c703ac28c851b0e9a1dec00c847880bf088415382fa80ab026c3804049875e050c04a805d0092087c1f08020809b010c04a87fb019203ea01fc23f012a00fc010c095004211c2023c1590a2900b6007847b001e001c01680470ce219ac33181071069011e23d8301026e011402b80910d0a1a9c35080df1069011602181010b8202cc238824f04a2025401b803100de07bc01d802f003609b401a80c4807b141402b402d900a003a015c1010b8203fc01e402582a61202010c42d0165007606880a2800f00840038057026a173c12a801d004a1afc371815d049610aa012c25502be10ac23b8204803b1bcc2828734800f008412a8135005a00840238057026a0954003847b049210ac0af815d0d8e09fc35e400780f200ac010804700ae007423d849101860c0409b8135020217041668255008a00940268063048e10ac21281850f42001c38286c909d203d411084ef02aa03fc1bc8377085e048c1aa81a100aa017c08280b5080d018e09a85c10e561bb40ac842107ea03fc06b80b5083d013602682470f4214ec1378702809b1cac04486ec805700840238301026e1874026869d0cca00ac348404d8042011c180813700ae013423d805700c60ad43d7806d065a1982036c7c300da19fa026c6810d5219cc245847b0d6d011e0108255026a011c016c02d01b610aa023c07901260134010813504aa)) (q (ReplayFast.packedGroup 6 0x2c2ca800d0b3e15ec15f859304fe06dc418859d0a461574065800900fe165c11d83ce801b00040058595001e000c00b82ef001a034c279813701961674110802107b10036000800b0006003c2ca801705de1fec006832f028608c2006c59d04fa166a005c007001e0004001800b00260034065849f036613cc09b8011002a0b540b385150b8e054c23783cd047e0934039852c802b16042c6827f0b1500462ad855f02ce1592006c49f0366003400a83cd018e09340908477038605dc296400d893e156c23b85648017001c00d800f0002000c00585ad0022160c16083c3079a1e4c1a4800c8023000c000800f000e006c00585b90b5a160c160849d0366083c2b0801105e9002e0058019003a0044013802500460f343dc80c7049a0eb409081f5003d009e0b2802a803f0e6c1cc85290a4a007c295402387360e642c085850b16007e0e7846e803b06cc1a585628033002c033830d00320ab4008801d065e0174283801e803b005416085af0b6a072c11985b28033049c10981d109a212a425380188037001c00780010006008c00d801d0b7616fc2d681e705a60f342938349070a160c0ad843105fa03740ec84a10ac1008e003800f0002000c01185bb0b5a0ae40f382d30f1a149c11f81b30ac201cc0b180088047000c000800f003b13f41a585c3040e16ca003c0010006001c2b385950b260bbc3ce40178af6166415d82170b35004e2df82cf0b05001e0008057000e16b43f68582800f000c000800f002e015c00580150f42001c00985ae80370abc2e282b70b61005e00780010006015c00b85bb03aa16b200bc01b09e604dc01685b3002e1e7200dc01b0f3a16bc00985b28037005c00984f8802f16cc15c85c2802b16142c48013825213841f1400f8002163c2d1857d0582009a006c0d309e6200c159825704ea052c07881910392038405a81bb010e14e2005c0cb002d001e2d987a10b7900060008003800e000c33b869d0cca0afc0ad83f50cc9001e00180070e2a002c389800d000e000c38f82450e0e06dc29e807b00c21fec1e7804b041e1f640a387c6801b1c7c38a8713048a095406d808c8017000c00387150e3e01d42f44007800e000c414800b08ee1b6a005c007000620a423b8007000620a40d985db0db21b2c0db800d0a6d001e001882906961daa001c0030cee000c38a800700061644383800b0e260b04007853d002613cc4018191002a0b9c40080170036086409e401583d2040c141810f02120ff2007c7130582004c007400b8006001c2c887150e260b0438b87070016004c00a853d0e2e1c1c009871b003a008c31880250e3a036409081fc80470a741d382a90242020c004401d8e0e004c10d810c802b0b04007401384221c6a005c71305821c640f4871b04220b4c0ee8081078606c429e863101c20aa40ec80230259000e00586930016001c34880130c26000c341801505ce0cc400b832f02a2017407c801c802f034c14a40158d320b341868695002a009434d401584220b0406c87b9060a04943e683cb05da090419083f107ea0fdc0ab8119039a088a001c00b000e004c30986990ae61a4434b800301e607ac34182c10f9a1e44218823f03be054c039853280271fb4348400b801616a4003800b0b4e16ac0148159048e0a242d0400b805e005400b80070eb200cc02b80d309e6002c01881f7002500ce1608046805f005400b800701a613cc4018137032203c401781b900ae002c081803180a60cbc02e813c8017200c0ed800b0196044a017c75f0e8200b6094821109b600ba010c30304ad00560038021005a0b040b080c680271d9400980f3084605240b0850d002900b60108758804b0cbc0cd802c8043001c0108025005100b602e80b906de007a014c04f00ad0096123802880430c343ad8741005a0084012875e8057058c00f402582520aa426d837b07ba13243e982f106ce02dc3b040218a0213fc3f9875d01e611e40158790802f00842a3800701c600843ac82c101d21d0c00b818c80430094003401783be00841a880168057056400c4025861a00ac2a2854b0a860b040948211004a13cc26d8137005f0f7411b87ca804b04a401283c28057038c01582c1006500ae27f85010e821d7c09482110f6e02c40ac81bc804b15242a182110551001e35d8665000e1b6436d85db03a21b2a00ac1f7084e004e3f585a8800f001c36585370db6003636c86df00c2084441683d7053a082c10f8621047e1fd40258073027605d2004c0610ff604c2003c6db0d961b640ef857f0026018400386dd01fe1fec00f81ab02e2030c0d686de800f01840ef82b903d6060c0c0839d03920d3c3c9800d037e00e410780770029000e0018696800b001400480070e2a009435f8721058219ec24880c302021ccc385873105420f341cd879f06d60efc05680e1010a087439640078012001400386690922030c180813701361bc2012c47b0011001e01280090922030c1808137000a00bc16080310056001a018c2c1013611ac2ab402b8a0a00ac02b402f804a0014004849101860c0409b809b0edd009600480050d2611ec34f82c1000e1ac434383c30f260094282802b0c2d00961cd83df0a6a077c0dd88250f0e07240e080410d55008612681df0139006e07080e701da04f41a3400f849a0a02004c00500121afc38a87210e5e) (ReplayFast.packedGroup 1 0xa9000a001c0008577000e00042ba856f0582002400182170af100260008571000f0004001800f000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12548 : (runProg 6 (evenMask 217) (s12548,get4 s12548 0) p12548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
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
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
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
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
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
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have good : Claims4 f s12548 := ⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R u112 Z2065 112),(R u97 Z3984 97),(R Z7270 u101 101)⟩,⟨Z707,(R u112 Z2434 112),Z5564,(R Z7521 u89 89)⟩,⟨(R u83 Z1193 83),(R (R Z3051 u115 115) u121 121),(R (R Z6571 u99 99) u101 101),(R (R Z7685 u85 85) u122 122)⟩,⟨(R u96 Z1559 96),Z3559,(R (R Z7110 u85 85) u101 101),(R Z7817 u101 101)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z2203,(R u97 Z4380 97),(R (R Z7425 u85 85) u99 99)⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6130 u98 98),(R Z7540 u101 101)⟩,⟨Z1307,(R Z3182 u54 54),Z6672,(R (R (R Z7705 u89 89) u101 101) u105 105)⟩,⟨(R u32 Z1642 32),Z3668,(R (R Z7128 u98 98) u99 99),(R u32 Z1642 32)⟩⟩,⟨⟨(R u68 Z391 68),Z2300,Z4923,(R (R Z7453 u99 99) u101 101)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u49 Z2700 49),(R Z6361 u98 98),(R (R Z7637 u85 85) u89 89)⟩,⟨(R u83 Z1404 83),(R u112 (R u96 Z3309 96) 112),(R (R Z6985 u89 89) u105 105),(R (R (R Z7733 u98 98) u99 99) u101 101)⟩,⟨Z1770,Z3763,Z7159,Z1770⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),(R u48 Z2363 48),Z5237,(R (R Z7501 u85 85) u89 89)⟩,⟨Z1095,(R (R Z2839 u115 115) u117 117),(R Z6480 u85 85),(R (R Z7659 u85 85) u99 99)⟩,⟨Z1489,Z3467,(R Z7046 u105 105),(R (R Z7774 u99 99) u101 101)⟩,⟨(R Z1950 u54 54),Z3854,(R Z7234 u85 85),(R Z1950 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),(R (R (R Z2107 u9 9) u33 33) u57 57),(R u97 Z4068 97),(R Z7277 u105 105)⟩,⟨Z719,(R u48 Z2471 48),Z5745,(R Z7527 u98 98)⟩,⟨(R u96 Z1229 96),(R Z3101 u122 122),(R (R Z6591 u99 99) u122 122),(R (R (R Z7689 u89 89) u98 98) u101 101)⟩,⟨(R u32 Z1580 32),Z3578,(R (R Z7115 u85 85) u122 122),(R u32 Z1580 32)⟩⟩,⟨⟨(R u3 Z318 3),(R u48 Z2243 48),(R u97 Z4444 97),(R (R Z7431 u85 85) u122 122)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2648,(R Z6139 u101 101),(R Z7545 u101 101)⟩,⟨Z1316,Z3222,Z6895,(R (R Z7710 u89 89) u101 101)⟩,⟨(R u96 Z1648 96),Z3699,(R (R Z7138 u99 99) u105 105),(R u96 Z1648 96)⟩⟩,⟨⟨Z497,Z2314,Z4936,(R (R Z7461 u101 101) u105 105)⟩,⟨(R u83 Z1019 83),(R u118 (R Z2784 u117 117) 118),Z6388,(R (R Z7642 u85 85) u89 89)⟩,⟨(R u96 Z1445 96),Z3328,(R Z7003 u99 99),(R (R Z7744 u98 98) u101 101)⟩,⟨Z1818,Z3771,(R Z7190 u85 85),Z1818⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R u112 Z2387 112),Z5336,(R (R Z7505 u85 85) u105 105)⟩,⟨(R u118 Z1139 118),(R u118 Z2870 118),(R Z6491 u85 85),(R (R (R Z7664 u85 85) u101 101) u122 122)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3495,(R Z7079 u122 122),(R (R Z7781 u99 99) u105 105)⟩,⟨Z1990,Z3866,(R (R Z7239 u89 89) u99 99),Z1990⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z2144,(R u97 Z4196 97),(R Z7401 u98 98)⟩,⟨Z724,(R u112 Z2476 112),Z5832,(R (R Z7531 u99 99) u101 101)⟩,⟨(R u96 Z1238 96),Z3109,(R Z6607 u101 101),(R (R Z7696 u89 89) u98 98)⟩,⟨(R u96 Z1603 96),Z3632,(R (R Z7119 u89 89) u99 99),(R u96 Z1603 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u112 Z2274 112),(R u97 Z4720 97),(R (R Z7435 u89 89) u99 99)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z2676 u114 114) u115 115),(R Z6193 u98 98),(R Z7550 u105 105)⟩,⟨(R (R Z1355 u89 89) u122 122),Z3252,(R Z6943 u122 122),(R (R (R Z7715 u89 89) u105 105) u122 122)⟩,⟨(R u96 Z1654 96),Z3706,(R Z7148 u101 101),(R u96 Z1654 96)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2337,Z5202,(R (R Z7471 u105 105) u122 122)⟩,⟨(R u83 Z1024 83),Z2796,(R (R Z6456 u85 85) u98 98),(R (R Z7648 u85 85) u98 98)⟩,⟨(R u96 Z1458 96),Z3378,(R (R Z7013 u101 101) u122 122),(R (R (R Z7751 u98 98) u105 105) u122 122)⟩,⟨Z1879,Z3821,(R Z7206 u99 99),Z1879⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u48 Z2404 48),Z5394,(R Z7510 u85 85)⟩,⟨Z1148,(R (R Z2971 u50 50) u57 57),(R (R Z6536 u98 98) u99 99),(R (R (R Z7670 u85 85) u105 105) u122 122)⟩,⟨(R u32 Z1532 32),Z3522,(R Z7085 u98 98),(R (R Z7802 u101 101) u105 105)⟩,⟨Z2023,Z3873,(R (R Z7257 u99 99) u101 101),Z2023⟩⟩⟩,⟨⟨⟨Z287,(R (R Z2184 u98 98) u105 105),(R u97 Z4220 97),(R Z7408 u122 122)⟩,⟨Z777,(R u112 Z2482 112),(R Z6065 u99 99),(R (R Z7536 u99 99) u122 122)⟩,⟨Z1255,(R (R Z3153 u117 117) u121 121),(R Z6621 u101 101),(R (R Z7701 u89 89) u99 99)⟩,⟨(R u32 Z1630 32),Z3644,(R Z7124 u89 89),(R u32 Z1630 32)⟩⟩,⟨⟨Z353,(R u112 Z2285 112),Z4740,(R (R Z7445 u98 98) u101 101)⟩,⟨(R u83 Z967 83),(R u49 Z2693 49),(R Z6221 u122 122),(R (R (R Z7633 u85 85) u89 89) u98 98)⟩,⟨(R (R Z1385 u11 11) u19 19),(R u48 (R u32 Z3280 32) 48),(R (R Z6975 u85 85) u105 105),(R (R Z7727 u89 89) u122 122)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3758,(R Z7152 u105 105),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R u48 Z2350 48),Z5216,Z7484⟩,⟨Z1051,Z2822,(R (R Z6465 u85 85) u105 105),(R (R (R Z7652 u85 85) u99 99) u101 101)⟩,⟨Z1483,Z3446,(R Z7020 u105 105),(R (R (R Z7769 u99 99) u101 101) u105 105)⟩,⟨Z1924,Z3842,(R (R Z7228 u85 85) u98 98),Z1924⟩⟩,⟨⟨Z676,(R u112 Z2429 112),Z5550,(R (R Z7514 u89 89) u101 101)⟩,⟨(R u83 Z1181 83),(R (R Z3023 u51 51) u57 57),(R Z6556 u98 98),(R Z7676 u85 85)⟩,⟨(R u96 Z1548 96),Z3542,(R Z7092 u122 122),(R (R Z7812 u101 101) u122 122)⟩,⟨(R (R Z2029 u99 99) u101 101),Z3881,(R Z7263 u99 99),(R (R Z2029 u99 99) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u3 Z113 3) u4 4) u11 11) u19 19),(R u112 Z2070 112),(R u97 Z4052 97),(R Z7271 u101 101)⟩,⟨Z714,(R u48 Z2460 48),Z5565,(R (R Z7522 u98 98) u99 99)⟩,⟨(R Z1198 u85 85),Z3052,(R (R Z6572 u99 99) u101 101),(R (R Z7686 u85 85) u122 122)⟩,⟨(R u96 Z1561 96),Z3560,(R (R Z7111 u85 85) u105 105),(R (R Z7827 u105 105) u122 122)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z2214 u11 11),(R u97 Z4392 97),(R (R Z7427 u85 85) u105 105)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2645,(R Z6132 u98 98),(R Z7542 u101 101)⟩,⟨Z1309,(R Z3184 u54 54),(R Z6890 u89 89),(R (R Z7706 u89 89) u101 101)⟩,⟨(R u96 Z1643 96),Z3670,(R (R Z7129 u98 98) u101 101),(R u96 Z1643 96)⟩⟩,⟨⟨Z403,Z2306,Z4924,(R (R Z7454 u99 99) u105 105)⟩,⟨Z989,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6365 u99 99),(R (R Z7639 u85 85) u89 89)⟩,⟨(R u83 (R u75 Z1406 75) 83),(R u112 (R u96 Z3310 96) 112),(R (R Z6992 u98 98) u99 99),(R (R (R Z7738 u98 98) u99 99) u122 122)⟩,⟨(R u3 Z1774 3),Z3765,(R Z7167 u122 122),(R u3 Z1774 3)⟩⟩,⟨⟨(R u68 Z605 68),(R u48 Z2364 48),Z5239,(R (R Z7502 u85 85) u98 98)⟩,⟨Z1101,Z2840,(R (R Z6481 u85 85) u122 122),(R (R (R Z7660 u85 85) u101 101) u105 105)⟩,⟨Z1502,Z3488,(R Z7050 u122 122),(R (R Z7775 u99 99) u101 101)⟩,⟨(R (R Z1972 u98 98) u101 101),Z3855,(R (R Z7235 u85 85) u122 122),(R (R Z1972 u98 98) u101 101)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R u97 Z4080 97),Z7288⟩,⟨Z720,(R u112 Z2472 112),Z5764,(R (R Z7528 u98 98) u122 122)⟩,⟨(R u96 Z1232 96),(R Z3104 u122 122),(R Z6600 u99 99),(R (R (R Z7690 u89 89) u98 98) u105 105)⟩,⟨(R u32 Z1582 32),Z3589,(R Z7116 u85 85),(R u32 Z1582 32)⟩⟩,⟨⟨Z320,(R u48 Z2247 48),(R u97 Z4536 97),(R Z7432 u85 85)⟩,⟨Z894,(R (R Z2650 u50 50) u51 51),Z6148,(R Z7546 u105 105)⟩,⟨Z1317,Z3235,Z6899,(R (R Z7711 u89 89) u101 101)⟩,⟨(R u96 Z1649 96),Z3701,(R (R Z7142 u99 99) u122 122),(R u96 Z1649 96)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2315,Z5194,(R Z7462 u101 101)⟩,⟨(R u83 (R u68 Z1021 68) 83),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6389 u122 122),(R (R (R Z7643 u85 85) u98 98) u99 99)⟩,⟨(R u96 Z1446 96),Z3339,(R (R Z7006 u99 99) u122 122),(R (R (R Z7745 u98 98) u101 101) u122 122)⟩,⟨Z1821,Z3773,(R Z7191 u89 89),Z1821⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R u112 Z2389 112),Z5337,(R Z7506 u85 85)⟩,⟨(R u118 Z1140 118),Z2965,(R (R Z6493 u89 89) u98 98),(R (R Z7665 u85 85) u101 101)⟩,⟨(R Z1516 u85 85),Z3496,Z7080,(R (R Z7795 u99 99) u122 122)⟩,⟨Z1993,Z3868,(R (R Z7240 u89 89) u101 101),Z1993⟩⟩⟩,⟨⟨⟨Z247,Z2145,(R u97 Z4200 97),(R Z7402 u99 99)⟩,⟨(R Z749 u11 11),(R u112 Z2477 112),(R Z6061 u98 98),(R (R Z7532 u99 99) u105 105)⟩,⟨(R u96 Z1241 96),(R Z3130 u57 57),(R Z6608 u101 101),(R (R (R Z7697 u89 89) u99 99) u101 101)⟩,⟨(R u96 Z1604 96),Z3637,(R (R Z7120 u89 89) u101 101),(R u96 Z1604 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u112 Z2275 112),Z4734,(R (R Z7436 u89 89) u101 101)⟩,⟨(R (R Z930 u66 66) u81 81),(R (R Z2677 u114 114) u115 115),(R Z6197 u99 99),(R Z7551 u105 105)⟩,⟨(R (R Z1357 u89 89) u122 122),Z3255,(R Z6950 u99 99),(R (R Z7716 u89 89) u105 105)⟩,⟨(R u96 Z1656 96),Z3716,(R (R Z7149 u101 101) u122 122),(R u96 Z1656 96)⟩⟩,⟨⟨(R u75 Z544 75),(R (R Z2342 u101 101) u105 105),Z5212,(R Z7476 u122 122)⟩,⟨(R u83 (R u68 Z1025 68) 83),Z2797,(R (R Z6457 u85 85) u99 99),(R (R (R Z7649 u85 85) u98 98) u122 122)⟩,⟨Z1466,Z3417,(R Z7015 u101 101),(R (R Z7753 u98 98) u105 105)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3823,(R Z7207 u101 101),(R (R Z1894 u5 5) u33 33)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u48 Z2410 48),Z5543,(R Z7511 u85 85)⟩,⟨Z1164,Z2999,(R (R Z6540 u98 98) u101 101),(R (R Z7672 u85 85) u105 105)⟩,⟨(R u32 Z1535 32),Z3524,(R Z7086 u99 99),(R Z7804 u101 101)⟩,⟨(R (R Z2024 u99 99) u101 101),Z3874,(R (R Z7258 u99 99) u105 105),(R (R Z2024 u99 99) u101 101)⟩⟩⟩,⟨⟨⟨Z288,(R (R (R Z2186 u98 98) u105 105) u122 122),(R u97 Z4228 97),Z7409⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2483 112),(R Z6068 u99 99),(R Z7537 u99 99)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z3156 u117 117) u121 121),(R Z6623 u101 101),(R (R (R Z7702 u89 89) u99 99) u122 122)⟩,⟨(R u32 Z1634 32),Z3649,(R (R Z7125 u89 89) u122 122),(R u32 Z1634 32)⟩⟩,⟨⟨(R u68 Z380 68),(R u112 Z2287 112),Z4769,(R (R Z7446 u98 98) u105 105)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R u49 Z2694 49),Z6293,(R (R (R Z7634 u85 85) u89 89) u99 99)⟩,⟨(R u83 (R u75 Z1394 75) 83),(R u48 (R u32 Z3284 32) 48),(R Z6981 u85 85),(R Z7728 u89 89)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3759,(R Z7154 u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u48 Z2359 48),Z5217,Z7485⟩,⟨(R (R Z1065 u5 5) u17 17),(R (R Z2834 u115 115) u117 117),(R (R Z6468 u85 85) u105 105),(R (R (R Z7653 u85 85) u99 99) u105 105)⟩,⟨Z1484,Z3447,(R Z7041 u85 85),(R (R Z7770 u99 99) u101 101)⟩,⟨Z1925,Z3847,(R (R Z7229 u85 85) u99 99),Z1925⟩⟩,⟨⟨Z702,(R u112 Z2430 112),Z5555,(R (R Z7515 u89 89) u105 105)⟩,⟨Z1184,(R (R Z3025 u51 51) u57 57),(R (R Z6557 u98 98) u122 122),(R (R Z7682 u85 85) u122 122)⟩,⟨(R u96 Z1556 96),Z3553,(R (R Z7107 u85 85) u89 89),(R Z7813 u101 101)⟩,⟨(R u48 Z2032 48),Z3883,(R Z7264 u99 99),(R u48 Z2032 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R u112 Z2074 112),(R u97 Z4056 97),(R Z7274 u105 105)⟩,⟨Z717,(R u48 Z2464 48),Z5581,(R (R Z7523 u98 98) u101 101)⟩,⟨(R u32 Z1203 32),Z3054,(R Z6580 u99 99),(R Z7687 u85 85)⟩,⟨(R u32 Z1574 32),Z3561,(R Z7112 u85 85),(R Z7829 u105 105)⟩⟩,⟨⟨Z300,(R u75 Z2234 75),(R u97 Z4404 97),(R Z7428 u85 85)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2646,(R Z6136 u99 99),(R (R Z7543 u101 101) u122 122)⟩,⟨Z1314,(R u118 Z3193 118),(R Z6893 u101 101),(R (R Z7708 u89 89) u101 101)⟩,⟨(R u96 Z1644 96),Z3675,(R (R Z7134 u98 98) u122 122),(R u96 Z1644 96)⟩⟩,⟨⟨Z459,Z2312,Z4926,(R (R Z7458 u99 99) u122 122)⟩,⟨(R (R Z1010 u4 4) u19 19),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6367 u99 99),(R (R (R Z7640 u85 85) u89 89) u122 122)⟩,⟨(R u96 Z1440 96),Z3318,(R (R Z7001 u99 99) u101 101),(R (R Z7740 u98 98) u99 99)⟩,⟨(R u3 Z1783 3),Z3767,Z7169,(R u3 Z1783 3)⟩⟩,⟨⟨(R u68 Z606 68),(R u112 Z2378 112),Z5241,(R (R Z7503 u85 85) u99 99)⟩,⟨(R u118 Z1134 118),(R Z2864 u54 54),(R (R Z6484 u85 85) u122 122),(R (R Z7661 u85 85) u101 101)⟩,⟨Z1508,Z3491,Z7052,(R (R Z7778 u99 99) u105 105)⟩,⟨Z1977,Z3856,(R Z7236 u85 85),Z1977⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R u97 Z4124 97),Z7289⟩,⟨Z721,(R u112 Z2474 112),Z5765,(R Z7529 u98 98)⟩,⟨(R u96 Z1235 96),Z3105,(R (R Z6604 u101 101) u105 105),(R (R Z7693 u89 89) u98 98)⟩,⟨(R u96 Z1599 96),Z3613,(R Z7117 u85 85),(R u96 Z1599 96)⟩⟩,⟨⟨Z334,(R u48 Z2253 48),(R u97 Z4620 97),(R Z7433 u85 85)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z2652 u50 50) u51 51),Z6177,(R Z7548 u105 105)⟩,⟨Z1327,Z3236,Z6900,(R (R Z7712 u89 89) u105 105)⟩,⟨(R u96 Z1651 96),Z3703,(R (R Z7145 u101 101) u105 105),(R u96 Z1651 96)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z2319,Z5198,(R (R Z7465 u101 101) u122 122)⟩,⟨(R u83 Z1022 83),Z2787,(R (R Z6449 u85 85) u89 89),(R (R (R Z7644 u85 85) u98 98) u101 101)⟩,⟨(R u96 Z1450 96),Z3343,(R Z7008 u99 99),(R (R Z7746 u98 98) u101 101)⟩,⟨(R (R Z1865 u98 98) u99 99),Z3774,Z7201,(R (R Z1865 u98 98) u99 99)⟩⟩,⟨⟨Z647,(R u112 Z2390 112),Z5374,(R Z7508 u85 85)⟩,⟨(R u118 Z1141 118),(R (R Z2967 u50 50) u57 57),(R (R Z6495 u89 89) u98 98),(R (R Z7666 u85 85) u101 101)⟩,⟨(R (R Z1517 u85 85) u89 89),Z3510,Z7081,(R (R Z7799 u101 101) u105 105)⟩,⟨Z1996,Z3869,(R Z7244 u89 89),Z1996⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z2146,(R u97 Z4212 97),(R Z7403 u101 101)⟩,⟨(R u75 Z761 75),(R u112 Z2478 112),(R Z6062 u98 98),(R Z7533 u99 99)⟩,⟨(R u96 Z1244 96),(R Z3131 u57 57),(R Z6616 u101 101),(R (R (R Z7698 u89 89) u99 99) u105 105)⟩,⟨(R u96 Z1605 96),Z3639,(R (R Z7121 u89 89) u105 105),(R u96 Z1605 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u112 Z2279 112),Z4736,(R (R Z7437 u89 89) u105 105)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z2678 u114 114) u115 115),(R Z6199 u99 99),(R Z7561 u122 122)⟩,⟨(R (R Z1358 u89 89) u122 122),Z3262,(R Z6952 u105 105),(R (R Z7717 u89 89) u105 105)⟩,⟨(R u96 Z1658 96),Z3735,(R Z7150 u101 101),(R u96 Z1658 96)⟩⟩,⟨⟨(R u75 Z548 75),(R (R Z2346 u101 101) u105 105),Z5213,Z7477⟩,⟨Z1044,Z2807,(R (R Z6460 u85 85) u99 99),(R (R Z7650 u85 85) u98 98)⟩,⟨Z1472,Z3437,(R Z7018 u105 105),(R Z7765 u98 98)⟩,⟨(R (R Z1896 u5 5) u33 33),Z3828,(R Z7208 u105 105),(R (R Z1896 u5 5) u33 33)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u48 Z2411 48),Z5547,(R (R Z7512 u89 89) u98 98)⟩,⟨(R Z1174 u19 19),(R (R Z3020 u51 51) u57 57),(R (R Z6541 u98 98) u105 105),(R Z7674 u85 85)⟩,⟨(R u96 Z1546 96),Z3525,(R Z7087 u101 101),(R (R Z7805 u101 101) u122 122)⟩,⟨(R (R Z2025 u99 99) u101 101),Z3875,(R Z7261 u99 99),(R (R Z2025 u99 99) u101 101)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z2187 u98 98) u105 105) u122 122),(R u97 Z4248 97),Z7410⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2484 112),Z6080,(R Z7538 u99 99)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z3157 u117 117) u121 121),(R (R Z6641 u105 105) u122 122),(R (R Z7703 u89 89) u99 99)⟩,⟨(R u32 Z1637 32),Z3661,(R Z7126 u89 89),(R u32 Z1637 32)⟩⟩,⟨⟨Z382,Z2292,Z4921,(R (R Z7450 u98 98) u122 122)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u49 Z2698 49),(R Z6353 u85 85),(R (R (R Z7635 u85 85) u89 89) u101 101)⟩,⟨(R u83 Z1395 83),(R u112 (R u96 Z3300 96) 112),(R (R Z6983 u89 89) u99 99),(R Z7729 u89 89)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3760,(R (R Z7155 u105 105) u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u48 Z2360 48),Z5222,(R Z7486 u122 122)⟩,⟨(R (R Z1067 u5 5) u17 17),(R (R Z2835 u115 115) u117 117),(R Z6469 u85 85),(R (R Z7656 u85 85) u99 99)⟩,⟨Z1485,Z3460,(R Z7042 u89 89),(R (R Z7772 u99 99) u101 101)⟩,⟨Z1929,Z3849,(R (R Z7230 u85 85) u101 101),Z1929⟩⟩,⟨⟨Z703,(R u112 Z2432 112),Z5562,(R (R Z7519 u89 89) u122 122)⟩,⟨(R u83 Z1191 83),Z3044,(R Z6568 u98 98),(R Z7683 u85 85)⟩,⟨(R u96 Z1557 96),Z3555,(R (R Z7108 u85 85) u98 98),(R Z7814 u101 101)⟩,⟨(R u48 Z2041 48),Z3886,(R (R Z7265 u101 101) u105 105),(R u48 Z2041 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z2084,(R u97 Z4064 97),(R Z7276 u105 105)⟩,⟨Z718,(R u48 Z2469 48),Z5603,(R (R Z7524 u98 98) u105 105)⟩,⟨(R u32 Z1216 32),(R Z3100 u122 122),(R Z6588 u99 99),(R (R (R Z7688 u89 89) u98 98) u99 99)⟩,⟨(R u32 Z1579 32),Z3574,(R Z7114 u85 85),(R u32 Z1579 32)⟩⟩,⟨⟨(R u3 Z307 3),(R (R Z2236 u99 99) u105 105),(R u97 Z4440 97),(R Z7430 u85 85)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2647,(R Z6137 u101 101),(R Z7544 u101 101)⟩,⟨Z1315,Z3211,(R Z6894 u105 105),(R (R (R Z7709 u89 89) u101 101) u122 122)⟩,⟨(R u96 Z1647 96),Z3697,(R (R Z7137 u99 99) u101 101),(R u96 Z1647 96)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z2313,Z4933,(R Z7460 u99 99)⟩,⟨(R u83 (R u68 Z1018 68) 83),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6372 u101 101),(R (R Z7641 u85 85) u89 89)⟩,⟨(R u96 Z1444 96),Z3322,(R (R Z7002 u99 99) u105 105),(R (R (R Z7741 u98 98) u101 101) u105 105)⟩,⟨(R (R Z1786 u33 33) u51 51),Z3769,Z7172,(R (R Z1786 u33 33) u51 51)⟩⟩,⟨⟨Z618,(R u112 Z2386 112),Z5330,(R (R Z7504 u85 85) u101 101)⟩,⟨(R u118 Z1137 118),(R u118 Z2867 118),(R Z6485 u85 85),(R (R Z7663 u85 85) u101 101)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3493,(R Z7071 u89 89),(R (R (R Z7779 u99 99) u105 105) u122 122)⟩,⟨Z1989,Z3861,(R Z7237 u85 85),Z1989⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z2136,(R u97 Z4192 97),(R Z7399 u85 85)⟩,⟨Z723,(R u112 Z2475 112),Z5767,(R Z7530 u98 98)⟩,⟨(R u96 Z1236 96),Z3108,(R Z6605 u101 101),(R (R Z7695 u89 89) u98 98)⟩,⟨(R u96 Z1600 96),Z3614,(R (R Z7118 u89 89) u98 98),(R u96 Z1600 96)⟩⟩,⟨⟨Z336,(R u112 Z2269 112),(R u97 Z4676 97),(R (R Z7434 u89 89) u98 98)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z2675 u114 114) u115 115),(R Z6185 u85 85),(R (R Z7549 u105 105) u122 122)⟩,⟨(R Z1354 u89 89),Z3248,(R Z6910 u105 105),(R (R Z7714 u89 89) u105 105)⟩,⟨(R u96 Z1652 96),Z3704,(R Z7146 u101 101),(R u96 Z1652 96)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2331,Z5200,(R Z7466 u101 101)⟩,⟨(R u83 (R u68 Z1023 68) 83),Z2795,(R (R Z6453 u85 85) u98 98),(R (R (R Z7645 u85 85) u98 98) u105 105)⟩,⟨(R u96 Z1456 96),Z3372,(R (R Z7009 u101 101) u105 105),(R (R Z7747 u98 98) u101 101)⟩,⟨Z1873,Z3794,(R Z7205 u98 98),Z1873⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u48 Z2402 48),Z5393,(R (R Z7509 u85 85) u122 122)⟩,⟨(R Z1142 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z6504 u89 89) u101 101),(R (R Z7669 u85 85) u105 105)⟩,⟨(R (R Z1518 u85 85) u89 89),Z3521,(R Z7083 u85 85),(R (R (R Z7800 u101 101) u105 105) u122 122)⟩,⟨Z2013,Z3871,(R (R Z7249 u98 98) u101 101),Z2013⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z2156,(R u97 Z4216 97),(R Z7404 u105 105)⟩,⟨Z774,(R u112 Z2479 112),(R Z6064 u98 98),(R Z7535 u99 99)⟩,⟨(R u96 Z1245 96),(R (R Z3152 u117 117) u121 121),(R (R Z6620 u101 101) u122 122),(R (R Z7699 u89 89) u99 99)⟩,⟨(R u96 Z1606 96),Z3641,(R Z7122 u89 89),(R u96 Z1606 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u112 Z2281 112),Z4737,(R Z7443 u89 89)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u49 Z2692 49),(R Z6205 u105 105),Z7566⟩,⟨Z1360,(R u48 (R u32 Z3274 32) 48),(R (R Z6973 u85 85) u99 99),(R Z7719 u89 89)⟩,⟨Z1723,Z3756,(R Z7151 u101 101),Z1723⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z2347 u101 101) u105 105),Z5215,(R Z7483 u122 122)⟩,⟨Z1046,(R Z2810 u51 51),(R (R Z6464 u85 85) u101 101),(R (R Z7651 u85 85) u98 98)⟩,⟨Z1477,Z3445,(R (R Z7019 u105 105) u122 122),(R Z7768 u98 98)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3830,(R Z7212 u122 122),(R (R Z1897 u5 5) u33 33)⟩⟩,⟨⟨Z671,(R u112 Z2428 112),Z5548,(R (R Z7513 u89 89) u99 99)⟩,⟨(R u83 Z1180 83),(R (R Z3021 u51 51) u57 57),(R Z6548 u98 98),(R (R Z7675 u85 85) u122 122)⟩,⟨(R u96 Z1547 96),Z3536,(R Z7088 u105 105),(R Z7807 u101 101)⟩,⟨(R (R Z2026 u99 99) u101 101),Z3880,(R (R Z7262 u99 99) u122 122),(R (R Z2026 u99 99) u101 101)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z2189,(R u97 Z4328 97),(R (R Z7424 u85 85) u98 98)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2487 112),Z6088,(R (R Z7539 u101 101) u105 105)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3158,Z6660,(R (R Z7704 u89 89) u99 99)⟩,⟨(R u32 Z1639 32),Z3665,(R Z7127 u89 89),(R u32 Z1639 32)⟩⟩,⟨⟨(R u68 Z385 68),Z2295,Z4922,(R Z7452 u98 98)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u49 Z2699 49),(R Z6357 u89 89),(R (R (R Z7636 u85 85) u89 89) u105 105)⟩,⟨(R u83 (R u75 Z1403 75) 83),(R u112 (R u96 Z3306 96) 112),(R (R Z6984 u89 89) u101 101),(R Z7732 u89 89)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3761,(R Z7157 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),(R u48 Z2361 48),Z5236,Z7488⟩,⟨(R (R Z1068 u5 5) u17 17),(R (R Z2836 u115 115) u117 117),(R Z6472 u85 85),(R (R (R Z7657 u85 85) u99 99) u122 122)⟩,⟨Z1486,Z3465,(R Z7045 u101 101),(R (R (R Z7773 u99 99) u101 101) u122 122)⟩,⟨Z1931,Z3852,(R (R Z7231 u85 85) u105 105),Z1931⟩⟩,⟨⟨Z705,(R u112 Z2433 112),Z5563,(R Z7520 u89 89)⟩,⟨(R u83 Z1192 83),(R (R Z3047 u115 115) u121 121),(R (R Z6569 u99 99) u101 101),(R Z7684 u85 85)⟩,⟨(R u96 Z1558 96),Z3557,(R (R Z7109 u85 85) u99 99),(R (R Z7815 u101 101) u122 122)⟩,⟨(R u112 Z2058 112),(R u97 Z3976 97),(R (R Z7269 u101 101) u122 122),(R u112 Z2058 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12548 ok12548)
