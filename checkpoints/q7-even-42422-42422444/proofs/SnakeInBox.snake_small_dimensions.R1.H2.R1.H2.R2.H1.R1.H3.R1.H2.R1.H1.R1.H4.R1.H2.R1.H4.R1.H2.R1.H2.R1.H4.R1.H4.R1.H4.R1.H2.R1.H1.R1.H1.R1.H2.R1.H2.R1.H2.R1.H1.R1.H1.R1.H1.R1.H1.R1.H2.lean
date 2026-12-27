import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s19664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 882780298319118344) (lf 90117) (lf 90117)) (node (lf 135252279746710) (lf 909835989533900868) (lf 135252279746710) (lf 135252279746710)) (lf 136905372803241) (lf 1144003925214478352)) (node (node (lf 14295474329) (lf 1044913185855160334) (lf 14295474329) (lf 14295474329)) (lf 4228243487) (lf 136905708437736) (lf 954855490918711336)) (node (node (lf 10551816850933027127310) (lf 137452510691350) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 127556839325832) (lf 3277083) (lf 918844288233209928)) (node (node (lf 103365905588388) (lf 1071984265669705764) (lf 103365905588388) (lf 103365905588388)) (lf 14430036119) (lf 3359063) (lf 1107967979624341526))) (node (node (node (lf 92369178460297) (lf 1071984263790657544) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416622761) (lf 137452511084614) (lf 12416622761) (lf 12416622761)) (lf 13577380161131920359472) (lf 927831143637172248)) (node (node (lf 100615985504407) (lf 137452510625806) (lf 100615985504407) (lf 100615985504407)) (lf 401441) (lf 1711438235534327868) (lf 1116987276527599660)) (node (node (lf 29140078370853) (lf 130852218781722) (lf 29140078370853) (lf 29140078370853)) (lf 183623811194894) (lf 3227943) (lf 1144027565989544014)) (node (node (lf 3288719401) (lf 1107993268392067110) (lf 3288719401) (lf 3288719401)) (lf 14698569883) (lf 3441009) (lf 127556905869416))) (node (node (node (lf 112711552966797) (lf 1107962482066243596) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451705696443) (lf 2048202) (lf 137451705696443) (lf 137451705696443)) (lf 66528305913909) (lf 1134996726765027356)) (node (node (lf 32437673631771) (lf 909817294748942358) (lf 32437673631771) (lf 32437673631771)) (lf 46734143692805) (lf 1148555360443678910) (lf 900818892459933748)) (node (node (lf 22542605918217) (lf 1108016360552579098) (lf 22542605918217) (lf 22542605918217)) (lf 5436465169) (lf 3424565) (lf 1144052854756982908)) (node (node (lf 16174686353) (lf 1949734) (lf 16174686353) (lf 16174686353)) (lf 8389369885) (lf 3219847) (lf 675614713446580232))) (node (node (node (lf 113260302041231) (lf 693632410490978318) (lf 113260302041231) (lf 113260302041231)) (lf 12685107357) (lf 1684412239320891446) (lf 954852741804097566)) (node (node (lf 119859250954395) (lf 10066739222) (lf 119859250954395) (lf 119859250954395)) (lf 1646665) (lf 3514795) (lf 963877534855512118)) (node (node (lf 1044936279962452104) (lf 1107975676205875236) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 12544308438262711230546) (lf 3293511) (lf 9298077833243826683932)) (node (node (lf 16443154597) (lf 1044943972181000242) (lf 16443154597) (lf 16443154597)) (lf 1876131) (lf 878285499884830736) (lf 909817293809418248)))) (node (node (node (node (lf 4630585349) (lf 130851010920456) (lf 4630585349) (lf 4630585349)) (node (lf 3825655849) (lf 13557596228) (lf 3825655849) (lf 3825655849)) (lf 1080992018976014504) (lf 878288798956634136)) (node (node (lf 14228357272) (lf 1107963581577871374) (lf 14228357272) (lf 14228357272)) (lf 12819325103) (lf 140204713140443) (lf 1116985077504344104)) (node (node (lf 105014032031887) (lf 135249997512726) (lf 105014032031887) (lf 105014032031887)) (lf 119860593516738) (lf 3473693) (lf 1080973872671359048)) (node (node (lf 1433647) (lf 1099009161968910372) (lf 1433647) (lf 1433647)) (lf 5973401673) (lf 3440987) (lf 882795691481792545))) (node (node (node (lf 106507) (lf 1108016359344619528) (lf 106507) (lf 106507)) (node (lf 16711622825) (lf 135253218738246) (lf 16711622825) (lf 16711622825)) (lf 16175186096) (lf 1144003925751349272)) (node (node (lf 117659959230615) (lf 15973072910) (lf 117659959230615) (lf 117659959230615)) (lf 1564849) (lf 16980590780) (lf 819750800632234030)) (node (node (lf 99517413531813) (lf 1107970178647736346) (lf 99517413531813) (lf 99517413531813)) (lf 113813078204559) (lf 3408169) (lf 1135023665269669972)) (node (node (lf 3288670225) (lf 130855171833894) (lf 3288670225) (lf 3288670225)) (lf 138003407855819) (lf 3539313) (lf 76974940848136))) (node (node (node (lf 112161730035853) (lf 108861046964236) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124085) (lf 137455463907446) (lf 4094124085) (lf 4094124085)) (lf 139104933028053) (lf 774708756708950046)) (node (node (lf 50029859659787) (lf 891795194289373206) (lf 50029859659787) (lf 50029859659787)) (lf 117111747322053) (lf 1056881) (lf 963869287243235380)) (node (node (lf 57727649128457) (lf 891802890870767652) (lf 57727649128457) (lf 57727649128457)) (lf 7583965257) (lf 3375425) (lf 6862873421732043227152)) (node (node (lf 168229171806259) (lf 135255903092774) (lf 168229171806259) (lf 168229171806259)) (lf 1794207) (lf 3441021) (lf 8559964864919107715080))) (node (node (node (lf 82208726765350394861289480) (lf 909817294212071438) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16980091061) (lf 1144050661371822294) (lf 1080953531370700830)) (node (node (lf 10478164998020239958042) (lf 7305793441184017317910) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 57730333745223) (lf 3440913) (lf 1135007172595253302)) (node (node (lf 368651) (lf 108862657576996) (lf 368651) (lf 368651)) (lf 16443416787) (lf 3457357) (lf 7379517371482252951582)) (node (node (lf 31339772698647) (lf 137452241600562) (lf 31339772698647) (lf 31339772698647)) (lf 15638241477) (lf 756694357259911184) (lf 9076536749378697986056)))) (node (node (node (node (lf 1122313) (lf 7748515291257270468616) (lf 1122313) (lf 1122313)) (node (lf 3825639449) (lf 127556503011396) (lf 3825639449) (lf 3825639449)) (lf 140203773255855) (lf 783715955561054232)) (node (node (lf 30238650343447) (lf 909834886398377998) (lf 30238650343447) (lf 30238650343447)) (lf 12819292319) (lf 1144052860663513306) (lf 810742501865848876)) (node (node (lf 10671546511) (lf 137454926610454) (lf 10671546511) (lf 10671546511)) (lf 12249052440094493409292) (lf 3440927) (lf 954875282128011340)) (node (node (lf 131403519221903) (lf 13556400166) (lf 131403519221903) (lf 131403519221903)) (lf 8120901717) (lf 3440993) (lf 135247849373729))) (node (node (node (lf 1155085) (lf 1071934786035105804) (lf 1155085) (lf 1155085)) (node (lf 33539064487963) (lf 130855978221650) (lf 33539064487963) (lf 33539064487963)) (lf 16846332147) (lf 783715955829489692)) (node (node (lf 10330573028833030774806) (lf 9076897040647423164430) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 104466222612656) (lf 1720445434923499582) (lf 927837191689322542)) (node (node (lf 1026919682362613922) (lf 9076689881661633511450) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 16040714439) (lf 3522857) (lf 1117010366271782998)) (node (node (lf 11879702697) (lf 127556905664550) (lf 11879702697) (lf 11879702697)) (lf 6241869901) (lf 3252619) (lf 639585916427550728))) (node (node (node (lf 43433863553039) (lf 127552744914956) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074925) (lf 1099009166532313192) (lf 4094074925) (lf 4094074925)) (lf 9298276040563618513076) (lf 878300893987373086)) (node (node (lf 10404369013426366930954) (lf 10066640918) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1630279) (lf 3227907) (lf 1135006073083625524)) (node (node (lf 128104984289445) (lf 130852889870372) (lf 128104984289445) (lf 128104984289445)) (lf 185823237144659) (lf 3506497) (lf 6641539518842936737816)) (node (node (lf 64325524299827) (lf 137455463219238) (lf 64325524299827) (lf 64325524299827)) (lf 2089167) (lf 3359103) (lf 1125982379341692936))) (node (node (node (lf 79724190736521) (lf 1071946880797409294) (lf 79724190736521) (lf 79724190736521)) (lf 1564735) (lf 2039929) (lf 783718705078321192)) (node (node (lf 12684861595) (lf 1071965573032230934) (lf 12684861595) (lf 12684861595)) (lf 99135754527527676485877768) (lf 3277079) (lf 954865386523361338)) (node (node (lf 1342104577880981514) (lf 1126008769500200996) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 65426781003847) (lf 3162451) (lf 9298113888429124780108)) (node (node (lf 65424633258007) (lf 135253487173682) (lf 65424633258007) (lf 65424633258007)) (lf 1908841) (lf 819744752043212816) (lf 891787497707978760)))) (node (node (node (node (lf 40134926082057) (lf 13557104648) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639157) (lf 945866985710436422) (lf 12416639157) (lf 12416639157)) (lf 139654017433774) (lf 837759151089598488)) (node (node (lf 1252030385236410391) (lf 108861181181966) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 516145) (lf 2072701) (lf 918828892922937388)) (node (node (lf 270361) (lf 90170288537626) (lf 270361) (lf 270361)) (lf 13758972044) (lf 3178789) (lf 1144026466477916236)) (node (node (lf 130853696299150) (lf 15972319270) (lf 130853696299150) (lf 130853696299150)) (lf 1558296054712647706) (lf 3178857) (lf 13153894433))) (node (node (node (lf 42334217805837) (lf 7305649320498383061004) (lf 42334217805837) (lf 42334217805837)) (node (lf 11584834534455804051482) (lf 1108013065238921320) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16846315731) (lf 900809546141335580)) (node (node (lf 101715094462601) (lf 1125984579304505366) (lf 101715094462601) (lf 101715094462601)) (lf 1728707) (lf 140204578824383) (lf 1135002774548742190)) (node (node (lf 161631833489447) (lf 137452510724122) (lf 161631833489447) (lf 161631833489447)) (lf 1071970524325265550) (lf 3277107) (lf 1117024659922944112)) (node (node (lf 11879686289) (lf 16778870822) (lf 11879686289) (lf 11879686289)) (lf 8389369941) (lf 3424633) (lf 7748272096877392019464))) (node (node (node (lf 96217938927759) (lf 675618012786769934) (lf 96217938927759) (lf 96217938927759)) (lf 8389107757) (lf 69827109511255) (lf 900809546275553310)) (node (node (lf 120409073885339) (lf 882787994900512790) (lf 120409073885339) (lf 120409073885339)) (lf 179226167328839) (lf 3326211) (lf 918834390481076278)) (node (node (lf 128105521160329) (lf 891802890870865956) (lf 128105521160329) (lf 128105521160329)) (lf 1089990970819895490) (lf 3293509) (lf 6715425574329711493144)) (node (node (lf 11363716799950966136868) (lf 130855037599794) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 663585) (lf 3473791) (lf 738665108229881864))) (node (node (node (lf 96766755192972) (lf 882783596853903374) (lf 96766755192972) (lf 96766755192972)) (lf 8523341883) (lf 136905775554793) (lf 900812295390167080)) (node (node (lf 1302559) (lf 1044946174291542038) (lf 1302559) (lf 1302559)) (lf 128106595131529) (lf 3473689) (lf 1116994973108994106)) (node (node (lf 3020201997) (lf 1098989370759610404) (lf 3020201997) (lf 3020201997)) (lf 12618104419557713788950) (lf 3293523) (lf 675616918576742412)) (node (node (lf 135802102669463) (lf 2048050) (lf 135802102669463) (lf 135802102669463)) (lf 66527500509225) (lf 927831143100301328) (lf 130851010822152))))) (node (node (node (node (node (lf 17314168836) (lf 891787497708077064) (lf 17314168836) (lf 17314168836)) (node (lf 135252682399894) (lf 108864805060676) (lf 135252682399894) (lf 135252682399894)) (lf 136904835670185) (lf 734172511369134104)) (node (node (lf 14295670937) (lf 9529769998) (lf 14295670937) (lf 14295670937)) (lf 8523341871) (lf 136905708437688) (lf 963862690173468712)) (node (node (lf 10551816850933027094542) (lf 1071972170102095894) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 127556839309448) (lf 3293467) (lf 927851485340483656)) (node (node (lf 96768634421388) (lf 9076843009546522525732) (lf 96768634421388) (lf 96768634421388)) (lf 16577650839) (lf 3424599) (lf 738675003700289562))) (node (node (node (lf 109961364504713) (lf 9003056017858387312648) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622745) (lf 1071984267951407174) (lf 12416622745) (lf 12416622745)) (lf 13577380161131920359472) (lf 963859940656201752)) (node (node (lf 118208171548823) (lf 1071972169565224974) (lf 118208171548823) (lf 118208171548823)) (lf 96718788214909369626001440) (lf 14020102025498824769596) (lf 1135001675037114412)) (node (node (lf 29139809902597) (lf 1107970178647638042) (lf 29139809902597) (lf 29139809902597)) (lf 1504246261309030414) (lf 3260711) (lf 963886879429279828)) (node (node (lf 7583703087) (lf 111063962533926) (lf 7583703087) (lf 7583703087)) (lf 16846119115) (lf 3457393) (lf 1654817))) (node (node (node (lf 94568470151309) (lf 1107962482066341900) (lf 94568470151309) (lf 94568470151309)) (node (lf 137451571470490) (lf 134156392153204) (lf 137451571470490) (lf 137451571470490)) (lf 68727329169461) (lf 1144003926019784732)) (node (node (lf 50029859676187) (lf 1071946881334280214) (lf 50029859676187) (lf 50029859676187)) (lf 1459208065542299652) (lf 1056895) (lf 918833290969448500)) (node (node (lf 57727112241189) (lf 137454926643226) (lf 57727112241189) (lf 57727112241189)) (lf 5436448841) (lf 3359031) (lf 5829855753602429288464)) (node (node (lf 32439284441139) (lf 16509747238) (lf 32439284441139) (lf 32439284441139)) (lf 1794263) (lf 3375485) (lf 675614714251886600))) (node (node (node (lf 113261375783055) (lf 9076491716680959082510) (lf 113261375783055) (lf 113261375783055)) (lf 16980091067) (lf 1684415537855774774) (lf 954870333990141982)) (node (node (lf 119859250970779) (lf 130851950444566) (lf 119859250970779) (lf 119859250970779)) (lf 48933166964805) (lf 3547567) (lf 981884785264377910)) (node (node (lf 3959808045) (lf 8560172045895129923620) (lf 3959808045) (lf 3959808045)) (lf 12544308438262711230532) (lf 3342663) (lf 9298113862040845713436)) (node (node (lf 1098981675520925860) (lf 13288128562) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1990819) (lf 734172510832263184) (lf 8560027915313891016712)))) (node (node (node (node (lf 2483134469) (lf 1107960283043086344) (lf 2483134469) (lf 2483134469)) (node (lf 3825655833) (lf 130855441301572) (lf 3825655833) (lf 3825655833)) (lf 1117020815994978472) (lf 756694357796782104)) (node (node (lf 14228553880) (lf 137448483241998) (lf 14228553880) (lf 14228553880)) (lf 12819325087) (lf 140204713140411) (lf 1134999476013858856)) (node (node (lf 10671579279) (lf 16778444822) (lf 10671579279) (lf 10671579279)) (lf 1679437) (lf 3490077) (lf 1117002669690388552)) (node (node (lf 3288719399) (lf 1108016361223667748) (lf 3288719399) (lf 3288719399)) (lf 8120901719) (lf 3318163) (lf 1107975676205760545))) (node (node (node (lf 1812062219) (lf 1126034056388968456) (lf 1812062219) (lf 1812062219)) (node (lf 16711622809) (lf 16778838086) (lf 16711622809) (lf 16711622809)) (lf 132507124957360) (lf 734173611149213724)) (node (node (lf 117659959279767) (lf 1099009160492515342) (lf 117659959279767) (lf 117659959279767)) (lf 1548473) (lf 16980541628) (lf 837765199141748782)) (node (node (lf 125905692598437) (lf 137449288646682) (lf 125905692598437) (lf 125905692598437)) (lf 16040714443) (lf 3424553) (lf 1144030864524427348)) (node (node (lf 7583703081) (lf 1098987168514752550) (lf 7583703081) (lf 7583703081)) (lf 138003407855771) (lf 3178869) (lf 5534662808028219293704))) (node (node (node (lf 1171471) (lf 1044946173620453388) (lf 1171471) (lf 1171471)) (node (lf 4094124077) (lf 127557442535506) (lf 4094124077) (lf 4094124077)) (lf 139104933028021) (lf 878296495940796446)) (node (node (lf 50031738740763) (lf 111060741046294) (lf 50031738740763) (lf 50031738740763)) (lf 1026932878649893058) (lf 3162371) (lf 981883685752750132)) (node (node (lf 89464347826477860678582308) (lf 111061680570404) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7583965201) (lf 3408193) (lf 7600743184681767469072)) (node (node (lf 1482805) (lf 16779165734) (lf 1482805) (lf 1482805)) (lf 1761487) (lf 3473789) (lf 1071939183813246984))) (node (node (node (lf 82209907429036952849072140) (lf 7748371179367729233934) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992669) (lf 1144050661371822262) (lf 1116982328389730334)) (node (node (lf 85837127663781805736280076) (lf 909834886935248918) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 57729259986953) (lf 3457297) (lf 1144014371850010678)) (node (node (lf 483375) (lf 1071965573971755044) (lf 483375) (lf 483375)) (lf 16443416773) (lf 3359055) (lf 7896107270340352737310)) (node (node (lf 65424767508519) (lf 115462277578802) (lf 65424767508519) (lf 65424767508519)) (lf 15638241445) (lf 774708755769425936) (lf 1125990075923202056)))) (node (node (node (node (lf 22541666230281) (lf 1126008767621152776) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639541) (lf 1071984267817189444) (lf 8120639541) (lf 8120639541)) (lf 139654084813006) (lf 878297595049787416)) (node (node (lf 47830836387863) (lf 1071964472983715854) (lf 47830836387863) (lf 47830836387863)) (lf 17114325175) (lf 1144052860663513274) (lf 819749701120606252)) (node (node (lf 855771350710796430) (lf 9076897045045469675542) (lf 855771350710796430) (lf 855771350710796430)) (lf 112713566560397) (lf 3473695) (lf 963882481382768716)) (node (node (lf 131404458745999) (lf 115454224252966) (lf 131404458745999) (lf 131404458745999)) (lf 5973286937) (lf 3473761) (lf 135247849472033))) (node (node (node (lf 24740957921293) (lf 9076473701182937939980) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341811) (lf 15570911336) (lf 4228341811) (lf 4228341811)) (lf 16443662547) (lf 810737553593761820)) (node (node (lf 84628054252200188107210760) (lf 693636808537489430) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1614019) (lf 140204578889967) (lf 963865988708352046)) (node (node (lf 1026919682631049378) (lf 1126008768829112346) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 13893165199) (lf 3309867) (lf 1135024764781297750)) (node (node (lf 11879702673) (lf 1654822) (lf 11879702673) (lf 11879702673)) (lf 8389369947) (lf 3277175) (lf 639585917232857096))) (node (node (node (lf 25840603750411) (lf 15973056524) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094074909) (lf 1108016365787070568) (lf 4094074909) (lf 4094074909)) (lf 9150688575524852891828) (lf 819744752982736926)) (node (node (lf 10404369013426501148682) (lf 130851950346262) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 47834058006599) (lf 3260675) (lf 1144013272338382900)) (node (node (lf 128105521160357) (lf 1098968476816818212) (lf 128105521160357) (lf 128105521160357)) (lf 185823505580115) (lf 3522881) (lf 6862900447727854010392)) (node (node (lf 64324987412517) (lf 891820483057057842) (lf 64324987412517) (lf 64324987412517)) (lf 1695903) (lf 3383707) (lf 693629111956094984))) (node (node (node (lf 97316511015049) (lf 9002749776382260445198) (lf 97316511015049) (lf 97316511015049)) (lf 4228341815) (lf 66528440393833) (lf 810740302842593320)) (node (node (lf 103914386186381) (lf 9002902903167637831702) (lf 103914386186381) (lf 103914386186381)) (lf 128106595147973) (lf 3375385) (lf 963872585778118714)) (node (node (lf 1417261) (lf 1044946175231066148) (lf 1417261) (lf 1417261)) (lf 47834326425623) (lf 3195219) (lf 738665108095639560)) (node (node (lf 34638307581975) (lf 14093533234) (lf 34638307581975) (lf 34638307581975)) (lf 66528037642313) (lf 837759150552727568) (lf 111059801522184)))) (node (node (node (node (lf 92919001391241) (lf 130855440809992) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639145) (lf 1044946177512767558) (lf 12416639145) (lf 12416639145)) (lf 1974385) (lf 878304192119652376)) (node (node (lf 1252047977422454807) (lf 13557153806) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 516129) (lf 1711438235534524508) (lf 927836092177694764)) (node (node (lf 270353) (lf 1071946881602715674) (lf 270353) (lf 270353)) (lf 13758922892) (lf 3309861) (lf 963883580894396494)) (node (node (lf 130854635823246) (lf 134148203626534) (lf 130854635823246) (lf 130854635823246)) (lf 190221686366234) (lf 3309929) (lf 115462277578785))) (node (node (node (lf 95118293082253) (lf 909817294077853708) (lf 95118293082253) (lf 95118293082253)) (node (lf 138001394393243) (lf 1949898) (lf 138001394393243) (lf 138001394393243)) (lf 2007157) (lf 918823944650850332)) (node (node (lf 12416393353) (lf 738672804811276310) (lf 12416393353) (lf 12416393353)) (lf 1613893) (lf 17114816703) (lf 1144009973803499566)) (node (node (lf 161631833538599) (lf 9076743924857162055706) (lf 161631833538599) (lf 161631833538599)) (lf 5436465229) (lf 3309875) (lf 1144046257687216240)) (node (node (lf 16174686381) (lf 130855977238566) (lf 16174686381) (lf 16174686381)) (lf 6241820701) (lf 3449251) (lf 1071934785766670344))) (node (node (node (lf 113811198713999) (lf 909809597630562318) (lf 113811198713999) (lf 113811198713999)) (lf 8389107741) (lf 69827109511223) (lf 900827138461597726)) (node (node (lf 120409073901723) (lf 891795194289471510) (lf 120409073901723) (lf 120409073901723)) (lf 113263121064130) (lf 3350935) (lf 927841589735833654)) (node (node (lf 828759099802157192) (lf 945846087204618276) (lf 828759099802157192) (lf 828759099802157192)) (lf 1089990970954113218) (lf 3342661) (lf 7896017195049270280216)) (node (node (lf 12416622757) (lf 1107993268392067122) (lf 12416622757) (lf 12416622757)) (lf 12987084339227268874272) (lf 3506559) (lf 738665109035188232))) (node (node (node (lf 96766755192968) (lf 891790796242862094) (lf 96766755192968) (lf 96766755192968)) (lf 4228309039) (lf 136905775554745) (lf 900827139132686376)) (node (node (lf 17044242358287) (lf 13557219350) (lf 17044242358287) (lf 17044242358287)) (lf 127556839325892) (lf 3490073) (lf 1135009371618508858)) (node (node (lf 97318390243469) (lf 1107996570014367780) (lf 97318390243469) (lf 97318390243469)) (lf 12618104419557713690646) (lf 3342675) (lf 130851413434382)) (node (node (lf 135802505322647) (lf 135255903092786) (lf 135802505322647) (lf 135802505322647)) (lf 1621361844068098088) (lf 954852740864573456) (lf 1098953083654029320))))) (node (node (node (node (node (lf 1589410) (lf 945830694041829384) (lf 1589410) (lf 1589410)) (node (lf 1515577) (lf 945866985576218692) (lf 1515577) (lf 1515577)) (lf 1117024664621449416) (lf 878287699444989976)) (node (node (lf 14295670941) (lf 130851413475342) (lf 14295670941) (lf 14295670941)) (lf 8523341855) (lf 136905708339384) (lf 981877088682983464)) (node (node (lf 87421577519247) (lf 9076743922658138800150) (lf 87421577519247) (lf 87421577519247)) (lf 113263389532354) (lf 3375389) (lf 954873083104755784)) (node (node (lf 103365905588364) (lf 15973253156) (lf 103365905588364) (lf 103365905588364)) (lf 1108003719927611542) (lf 3473751) (lf 90162503909409))) (node (node (node (lf 109962438246537) (lf 9076842994153359736840) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622837) (lf 15973531718) (lf 16711622837) (lf 16711622837)) (lf 132507192074417) (lf 1080953530968047640)) (node (node (lf 100066162573463) (lf 9076743918260092289038) (lf 100066162573463) (lf 100066162573463)) (lf 1564861) (lf 139105067245757) (lf 1144008874291871788)) (node (node (lf 1315075283132653572) (lf 137449288548378) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 13893198023) (lf 3309863) (lf 1080980469741125716)) (node (node (lf 3288703017) (lf 945864778902454310) (lf 3288703017) (lf 3288703017)) (lf 14698504347) (lf 3482023) (lf 1654913))) (node (node (node (lf 112160656195725) (lf 909834886264160268) (lf 112160656195725) (lf 112160656195725)) (node (lf 137451705688218) (lf 135255903780982) (lf 137451705688218) (lf 137451705688218)) (lf 1675407238955171892) (lf 756694358199435294)) (node (node (lf 50031738724379) (lf 9076536757075279380502) (lf 50031738724379) (lf 50031738724379)) (lf 1459212463588810756) (lf 1056893) (lf 927840490224205876)) (node (node (lf 57727112241161) (lf 90163309232164) (lf 57727112241161) (lf 57727112241161)) (lf 7583965261) (lf 3391803) (lf 6346364587667236257808)) (node (node (lf 168228903354419) (lf 2048038) (lf 168228903354419) (lf 168228903354419)) (lf 1794255) (lf 3391869) (lf 7231799291609604079624))) (node (node (node (lf 113261375897743) (lf 1125984578767634446) (lf 113261375897743) (lf 113261375897743)) (lf 12685058221) (lf 140204444672215) (lf 963859941058854942)) (node (node (lf 1286173) (lf 1098960780235522070) (lf 1286173) (lf 1286173)) (lf 57729259987013) (lf 3383707) (lf 1080963977066709046)) (node (node (lf 385069) (lf 1071964474460110884) (lf 385069) (lf 385069)) (lf 134704470319301) (lf 3424585) (lf 6715425577628246376478)) (node (node (lf 1499191) (lf 130855171833906) (lf 1499191) (lf 1499191)) (lf 133056209371298) (lf 734173610343907344) (lf 1071946880394756104)))) (node (node (node (node (lf 4630618117) (lf 7305793433487435923464) (lf 4630618117) (lf 4630618117)) (node (lf 8120639543) (lf 1107996572161851460) (lf 8120639543) (lf 8120639543)) (lf 140203907735727) (lf 774708756306296856)) (node (node (lf 14228553884) (lf 130851413573646) (lf 14228553884) (lf 14228553884)) (lf 17114325179) (lf 139105067032763) (lf 1144006675268616232)) (node (node (lf 12819095707) (lf 1099009161029386262) (lf 12819095707) (lf 12819095707)) (lf 44535388872717) (lf 3359007) (lf 1135017068199903304)) (node (node (lf 3288719375) (lf 107756703334438) (lf 3288719375) (lf 3288719375)) (lf 5973401625) (lf 3375457) (lf 127550328455201))) (node (node (node (lf 122891) (lf 6051171644292049518604) (lf 122891) (lf 122891)) (node (lf 9150418326558640242840) (lf 1099009164250611782) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16175136944) (lf 878288799225069596)) (node (node (lf 1253401) (lf 1108016359747272718) (lf 1253401) (lf 1253401)) (lf 1548465) (lf 2089087) (lf 900815593925050414)) (node (node (lf 810742502202319010) (lf 9076680874462378754074) (lf 810742502202319010) (lf 810742502202319010)) (lf 13893197967) (lf 3457321) (lf 981902377450422358)) (node (node (lf 7583703057) (lf 1107994367903711270) (lf 7583703057) (lf 7583703057)) (lf 138003407790235) (lf 3309941) (lf 5682236760618164142088))) (node (node (node (lf 25840603766799) (lf 13557137420) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 1108016364310675538) (lf 4094124061) (lf 4094124061)) (lf 136905641074869) (lf 783715955963707422)) (node (node (lf 50031738707979) (lf 945838390623125526) (lf 50031738707979) (lf 50031738707979)) (lf 1026937276696404162) (lf 3195139) (lf 1080962877555081268)) (node (node (lf 89464347826477860678582280) (lf 1044925280483065892) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1728595) (lf 3440961) (lf 6346391613663047041048)) (node (node (lf 31339638579237) (lf 1108019656671526950) (lf 31339638579237) (lf 31339638579237)) (lf 2089175) (lf 3506557) (lf 9002686722688942260232))) (node (node (node (lf 82209907429036952849072136) (lf 8560027918612425900046) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16980091053) (lf 1117028513516011702) (lf 1134996726899245086)) (node (node (lf 10478164998020239958028) (lf 9076680872263355498518) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 57729259970569) (lf 3490065) (lf 900822190994817082)) (node (node (lf 385035) (lf 9002902910864219226148) (lf 385035) (lf 385035)) (lf 134154714497220) (lf 3408207) (lf 7896026217641687826484)) (node (node (lf 30239992635415) (lf 1654834) (lf 30239992635415) (lf 30239992635415)) (lf 16443547845) (lf 783715955024183312) (lf 74770146443272)))) (node (node (node (node (lf 40133852274697) (lf 945866981549686792) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825541145) (lf 135253084520516) (lf 3825541145) (lf 3825541145)) (lf 139654084812974) (lf 810737553325326360)) (node (node (lf 47832447000599) (lf 9076680867865308987406) (lf 47832447000599) (lf 47832447000599)) (lf 12819226783) (lf 1135045111048782010) (lf 837764099630121004)) (node (node (lf 270367) (lf 1126035156840136726) (lf 270367) (lf 270367)) (lf 13758972100) (lf 3490079) (lf 1080976071694614604)) (node (node (lf 104465417232526) (lf 127550328553510) (lf 104465417232526) (lf 104465417232526)) (lf 8120901657) (lf 3490145) (lf 111063828299809))) (node (node (node (lf 42333143965709) (lf 9076491715581447454732) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638576115739) (lf 130857454616680) (lf 34638576115739) (lf 34638576115739)) (lf 16846348531) (lf 819744752848519196)) (node (node (lf 10330573028833030774792) (lf 693636809342795798) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1630403) (lf 17114816759) (lf 1080959579020197934)) (node (node (lf 30239724216359) (lf 1044946174559977498) (lf 30239724216359) (lf 30239724216359)) (lf 131405532684431) (lf 3162419) (lf 1144031964036055126)) (node (node (lf 16174686383) (lf 134153975529510) (lf 16174686383) (lf 16174686383)) (lf 6241869853) (lf 3309943) (lf 7305550239107557474312))) (node (node (node (lf 43433863667727) (lf 16778362892) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 2048238) (lf 8389107765) (lf 8389107765)) (lf 9298262528114529304756) (lf 837759151492251678)) (node (node (lf 102815008792731) (lf 1098960780235423766) (lf 102815008792731) (lf 102815008792731)) (lf 179225630408775) (lf 3293443) (lf 837769597188259894)) (node (node (lf 128104447385737) (lf 1107975676205776932) (lf 128104447385737) (lf 128104447385737)) (lf 185823505596499) (lf 3547567) (lf 7600770210677578252312)) (node (node (lf 11363464596172608782372) (lf 945863679390810162) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 2089119) (lf 3408255) (lf 693629112761401352))) (node (node (node (lf 97316510998665) (lf 9076536752677232869390) (lf 97316510998665) (lf 97316510998665)) (lf 4228341807) (lf 113643749955258445950812216) (lf 819747502097350696)) (node (node (lf 12684861581) (lf 9076689879462610255894) (lf 12684861581) (lf 12684861581)) (lf 110514274869385) (lf 3408153) (lf 981886984287633466)) (node (node (lf 3288703013) (lf 13557334052) (lf 3288703013) (lf 3288703013)) (lf 65426781003799) (lf 3227987) (lf 74769341095944)) (node (node (lf 65424633159703) (lf 1108000964973576242) (lf 65424633159703) (lf 65424633159703)) (lf 66528037642281) (lf 900809545336029200) (lf 945830694041731080)))) (node (node (node (node (lf 110511187435657) (lf 1107996568135319560) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639129) (lf 13557612614) (lf 12416639129) (lf 12416639129)) (lf 1657395039200673840) (lf 900809545872900120)) (node (node (lf 1252047979033067543) (lf 130855440859150) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1056831) (lf 1711438235534524476) (lf 963864889196724268)) (node (node (lf 1351843) (lf 9076536759274302636058) (lf 1351843) (lf 1351843)) (lf 1695823) (lf 3162407) (lf 1080977171206242382)) (node (node (lf 1450033) (lf 135247849472038) (lf 1450033) (lf 1450033)) (lf 14698569931) (lf 3285391) (lf 115462277963858))) (node (node (node (lf 112710479126669) (lf 90169349013516) (lf 112710479126669) (lf 112710479126669)) (node (lf 138001528610971) (lf 16376217716) (lf 138001528610971) (lf 138001528610971)) (lf 68727597867093) (lf 927831143905607708)) (node (node (lf 101165338640520) (lf 738672805616582678) (lf 101165338640520) (lf 101165338640520)) (lf 46734412161093) (lf 17114783983) (lf 819754099167117364)) (node (node (lf 1384489) (lf 1126015365898977306) (lf 1384489) (lf 1384489)) (lf 5436465225) (lf 3326259) (lf 1135043456478969976)) (node (node (lf 11879653521) (lf 1108000964973576230) (lf 11879653521) (lf 11879653521)) (lf 8389369933) (lf 3506553) (lf 9002650693891923230728))) (node (node (node (lf 113811198828687) (lf 1071939184215900174) (lf 113811198828687) (lf 113811198828687)) (lf 12685107381) (lf 66528440148023) (lf 918823944785068062)) (node (node (lf 102265185861787) (lf 111060741144598) (lf 102265185861787) (lf 102265185861787)) (lf 117661167575234) (lf 3449251) (lf 954863187500105782)) (node (node (lf 1044936280432255140) (lf 1044925280483164196) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 1744981) (lf 3211591) (lf 7896026202248525037592)) (node (node (lf 16443187381) (lf 137452107366450) (lf 16443187381) (lf 16443187381)) (lf 1990885) (lf 3539327) (lf 7231862342004387381256))) (node (node (node (lf 96766755176584) (lf 111060204175374) (lf 96766755176584) (lf 96766755176584)) (lf 4228309023) (lf 136905775456441) (lf 918826693899681832)) (node (node (lf 10551681742394114621454) (lf 1098989369820086294) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 110514207752328) (lf 3522841) (lf 1144016570873266234)) (node (node (lf 103915460010125) (lf 137452510806052) (lf 103915460010125) (lf 103915460010125)) (lf 16577650899) (lf 3375445) (lf 130851414220814)) (node (node (lf 104465954168982) (lf 1108019656671526962) (lf 104465954168982) (lf 104465954168982)) (lf 1621361843598065704) (lf 963859940119330832) (lf 1107960283042988040))))) (node (node (node (node (node (lf 2483101701) (lf 1044909887320375304) (lf 2483101701) (lf 2483101701)) (node (lf 3825655861) (lf 1044946177378549828) (lf 3825655861) (lf 3825655861)) (lf 1117024664621449384) (lf 734173610880778264)) (node (node (lf 12080873624) (lf 1098956382188912654) (lf 12080873624) (lf 12080873624)) (lf 12819325111) (lf 136905574121656) (lf 1080956280485314600)) (node (node (lf 10671579287) (lf 1126015365630541846) (lf 10671579287) (lf 10671579287)) (lf 119860459299010) (lf 3391773) (lf 963880282359513160)) (node (node (lf 103365704188044) (lf 16778559524) (lf 103365704188044) (lf 103365704188044)) (lf 5973401685) (lf 3391835) (lf 90163309215777))) (node (node (node (lf 109962438312073) (lf 1099009160089862152) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416524441) (lf 134153707094086) (lf 12416524441) (lf 12416524441)) (lf 16175186152) (lf 1134996726496591896)) (node (node (lf 117658348617879) (lf 1071984264193310734) (lf 117658348617879) (lf 117658348617879)) (lf 1564857) (lf 139105000128700) (lf 810743601377476654)) (node (node (lf 1315079681447600132) (lf 1098962979258777626) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 131405532717255) (lf 3326247) (lf 1117009266760155220)) (node (node (lf 3288702993) (lf 13288128550) (lf 3288702993) (lf 3288702993)) (lf 16846119067) (lf 3506545) (lf 630578717172793352))) (node (node (node (lf 112161729937549) (lf 1071964472849498124) (lf 112161729937549) (lf 112161729937549)) (node (lf 1548349) (lf 1108019662308687988) (lf 1548349) (lf 1548349)) (lf 139104933028069) (lf 878294296917508126)) (node (node (lf 32437673615371) (lf 82466727837718) (lf 32437673615371) (lf 32437673615371)) (lf 1459212463857246212) (lf 1056889) (lf 954862087988478004)) (node (node (lf 57727112224777) (lf 882795691481808932) (lf 57727112224777) (lf 57727112224777)) (lf 5436448785) (lf 3350935) (lf 6420151563962208682000)) (node (node (lf 168229171789875) (lf 134156391448614) (lf 168229171789875) (lf 168229171789875)) (lf 2089179) (lf 3416479) (lf 7305586267904576503816))) (node (node (node (lf 1187857) (lf 738668406764765198) (lf 1187857) (lf 1187857)) (lf 12685058205) (lf 140204444672183) (lf 981874339568369694)) (node (node (lf 10478020867438799962124) (lf 1107967979624480790) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 40136939708425) (lf 3244303) (lf 1116992774085738550)) (node (node (lf 483373) (lf 8560181053094384680996) (lf 483373) (lf 483373)) (lf 14295916741) (lf 3539273) (lf 7896017198347805163550)) (node (node (lf 31339772796967) (lf 1107994367903711282) (lf 31339772796967) (lf 31339772796967)) (lf 16443580645) (lf 878288798419763216) (lf 9002749773083725561864)))) (node (node (node (node (lf 4630814725) (lf 909834885995724808) (lf 4630814725) (lf 4630814725)) (node (lf 3825639465) (lf 115461874925636) (lf 3825639465) (lf 3825639465)) (lf 132507191861423) (lf 878296495538143256)) (node (node (lf 1237015) (lf 1107963581577969678) (lf 1237015) (lf 1237015)) (lf 12819292335) (lf 140204578660539) (lf 783720904101576748)) (node (node (lf 105014031999119) (lf 1108016360284143638) (lf 105014031999119) (lf 105014031999119)) (lf 1495245659191222284) (lf 3408159) (lf 1144024267454660680)) (node (node (lf 3154436111) (lf 108856349179942) (lf 3154436111) (lf 3154436111)) (lf 5973385289) (lf 3408225) (lf 15972220961))) (node (node (node (lf 221195) (lf 78074720927756) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 14094516306) (lf 1531963) (lf 1531963)) (lf 16577896691) (lf 774708756574732316)) (node (node (lf 10330428900450345598984) (lf 137454926544910) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1515697) (lf 210015311880254) (lf 918829992434565166)) (node (node (lf 1026915284316102818) (lf 1126007669317468186) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 131405532717199) (lf 3506473) (lf 1080981569252753494)) (node (node (lf 11879702701) (lf 137452241600550) (lf 11879702701) (lf 11879702701)) (lf 6241869909) (lf 3211639) (lf 6051171642093026263048))) (node (node (node (lf 43432789811215) (lf 1107996568403755020) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107771) (lf 135255500439656) (lf 8389107771) (lf 8389107771)) (lf 9298276040563618513108) (lf 810737553727979550)) (node (node (lf 10404224882845128286218) (lf 1044917583901671446) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1026937276964839618) (lf 3219847) (lf 1116991674574110772)) (node (node (lf 89464347826477860678565896) (lf 11006165028) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 50033618231379) (lf 3473729) (lf 6420178589958019465240)) (node (node (lf 33538661834789) (lf 137455328985126) (lf 33538661834789) (lf 33538661834789)) (lf 1761439) (lf 3539325) (lf 9076473698983914684424))) (node (node (node (lf 82209907429036952849055752) (lf 90169483231246) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16980091037) (lf 1144050111280234678) (lf 1144003926154002462)) (node (node (lf 10537361549) (lf 8560181045397803286550) (lf 10537361549) (lf 10537361549)) (lf 99135164195684672269221896) (lf 3211543) (lf 927843788759089210)) (node (node (lf 483339) (lf 9076689887159191650340) (lf 483339) (lf 483339)) (lf 1761367) (lf 3457359) (lf 7896107283534492270646)) (node (node (lf 65424633258023) (lf 15973564466) (lf 65424633258023) (lf 65424633258023)) (lf 16443547813) (lf 810737552788455440) (lf 882780298319020040)))) (node (node (node (node (lf 40134926016521) (lf 1044946173352017928) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639513) (lf 1099009164116394052) (lf 8120639513) (lf 8120639513)) (lf 131957436039342) (lf 819744752580083736)) (node (node (lf 47832447049751) (lf 7748524301755060109326) (lf 47832447049751) (lf 47832447049751)) (lf 17114325167) (lf 1144052310303523002) (lf 900814494413422636)) (node (node (lf 270365) (lf 738675004639838234) (lf 270365) (lf 270365)) (lf 112713499443340) (lf 3522847) (lf 1135019267223158860)) (node (node (lf 130854635831471) (lf 409638) (lf 130854635831471) (lf 130854635831471)) (lf 1794139) (lf 3514795) (lf 111063828799556))) (node (node (node (lf 42334217707533) (lf 738667307253137420) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959840795) (lf 1099005865984163944) (lf 3959840795) (lf 3959840795)) (lf 16577880275) (lf 837759151358033948)) (node (node (lf 10268893321) (lf 9076491721079005593622) (lf 10268893321) (lf 10268893321)) (lf 1663171) (lf 17114816751) (lf 1116988376039227438)) (node (node (lf 161631296618535) (lf 13557252122) (lf 161631296618535) (lf 161631296618535)) (lf 16040714383) (lf 3195187) (lf 1144034163059310682)) (node (node (lf 11879686313) (lf 135253487173670) (lf 11879686313) (lf 11879686313)) (lf 6241820749) (lf 3342711) (lf 909805199181332488))) (node (node (node (lf 9961593105863934074890) (lf 675618011981463566) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094009373) (lf 1126035163148370036) (lf 4094009373) (lf 4094009373)) (lf 2023543) (lf 878304192522305566)) (node (node (lf 120407194837147) (lf 1107967979624382486) (lf 120407194837147) (lf 120407194837147)) (lf 179226167279687) (lf 3318163) (lf 900819991971561526)) (node (node (lf 128104984289417) (lf 137449959637028) (lf 128104984289417) (lf 128104984289417)) (lf 1089988771796639938) (lf 3178821) (lf 7600842268271616311320)) (node (node (lf 11363716799950966136882) (lf 1044942872669356082) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1144034166482518174) (lf 3441023) (lf 8559982879317617229832))) (node (node (node (lf 79724123619464) (lf 78068681326606) (lf 79724123619464) (lf 79724123619464)) (lf 4228341791) (lf 113643749955258445145505848) (lf 837761900606865448)) (node (node (lf 103364630364300) (lf 945866982489210902) (lf 103364630364300) (lf 103364630364300)) (lf 128106595147913) (lf 3424537) (lf 1080966176089964602)) (node (node (lf 4094009381) (lf 130855441039396) (lf 4094009381) (lf 4094009381)) (lf 65426780905495) (lf 3277139) (lf 1044909887320236040)) (node (node (lf 93696104730989123407757334) (lf 130857453813810) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 62129453998121) (lf 918823943845543952) (lf 1044909887320277000)))) (node (node (node (node (lf 110512261243017) (lf 137452510576648) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622839) (lf 130855441317958) (lf 16711622839) (lf 16711622839)) (lf 1657395039200477232) (lf 918823944382414872)) (node (node (lf 1252047979033116695) (lf 1107996568537972750) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 466993) (lf 14020102025498824769596) (lf 1080958479508570156)) (node (node (lf 1351717) (lf 84665751093274) (lf 1351717) (lf 1351717)) (lf 44535523106831) (lf 3211559) (lf 1135020366734786638)) (node (node (lf 3288719405) (lf 130855037599782) (lf 3288719405) (lf 3288719405)) (lf 16846119123) (lf 3375473) (lf 127556905664545))) (node (node (node (lf 112711552868493) (lf 9395552268) (lf 112711552868493) (lf 112711552868493)) (node (lf 104466222637210) (lf 16510435446) (lf 104466222637210) (lf 104466222637210)) (lf 68727597867061) (lf 963859940924637212)) (node (node (lf 1269787) (lf 7305649325995941199894) (lf 1269787) (lf 1269787)) (lf 42336097181701) (lf 17114783935) (lf 837768497676632116)) (node (node (lf 26940786663461) (lf 16778477594) (lf 26940786663461) (lf 26940786663461)) (lf 7583965263) (lf 3391797) (lf 1144050655733727352)) (node (node (lf 16174686377) (lf 130857453813798) (lf 16174686377) (lf 16174686377)) (lf 6241755165) (lf 3187075) (lf 6051207670890045292552))) (node (node (node (lf 95668115996815) (lf 9076473702282449567758) (lf 95668115996815) (lf 95668115996815)) (lf 12685107373) (lf 69826975031351) (lf 927831144039825438)) (node (node (lf 119857371906203) (lf 945838390623223830) (lf 119857371906203) (lf 119857371906203)) (lf 117661570228418) (lf 3482023) (lf 963870386754863158)) (node (node (lf 1044931881915941000) (lf 130852889968676) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 64327135158341) (lf 3260743) (lf 7822338307344378200092)) (node (node (lf 12685058213) (lf 945864778902454322) (lf 12685058213) (lf 12685058213)) (lf 1876163) (lf 734170311808974864) (lf 7305649318299359805448))) (node (node (node (lf 12147990681) (lf 945833992576614414) (lf 12147990681) (lf 12147990681)) (lf 8523341879) (lf 136905641238713) (lf 927833893154439208)) (node (node (lf 10551816850933027127318) (lf 1107996569074843670) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1044945627757707400) (lf 3244315) (lf 918844286085726280)) (node (node (lf 846773498580074636) (lf 9076743930354720194596) (lf 846773498580074636) (lf 846773498580074636)) (lf 16577650887) (lf 3391829) (lf 738672804677034006)) (node (node (lf 135252682408119) (lf 137455463219250) (lf 135252682408119) (lf 135252682408119)) (lf 136905372803273) (lf 1080953530431176720) (lf 137448080588808))))))
set_option maxRecDepth 524288 in
private def p19664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe454e4b2f8a72134a596c4970922098c2554b2b84d212aa58ccb190a35080e36f820184060a9c1004b29846e299a593c26b03012c960f787c296471024202822909052c860c0864894c7298c5324b1f88720d6a58ec1cb03892c6e0d78180953310c454c4a658282299258cc00709ad2c5e277809e962b14541514b13831e04ea588c56f07b50bce17982dc961f0e5c1aa4b0d83fe2c2e10e80a696130b841ae82cc95e711841fc813895df0b9416b4aed80e2009256ec0b7004d2ade53883508b2313c4269423b8476164225cc431092e125425c84a50561164611e82b08a6b164429a4aaf8396071a53fc2e705ad29960038124824f071453281268a2f0acc21885168eab097c0c245c786be0d422dfc0b7011116ee07780488b57133452d82d68b4b04742188a7e8b3b007403d459988c60d542568397092d13f61c984fc876b0ed456e459784362ada2c9caaf0ea90bbe1a182ee8b1704645774311876e0c422a3c4c515e5108e264842288ef131c23b40eb822e03aa074c11701d1039e08b80e6895f130c2574069823601a223ac4c708e91276262849c80df046c037406b823601aa20ec4c9083902d608c80b48163046405840af823202ba059c1190165128e26284a28937131424d44a1898a128220fc4c9083d14562cb85148007151c001453d8a8e14f2281c58b0a0515be2d2856e8ad316942b445838b76160a2b2c5bb0ac9161e2e385868a8b171c2a245018b3a14022c8c5bf0b55163e2df859887b7164c1ed458d8b220f6a2a8c58f07b513662c683da85471544151400389b2000a266c4cd000503f608a80fc81ff045407f4101822a0402036c11b00d9040e08a8102956304745584ad184aa2bb2567c4c9159d2a761598a9c85970acc1654305856e0c12167c2b3059d0d5e15c835685bb0ad416e42db856a0b6a1acc2b906b10d6e15c835a86130adc1844307856e0c1a097c11d025d04c608e8130825b04740964133823a04ca2aac2b315a114ae2dd852a8a33146428e45498a920a8a2a9c2a30aaa154a16fc2b505bd2c1e08280e285bf0cd416f419b80e2017a0ccc1990552066a582c08501b92c0e0f2836f14f111ce23984608b0b15bc2d285848b6716742d945198b7e14640924b018276135600184d50a492bfe08280aa8b830b642aec0030aba17042664ae9820a019253cca79027513f605a82f115d213f257ec1b900f12bee0e0807a95f309bc25444218992108257bc2250896120a57ac1b903092bce12d84a095a30fa45684af187fe10040124311857a0d0c188492b8196070c49542ef871e0af41774aef871a024c05840ed822e095c01980ec95db13141dc84430945134600184d1019d2bae293813895d315542b34ae78b4e13b62cb84ec95cb10bc54c44e184b6045c1e084e0893f045c24f4ae3823a001224fc3c104b6127a570c5cd0a17165c2854adf885e0f9228bc3ed07c9138e2718516893f127c0744ac5822e03b2296c5a50a59174e0d484dc89ef16ec27b454d8a9a0a8a2a1cac50545137608c84dc89d313dc2dd84e889d7174c2a144e189d6127e28584e10b9a127a56ec1170186141e28380ea89f7165c27d44238346108a275c25b01d9137e26f84ea95b7167c286c5d30a192b6602d84148b5f17042d744d389a6000a2a0c54103ad2b5e05b80a895ab04741f7813095a702142274ad185f20b2a53ec3ef14f9168e26f85a28a63138c29844dd80de13a426e84f701692b3e0d6834b084517162e385c48ab3162c2ac45418a8216ec2e44acd89c613f253bc24101c515de1aa80030aee167426945278a4e29dc16b4acb83da147a564c401090d2b1e1518477158b16e42a64ac3856a0b7a4bfc3db12fe0d8a560c28f15792afe147846e957b06c40ca45d18ba2174c2e14abb84c22ae614382b0956f0a3c0fe4ab5855e2ace153819495630fac0984aaf80a2013c3a74aad88620f92555c1af03091d5e16482fc8eab1d5402687568a97152c1514aa984ba0902166c2b305992a8655082a2954f04740ad4aa5856a0012551c43508d116e626e85b88a0f0f6c28385c70b1d075613981d48c13181c304800492ff163c2bfc5c70afd1656270859507b513961ed858d09ca1744258496f92de0dcc4bf4aa18a922a7e2e985d089df170427741d58492081c0e182a3153e075229fc5c70a7d2a7e29f85c70a9516c6069857509ff16c427f4a9d87d20b3254dc403090d2a661f383e4952f16ec2a04a95886a0f92549c221010d2a4615282a903012a3e1648302951b04745434a8b850e08fa544c22701792a1e15b80048a430acc00244e78a4216c42734a85896611ba258c4c309612a0e2e38506950313242a7c4210546168c2d2854e94ff0fbc1f245818ba616022b5c59f0ba615aa53ec1e1026513c62ce84f08ac3162c2b044d189a213fa53dc53309af000c26ac4d709a9136e26d852694f3149c16c8a7789b6158a267c4cf0aba0b6228fc51f027529d62b0858b0a4929ce1aa8a718aba17042b94a6f801e049a2b8c2b706260b3a2abc5570ae129b60e38a6906a515e62c5857894d70d540e48a698af2162c29d451f8a3e133c29b81c894cf07bc0e44a658a6a298e2df851894c3074c0e345398b3a14e2268c5b109a1155e2df855694bf08dc0e44a5d80e2018a265c0030a3216fc2654a5b8b82157252cc5c10a3d) (ReplayFast.packedGroup 6 0x14264d6823706ea07c45d68c2f072e21ec4d1850913511db63b683510ae615ec52c853d167e072c0e18b788edb0dc43b68a668133045408c809898a30dc41a84c4f88e211aa59ec1e1167a204a626c5610af22fa41608b949357044403048f391e631144d54bad83e22eb2625c1bd00f505be0b7816d0a3d31260078c44988f086c0ff4c45805e310e11b8ba0988321c411b8b88987f009c01181bd02b930f61ba81f109a615dc2788539013e032c5a14c3b879e0c945614acd842e2b32611c35f184530e61af8b328b0316041bd4c3783e2307a61ac1ed03e226f2617c02b01f630bc26940d3805603ec06984d2977711e45dd8c33881630c60df8428959b02d456685dc985f13c404f4c2d86ea1db45a14c2b880612124b9c97305ee1f82614c4b1184f040c271c4e30bb9309623c845298472ec45994c2188f211a25bccb790271307e45b81ed12452d365a68452960307b458040cf81ca033a5d0c1ed174130760078bcc98370f9c5134c1986fe0ccc5614c1786fe0cc45614a5d84da124a280c3a31829034e28080d2866b0cd452e45b58af216d260ac3250611304e14781948b6316c41a94b338af6156c59982c4958f2da45638352982308dc5fc4b89831e147a194c3291711303e0e081bf0049303610f8486981715a41ed4c09962e0722603c09f01960722602c167038d300e1728be8980328cc1f589748abb15745f44b31863a2cc25ffc143024914660a1851916cd2ff61af8b9494e32fa45388b94956f0dcc1af8ab717d12fee03c802097f3063c56549dd875a0c22497c92f046e27725fac14317e92c5e58b8536899f0c742674bf7896610525fac1ed02712d965b28b6897e7158c2bd8b0e97e307bc5754a7386e629cc5f44bef85ca1f8a535c95d028a2512063c57314d613bc063809e97db06cc1584beb831229725c5c4b317162eba267c373099e2e525f4c37305ad111e223849297cf03bc0444be586de2f425f1c07b00852f860f1826701112f6e12e81e296f72e5411b8b7a94d30f745ed476d94d20d423b3c31500911d961e583088eb70a4c20c47598eda1d9404987588ea31d443b380910eb51d4604b80950ea12f7e4468bdd83a622aa29ac1b300f5111629a844497b712cc2354bd9878e104a5ebc397060d2f561938b8997120c22587c2d9063a2c3c1844bd388e22b625e8c2f705b92f3e277809c979b00bc11b8b2f14c12f2e29d83970ab20c1c1858b6897930f745964bc787860c225e2c1b503292f0e1938186958f0e5c5634ae186e62ec45704ac786160c1a3c6c1190f19153e08d854e89fb046456344e5822a139212bc3bf04ad082608c84fc83ef08240fb4b8187de2e02092c00b02492e7e10d8b9e81d70964075449f898a127a23bc39508ed107e1a5841e97470f045d14bc187da05861b582cc82bf0584157815e82fb0e540be4a85886a2a1256cc43515b12b261148ac8977f08ac24342c385ca0b0a275c2a9055e07f2187c3b7061d06be0d7819483ef0a0c1c6809508be04d405981f709d613ca23bc21708ed0b1e1638bb10ab5153e0d6834b0a9d127624e8b5b0b852ef60f786d48a130cbc184441f835a107a037c50900dd2eee1f3847908092dae1b88b6a958f085c1ca8ac6977313ec05845478782151a5dbc58d1233160c1bc478d8122082c58a81028eef246407d886e824b05e409247758f1a1ddc0a187748f1b05040a3878c8f171e4c0e9878a976b009c03d4bb38056000a5d8c02f00052e06143813317022b52267c4cf0ae52ebe2598412975b0dd45354bab86e607b4535450581d203fc2868504975302c45d3c4f70a992e9614281009747096c2514ba1965e07220c3c2f705b5060e0c182ad030d2e7e15782ab043206140964b9d837a06c403144e9842e0e5405984e900d92e6e0268281020505f610b847482f705ec0be82b08aaf0d442ab82c497330ca41824b978076021a5cac37306a12e4e07780dc97230c0c16e4b8f887e23925c6c413171710640da842c97130f0c56149e1843a07f24ebc9e105ce275a5c3c48708d52e16112808a8b37166c1fe4b83878a0f2c1ad43a987522c7a5c0c21b16f92dfe1e983d508312df60db825f05612b862bd835094c7050409b8a630a39103e20781b50855166e2b0859a95b312cc2344a9b95b2104a122c229153503ae1e0803901d62b8425040f581ea021a121c243054a09122d6c44506a615e42d64b7b94d2071a5bcc13d0261139614284e496ef0a142574b7581b208fa5b9c07100452c6628580e88a13137c2844a65963229925b8c36d01150b0e00782c294f7003c53d4b6f81de037a1efc3e107be00125b6c36906ad141e22b84b084af045c12b80390a0d2dae0f78a7896d3003c1634b67828604da5b2c55706a12d8e29e8a6096b32d6420f4b618056135a5afc0bd01152d7600781248b3f167c5adca9f095d2d662d185d896af098407b4b55851e2d4e10e81fe96a301940308b4f836601f25a6c47108c12d2e12784a30b8a152a5a4c1ef02712d1e145823e87570eac58f485983ea21625a2c23f092d2d0e0f881c885730ae40024b4184ca06bc1584b2b9656124a53ec11d14f92cfe0f781c4963b07bc09c813d16392cf60aa8130963b2c740984b3b816e008a59cc37105ad2cde55084ae966b105c0e0806296670d44170836f05b92cc61b782d8953b)) (q (ReplayFast.packedGroup 6 0x3dc043450186e22fc227fc7510eb113ee461898b06ee25aa277c249041e1522272c0b7014d1386219835889b70a3c269c1b50561134614881fe899f0f4418444638486090414580de888f0f3424b43e787860d621eec35f0aad0e9636086c505a61b2219ac3e116450c9e06e83c901c10bde18982ca818f063c4dd4003951a000c1b98bf309b614f45a14003801a003c0018bd512d1000e006800f12d6000c006800f018e246a163c1e115a900360f6816f00190ad613e878c846b13242a74231898613920b5c2b71529034e26284e0819f0cfc21140c9831e21c2063c3a51829027e0c7802d1601027604e8501038902261d28308801b2e840b58b008013000c0048373011200341728c0314e631342af853b09e2301c0f689b28113000c00480c7013e26a44d8400d8012032400180c71361000e5468009005e000c1728c030aba157c2b1800f0a72136c5a1894e800700bc0048373018e03244a6800f00062fca004c0d3056a2b8c06980890012003c00687d918221ebc19487e0801b022400780d3001a08c4067894b03da304411b851f12ee21a40c48334819f0ca406781ed17aa3102118c837182220b4194883a81a7287415b8089001e034c571894881a70224006800f0012034c608889881a70adc57188390fbe25ac11b832f17d62b2a044c089135d026e12f823e81130224622809b005e2f5461e89c8813731142848089818e02244458c4501a60ca44e2809b12a20fbc4418bb31872271a069cc451116022415b80d3152a2a344ab40d3823a08c204dc32907ba0c9c2598baf083206d40ca82a7051e0a245c3844714d102264458c4517aa00bc1948237110a03ec5d980d309a61344515834f09e203941ae8089013508c662280cf97aa2542066c02f09ae14ec52f40c787e20b1c06480c7019a033c1f5800907e2032411881550ffa2b3443d40cf8012003c4aa8acd046a0b8c53840cd818e0fc416380c908c6270a064c0c9013d031e16383f1018e002406480cd019e0fac3f98155046304c40e582370461033e1f880c9001e252a066c2c7018e0adc06680cf023a2b92067c42f07ce0fc4064800f046e033c1ae8c25039608c60e38c4d0a75033e23c842f172a15ec4ab853d0392079425a846a819b0adc1f882c7018e0324004800f019a1f6408e83eb152a1ffa066c2b707e20b1c06380c9019a04741f58155152a04c40e58b7b06be273a066c00f001a0dcc4a9883706be2ff411b85730aea15ec27784ff0a7a07240e380cd01f203ec4338071019d033604d80ad0199033e2678060819b00040e581c3019e021a064c009001e0dcc0f68c4d0a4a14ec09d8139039207140d08231041e053c297852909f614fc0ec8bfd156e15cc1718b16818f0b1c17b83e7085e00bc570823709ae0d7429d8aaf1849027e1b981ed013e031c06680c91811027e0f6837309a615dc04f8ba08a03072c056808a85ef0b1c17b88f306be2b8217bc02f0006158c2bd8373161d02260568088858f0bdc0478201058e16b400780090a0216c40f882b50012003c1f886e1103e2a642d28237185a25cc16086d68dc307c415a800f017e1b8454c85a5065230ec3bb86528dc302fc121823703e21b5455245b1856a003c2d8897b0b4a29222d8c00f103616c2280c3e7011e08041a6838514520dd40f886e10dbe2ab428045ad85ee16b44d18c45136e2f544e445ad85ee311428442c785ee16b41af87e7058e003c004887b06be20a440e857b0a7a297c0f689b6903b0d7c1a88be5103920a6414881b12a920a60f68237039214ec2bc896d06a22f9441445b197aa262a163c7e70b5a0d7c17b82c710f631144db42c786be21ec1af8c45005e08dc163830b1732222407d8bd70b611f9e2d6835f05ee21ec51445ad85ee289c41585ad147a002440d87e717862622415c00f0b5b268c2d6481b823a2a922d6cc45139914061f38b3d12e10bde41585010b5a26d41f88c01136a0ad45168009158e2cb41af8979182e0bdc40d4ac7856a2b1c4a54b2d846e0ad40f681c90a7615e41a8836f17a22b1c3f0497992f22b1e08e8a94945b26d421a8c2311e62ec4599835d184a31140f0894a85ef0bdc5dd49b5801e26be62289b291e700bc62189b48b5b20ac50e85018a0216b423c88f315b20f0c4d3c32b061123ce15b85ad0b4a25ac007888b988a269a2d6c5ad07d6222c60e89689117306c2d6c88b09660adc21a808f152a0474479835f011e23cc2d6894903da08dc0e4853b0af20d4c1cb8b2c8b5b074c516822f092e124c1cb84990b59222e4d783eb111529561e5846e945b074c5368bcb14c128ae2bd855b158d26be15b8a95023a222e5168c1d12d520ae52a882b1481207e007800912fa207c0f08155156120ae15b882b15ca04745ea8971189226ba415ca2b064e061c445835f1055222e194896d0af608dc445496d864e0d4c1cb8308911714f40e481ed11161ffc0048bb29057273c4158009188923ce4b6800f11e52c4e0f78b12963b136c58e476d86e21db22abc00f0aad2d0e0f6813b02d6072258bc0b5179d2b361b981f108c60b046268a7317d214ec2af8b43013f13c4065809e93530b94017855c88c70dcc0f88c3d018e03340648b171685031e1b980c706a908d65ca85730b5e13bc1b98c2d03e208d42318461013a2b3425749a3805e30f243dc2371859) (ReplayFast.packedGroup 6 0x8fa401c3cd09211b2e43d88831071155e08c86c50d820cf41c986cb0da213142ab86c29003090440086bd0ce61b0400c87eb10721ffc0a181ef1049200643486750cf219dc0e188831002200c17288069107275c17582ed13a521ee08e87db12b20bac4ae4869823a21a434a86d50dda048400c87db0fd31fa40f787d890d30474434881d0032070c34b812114d521a63f581210d2620ee0e188398fda050c40347eb823a1faa41bc0c1116920ae33881210d1d207e1698a20903b19d400c86d68c0b19d404a86828bc31a6c169869c8b7704742f082d30cfe16ec34d45e1823a1a0c34e85bb803204843df4365870a16b42bb83648b5b16b436f80910cc916b604980950ca515de47488ef05da1f1a1b2c385023a181433c8707105a22fc0a087c683ef18e431f82d30c7902ce23d847f0452089410f822b004e20ac22480b303ee0dac17d42f580b62ad20fbc02100220aac15782a705ea021c07281f70ce21aa430886b9098a09541b28ac307a60ccc03c864d103e09f40d285e086cb0f8c1e183cf079a0e04248864d0122242a0fbc0e507c60d941e583c3079e0f34248830900ca090403c80e303ee103e08e840e86cb03941f1811d15860f141e983d1066601e419284910b5a00f42dd824106ca103e33a857710450d961f1849103ef07dc3428645125619da0fbc135137102ce01380210022081435e86150ce61b4405982fb05ea1a9c09a834515861b241e881f70da50d161f183cb07860f3420c849113950bd615782a7156a065c02d82df079a2e32059c4c50c2a046435e801105920bd41b286c3103a0ef405486c9012a0e3405984f7105a163409a833b068a1a9c362840f0d9920b646488d706e22332415c22b170920a630581350c21208e349803b0c69207e347803b0c6120761e780a5070908ce119823709c7138c07f481b899206ac2a444418882084c23a47f7850e2d4a3a6c24305121d323f9cbc50825138e27184b08fcf1b7c16986d68eb7029c05587e3043a01940ff875b11591f8e0538b5501551f860a080070c351e3608e8011002a004c36086730806057a3c4c73d0e52110436847878dea030c32a4687823a0bfc1f987870fba1f7c17286868f0f04741f98145128e0bb4343c70b07ea1c221f9c6870d120fcc33c4785836e2a9a3c1c26304811dde08e81b70eed1dfe08e877784be05fa3bac26d023a06ec0c041b9823a097c3b4804503720602190c33b06411dce12e846285df0b4c177476f823a21540bc89868ed7007c5534035806600d434c4769823a060a3acc2410c111d4e08e817912e90f9e3fb882503de201a03ac3f1023a01d43ba8785028a1dca036c1ad00d90d9e1b383e68ea30f14561474f820a029a3a6c0df04c209023a4c8230fc6074c4034701878a0d6a37fc36507cf0f9c1ab43e58dfe1c041f2454d898609fc2a6474582162d42370c5f1026a17b2331c35d1729196e0c7861a8caf0c742e0462d86de16aa293c5270275186e26a813689cf040c28a85db16ed015e02b84e7026d16f65dc85bc8c330dac167460f81be08fa302c6050ede024c3b44605812a02443b54603831e04da2f3c3eb15622df4099412b837a01f2094c129025611522f0c1150122082c5d380ae8b3f081c0e181d68aeb12c42e884a28aaf0ec4284c0990aa10bc616982f087b30b4c19142a1836a304a14dc3d905420a6c2cf84208133161c1cd4075813201d408a81170c5618b400240998bce045c08c80750c061814002407581320a4403a826704320ac42848647037215d430d86628a13186c04c82670232046c2ba829104320ac43a685570cb501d630d807501320a443a2860f0bc2142408281fc8bc3183c30d8119023609842f086570c361b8404c460f8cae186c08c860f055a098430c460f81321d1432b861b00ea0a4408c87490562182430781b30e9b06c401047458cae186c03a8099055e086c5fd87450e9303545ab474580421b8602c86638232184a32dc7470e8a058c3a446578c3601d404c829104d6155c1578b9f02fd186e04c85e78522179a03ac099052201d42f3c21d014207f203ac119023601d403885e080eb02642f38575007601d408c86199826184e304860f8c1e001430681630c21183e30781630c25182630c861b0009179e08c811b0bc317842ef80048133045408c8609043a02dc32b80990bce03bc078821d0c8e2aec07183c500ca01e232bc2a903f9194614381fc8c8f0a3c5f645c9837205fa2aec26b00762bd204cc0990aba01c42f3455d8aba087407b80b7054a07f22d8c6590cb600122aec11502321822096c5c9152e076204cc5b10aba179c00d807f025a020405b801d022a079432586570566198c323865b0ca204843c1877f0f1200bc16080988caf04542d8855d0bce192c00d807f025a02dc10e80050c9e1914275812115761e0c3c382370ca9192e324864b0009195632a8657000916c62d885e7823604542f385e50009157608c811b022a1d0c2ae85b184d600ec07b455d8236045408c87430e9a15743a981630e9e0a3c0d981948b5f098411f45ad80762bf22d2c03d01ed164601e83188aef04844be455784d60ac40db85568aeb03542aec2611515155e0dc80208133164404c454f84322ae2297c5af14b2296c1b881ef15e62ce2294cb29005e2cba270c36909c210cc1e183568a13))) (q (q (ReplayFast.packedGroup 6 0x16c230fc04b05560a9c30b862503861a1430486290d1608fc13f84b10c0e02fc2a6c5db0a2a2e920a5c2af002201ec02585f5002a01ac08e8229043e08ac10282ab054e0fc430f86170c4a1a1431484c304fe1a2c303811509560604313860d04aa04840d2854d0a9214ac54f850d029612c40fa81028d170f8c08583c900b208fc1848829092e26e230fc47d055e004403d85f5002a01ac114821f0456046400c861f07fe2074345809501221c1c1e786588d171a14387827f09860b6c1f1868b00ca1ab41e78111079204d4383835b10591a2e025811d040a0aac15780590b6212ac0c081030e1a1a5c2868255034a1522342c2af054e0f540328681881a065a30fc3e3023a1b942e98ac301521cbc04a80b308be1cec1e3835b105a05040f788bc8beb004400a806b044a087c11582af0c2a1e3400c85ef0d8201ec2e583f10bea0ffc36645f58d8a185435e841b03560cfc2e980a90d9202542fa86a7082e181609a88d28beb012c02c864f084209f456d81028ba70abc15383cd079e104c0cb80648b97120460c83008b7717bc36286a700c604d402887b08b3f184400985ec8aef26fc0a3895089e713cc3f640af89ee02ba279c7fb03a61f6223dc7e50b3e202200ac22908f6172c0358481002a08ac30582250ce6087c33a811d040a0abc27983ff0aee02a434186050166117c34683c7061216ea2bbc60b0cea04741e683cf08260294322809111c6234c0f780b289e7182c33a80270cf215dc1c983cd079e02d434686450b1a13cc13f8091176a1434025810288f70894114867300d6087c115847a8b9708941148673045601ac10f847b044a08a4339821f0cea0aac15385cb096a0f1c1ea82410d0a191433b80e31255172e1158229044a19cc305821f0cea01ac1f1811d08de0e0c1e783c30c8a0c2404885bb91fa23040e988dc8b3f074c413458d8bd2008433f860b0cea029432280610122013c3d545778c16047405486050aaf1efc3e181d30f9911962f4867f023a104c0cb867100c601445ef8870802b089411486730456182c10f867500d60f8c08e847b08ca005456180a90d061814059845f0d1a0f1c1ad882d09eb07bc26fc8db06e2237a00ac06b08ca1204114822b043e0894339847b0c1619d41e783cd014a1914346809104fa005433c83ff0826243c471849583de234a00ac64500220f841708015081217a457d804b09cd1196115821f045201ac112867308f600443058675055e115c23e849506fe11941e783010d1a191433c827f012200542f4807b009630a224ac67f07c62b0c2378683060212d41e386790612207a23dc3e307a229543058675023a0f441e983cb0d1a02942d686830607117c059c8e7118a074c489406b87c608a410f822b05560a9c23d806b060612b405986750c160f141e983cb0d0a0d6c05286450b5a1a0c22f88e7120a08cc1a786770d020904224849088ff17a4198c0150cf102ce03580b308f611fc114821f04560abc19843e783e207b43fe433187a60f2c05283310c2e181c311809702e50cc61e583d30b5a05cc1858013103a17c4180833300f50c2e08e830b0f9105ce08e817307ce0c2e3df81430f8105ce08e816102e622ec0a388ce82e705040b9430380d602cc23d847f0452087c115830307c60f441e283d3079618a437580a506b616b439a830b060220b4387801903aa07bc3e7430b87a619bc15782a706620ccc0cb807b0d76180409a804d00261ec2181c3d10d1905ce0a281ef130505865358141028e2652035c11d044a08ac15582af100e05842ef8621068201ac30f81730c1a05fc020808684f7005c30e41738456058440386210bbe0d04035861f0452182c1128615043e185c059847b08fe0f8c1f0811d024205cc22a8a8f05b6187400b87e910f505ce115822502e501ae11582290c16089430a821f0c2e10ec03581738892022a035c5df0352046c08e820505560abc31384c504aa0ef4023860d02fe00c425185cb0b9e137c2a9806b04f6012c55a8610808f0c2c08e8173024200dc023883c82c30584059847f044a08ac045836b060507663b7869883ab04740ec416187c205840ea43658fbe2fbc3ee41d990721f6a0eac2db0232201c059847b08fe10ec08e8229044a087c115820505560abc153808b010e0da422484f504120d9436b86c10e061c342fa84c5068206a40ea86ed047e03bc06a817f014a0e140ec41d5907607521b2c209010e0b6c1f183930d960d942ab80f7006215dc24a858d0be61bbc1a085d28b1b1ffc11b87eb02861f5a2bbc3e307860f1c1e480a90b5a124c3e8455787c60474077817f10020e9c24a4365810e0b6c08e823f048202fc07789dd01aa03640bf8317014a0d942ab83850b5a16ea27ac1190cea19cc33f86790d1617a41c9833d098a095400a80b509ea13dc29f858d0b3e0ecc33b8b750d09082600980190be9076616d857703b21b041d2820883b30b6c08e81d90dae1a5c38385f50242025400987be83b30e4c00c80b509ea14fc10485e1024209440ec4209803204743ef87f1028608222bbc2db0aed201e059847b08fe08a4112821f04560aac15782a70116021c1b5844906060b6c41288068aef19cc33c86050b7615da412c30307c601f4077803b047e200424a83c70925201e04386170c2a182c16d861d0d96070c03e860901de) (ReplayFast.packedGroup 6 0xcf41ec443380aa30a2210c22702b50c8e19f80cf0ad60c8a207c27d02050e4e13182b080db2b3c573806c872308a4158437f88662db2185c38f057a25fa181c3ff09090c0613785a485eb112424342b58bb612ba13dc2770201039e01880e6843f116425842098892120a0eac3910881053e1a78bb6829b08ac05e414b8456120a064c45f096102be2648279166d01b61a5806c80e325a40bc884880d710dc1be835a802f097414482b0802b08a4112821f04560f8c0358015002e0f141e983d1079602a41ad846f090201c40648617103a0ffc05740c987c611bc06485ad0c0e025c31140c9823a03240a580130c2a18a418186228297047430085fd060617ba064c011023a0abc17a807b066603240a08135118a1aec22f86b28193047441688bb118e23540e986c8815f00441f1846f023a0abc30b86df0b5a004c2f8807b15360ccc4168141118501c6035821f002e0f441f183cb08de12041e2835b045602a41e98229044a01c401382f916e101c608e8071068a13cc27f87c080e3047430b86bd0b5a155a031c20904f6177a00bc01700c6005403881d5019201ac08e8225043e08ac054830106160b6c0f684f30fe218541d28091079e193a038c0c900c6005c00a806b023a08a4112821f04560aac15780210902115c0a5841b085612f420c8ab500b2012c038817f029a081405782b5023202440a742b58c52183430384c304fe12c412881a5022a2a82057c04b0152047410280af0c1a187c09088bc815f0464057814f8cde1924261827f029d02be13e8103015e14420a6c6150da6193c13f84b10122309a0a5c0a9055e0a9c19a819702961854353813511a6024404a864f079e1b220a5c335023a052c4a8895f03da230a0a5c14b028629440e989f68297052c4e340c980c6005c00a806b023a08a4112821f0456185c35e8119019213cc0108481056a0cd44e389510297074c4cc40c98456087c30b81190db6089435e8063002e0054035811d0452081415582af054e052c0108481056a0cd40cb86a9029a050c06482af054e0cd40cb83e30ba601941ea846e866b12f420942b588ae047410282ab055e10ac25e84190dd62ad402c84c300e2194c0bf82850d26053e2588251034a2a820a5c21f044a1af40318017002a01ac08e82af0e920c0436b83f7085a1b92031c017002a08a4112821f0456081415783f108fa018c054814b056a0ffc013807d068a185c35e86d70726021c05a80e509f2208c2968121034a053a15ac14b0456087c054806308fa005c00a806b0452089419a82b5068b0dfc59287ce856b0abc031822b043e0894114806b002a005c23e814b066a01ec03e83f1040a0aac30b86bd0db61b940a6805905690cd619a83f107c6081415582af054e0be41a28413079a103a1dac1ab034a1a7a1a2c197076a053409a86b503560cfc2108345029d108609a86a7023a20ac5cb817e829b047435e86e50d5206ac06785a70b52142c298814f02421a4c0bf803f0062208c36c8253077e2b120a5c3f1002e0054035811d0452089410f822b040a052c35e86db09e6009c1ff86e503560cfc0a683458a561684210414b80c611f400b806b0452089410f822b05560abc153814b004e0be41ff847b0ba62ad4255834488f70f8c23d81970826103e1e3840e88f711ec0548065082e01e42cf8b71073e0904043803b0c2616b4469459f87c6103a26ec05510f911ee1f183cf0792103e1ad8b70815302941e780a8829701ec3f683e70f820444052406388fa005c00a806b023a08a4112821f0456008403187ed09e61af42dd83e7156a26ac3e04063845608a4010847d002e0f8c10f82ab054e052c0308063079e0f54088810b07920ffc561823f0612125c3e8837f0db61b5c40f86de86ff0f9c0fa880a8297005410f8ab50dc2087c00a8ab5076a08ac114814b00420fc400b806b023a089410282ab055e0d041bf83ff081e1af435480510f7a1ebc0e987b2881f06a408e85bb026a1ab41c980b509ba13e4018852d02fe20ac0a7437f882e0dfa1dac6db026a1ac21bfc11d06fe11ec35e437f823a11ec2dd414b9052185a00bc01500d608a410f822b0022052c1bf86170c42177c00b861d06020ffc0318ab510520ed2031c2af054e018c030819707aa104a1dacab5082e167c028888486ff052c2fa8011002a01ac10f822b002608242f8830108fa0ffc1bf83cd079e174c20980a50bca2ad404886050b3d0dfe00985f107c6047456180a90bfa0254059845f0c020f1c1ea835b00c220b455a81350b3d0c062408273860205861bf8ac282970abc008807b0bea005408e8229043e08ac10282ab054e052c20d83b50c2e188419f840f00ca181c0cb81150826058425b875882c306ac0e18273049205841f88a80881f0f5434543b5855e004403d814b002a01f42fa83e3023a0aac15382b507aa042c1e4823f0612125c4dc814112f90ad620d85d3002a06ac264804b006201ac114821f040a0aac15782a700ca065c20984b7078e12f42538241061212041f885b1056a1b6c36f86530dc6103c19f838d07690ad608c84c9056a197c32a833f04e62a022d8c24904aa1bea0a5c2af002201ec02585f5002a01ac08e8229043e08ac15582a7029612040b085cb08ae187c00c881d0e12070c21586850dda1064387823f00b209fc25880bf0a9a)) (q (ReplayFast.packedGroup 6 0x540fe808f01fe143c54180e70e320efc28240e7891a1bf412680e70b6103ae07587350cde1bf4390870f04ee0304169838901fe0dec2c1851081d704b407586ed024e1962096c6650de6049e06080d281d70e2407586550cbe09e416985d1096103ae1c480d30b7603042eb86ef0b060b4c1bd407d954600541f1846f08ae124c248828703fa023c03e83c51586049c118812d04b203ac38687330cda1c7c1c482d30ba216ea12cc62b0c7e07dc31c85bb07121742118c0d90b5d03ae55183e3092612442378287002a07f403e83c51586039409683c104b6045c09384c3011e115c07584a10b7503ae332865f01d61962096c3c5002a0f8c1f083a7074608fc04d82ad04ba04b424382fb05921152096c3ff175e065c18c831500ca0b2454e8be2824f0f8c2488aa308de0054249828703fa029c03e83c51586023c22b87350cde1d043908115098a0e9c11f809b055a091c12e82610d4a1b4c32183c101d61c3c3b5839f0d1a083c090812d0e560b241b68c2105f503ae1c482d3067a160426c40d3850a138a023c0470d5d01f61f18491073e01f2023c6710d4e1a3c02385ec80fb2a8c1f1849308de0a1c00a81fd011e12442a880eb024e01f40698c21074e08fc156842d0d95034e00a83e3092612442a8848704b20af411886cb07fe1c1434b870d0d820f1413086390072110c06942bd823a2f6a12cc015090e0f841b682cb07fe0f1419a407d87c22a8c00a83e30926124423782870aa207f4053808f08ae047412c82cb059e0b8c2438245057a15540408083078a0e9c024823f055a065c03e858d08ca11fc4c242e387c2186212ccaa307c6124c2378287002a07f404784910aa203ac093825918421834130804909ca2e4417f86970c7200e4429425995460f8c249846f050e12441b6823104ba09840464231802a04740f185fa824f00541f183e1023a0f9432e86990e2e0964361843b048a2f6c33e40eb95460f8c237801509260a1c0fe808f0922115c11881270876308417480eb0d861972075c43b0aa20d9411f80bf01b2012432082e30d0a192433680eb0c550d9621d82e105ba0f84165811d055a09840ae80490c820b8c34284e506ca1912093c2e107c20b2c1f18491024e0e7c1b6412795460f8c237801509260a1c0fe80a7090e08c41f082e1059612442a881e508ae0af4204848115762a9c02486050036049c20f8715069215a2093c11d13b2259450b8127108d120608e82ad090217ee11f80d901190af62fd842884630f8417082cb154600541f18493092211bc143855108ae1b3431284790d160ac455d84f10d96091c0248ac905c619f41cf8343057a19041b6866104621caa366c3e105c20b2c551801507c6124c248846f05d2121c34584f1073e2aec1b6808c8d970f145d7468b87c2109420481b117ed0ba6551801507c6124c237828703fa029c047845718420ba22a8c09b01b206e2174c43b05c20b741f082cb07c6124c2a886c30d16280c1748a108d871c6438b828516ee17542ed85c50a2a2e8c07f863b017e16ba345c685076e0ef432080810e5115461f082e1059619b4332865d07121e642a8462595460f8c237801509260a1c243843b05c20b7422b811d0c4a0ac40ae8abb09e2091c12f80490cfa190417186850c9218ac038803905ca2142342c343022a08c42a8874085c70b8416e811d05c60e24038869c8c830ef41df86408cfb197438c867d0d861a6408a8285041e06941ed462587c611bc2498287092217ee156860c8ad31c4432e86250e3103163c380c50182199a20fc2bd0bf61984392872b0b7617642d1841e81a7045c06987290e1a1c7c38b85690e81187630e887e86470b4c191463d850e07fa318c2891681189e02688a68c4b0e3c11840f981f20dbc2d680970c2d18863218631086618f22a8c4c506860ef42a8849b8b8a126a30fc37503ea1b7a30ec86110ee215c00488788b27164c3a5874300aa1d1a309c289083118361d3823e8b7b11dc1ca85bc888b08dc0e9844514c117462eb858306f5172e22f85ca8943174425046058c0a18341dc83bb0ec11836302875f07821dc2302c3b7077a0efc3b145f588920db21b2c57706c9089613482248bbf0cac5c6430b89860454185458d8da61b1432784330d4d11fe41581210c921a9434d8433850210ca056c0ad08fe16320dfc1bf02b9109e5c684268ad30cf4261831086cb15a41b282ed05ce259a2b4c7dd12c605144a343db89862cda115c22b09090c2e1a183b706150c461db838f07b615a418845778ba615dc3fc45d38282050c41045cb84fe12c2225c4c304f22d6c2774225844a112c0f145bb850a12c22d8c3a3063114b617b852d0ae116a61e283c900c9169e23683cd08d510e6077808680df069c037436788720d9a2d2c0b7014916861d0806a85432ebc15084188b3f005c14a80dc8ad71ee43d587b300121eb22abc2e51671153e1058095016114e61448b7c8a63007429a44f184ba153a096c443025a2b420c3cbd10796061a04ec4f10a720272296c2c907460c1a295c2a5055a0652093c1d3001605e4093450b83622acc0ad44ff843207fc15281e283f300540fc846c89f302dc17d802689e72f840454481855a0abc0f1447d87a22b0a23dc1bf04360ac2076c26f011901be076803300dd11062628277169510de00e80bc87b3) (q (ReplayFast.packedGroup 6 0xe2c23a40c986ba0474048809703da188c4aa80830d92074c0e789cd06d20dac0408c35134218fc0048b65077e03a203ec22f0b76176c28a85d709ee1774261827d022a047446b88c501a6040c0f380bf005e012c0c7807d01621a9c05981cf0aa60dac0ba88ed14f605c2058c2890a5608fa03ec25d010608fc14486b30b161842018c0690cca19bc03e82010ca609fc06485d709ee00c4303838d0a9d00c6034866f0062198403e814f03aa1994100865304fe03242ee845f09860f8c08e80830c9e081c06781ed016225543c889ad039e1d442a98491033a05d41318b20819f08043298207023a1e0446b88c5039e154c0c58175027e19343248645044e14e2058c6650402194c22f811d03da0dcc4aa80cf03a60da405841d58cca0804329845f11ce06b44f38373019e0ea44f841ad95860c944f8414f8cca19bc034807d0402194c13f80c90bba117c018866109860f8c08e84930caa053c2d686070106193c124820703861e4c4ce89610aa606740ba813f0c9219143ba8421003619a40d685e4829f1954100865311ce070c11b864f160a22da03ec0310cc219bc261866500d20f8c04787e30156029c32681e5043a0a0c31e8493092e195410483970cd611641c5821f0bae17742dc858306f201f40b189fb0c92045e3ba841480fb04741a9857b0a7a0714109824908ea1e2c0e9855303162552018c66f0cca01a41f1835d06ae01f401884970cce0d3c067820101d72c2c31e40cf8cca02ac329845f13ea26f40f6890480fb19bc332806907c6124c336807d002a18f4055865304fe117c06485d50bae171427b80cf0876110c15e864e819f18f4329866d070e0d741f183e1016211545d1862b00fe153c303407d8cda0d7433283e307c2113c335843d08b201f405887f7015502c64fe89cd0402244c0f6865280fb029c30382010b5a244a018c665070e19bc2618069091a195413c807d0cd6116410f85d50bae176c541857f0b7213dc0ea864f0062029c30382010b5a085c058403184d20474111807f03c618ac21d8117049a0eec2ca8ac506c600c418682bb0636197203ec66f091a19543328069023a0054067845f00fa194a067c11d044a193c246865507c60d741ab866500d2033c05586530386239c4fa85ad06e6181c4f380e784562f440a640cf891a195408e801500d201f610081ff0fc60a94154864d0302058c324406987c6115c2378aa3002a01f403480cf0cca039c33083c5070e0f8c24b866704c60a1c11f83af069e07f405f8399011e24642c440e780d201f4551801507c611bc1e2849704c60a1c11f81fd01be020405340cf80d20f1422b83e308de2a8c00a807d00d2039c14781fd014e053c075808f092e098c11f80bf01be034c067414f851e07f404783e3078a125c131823f0c8e136c05f80d30e760d2c30040eb87c611bc551801501ce0a3c0fe808f022a01f422b80eb092e098c11f84db017e034c39a87370e760e1c1d784c9029d03ae1e2806881cf01a403e83e301d6098c07340eb80fa2a8c00a83e308de115c075848d050e08fc0fe80bf01be023c05380d30e6e1aec14080ff0a1e161c1cd83af019d03ae03483e301cf0f1424b40cf81021caa034c06907ad01d60a0888480d30474551807d044a0f8c2378457091a01d413882a5055207ec147841900ca01a432a866f0cbe193c32684b10bb2168c06786450342112c3bd818f0f1d033e00a811d02ba0fc420080cf0cd101a620c8015023a01a4553815d00220fc4201840101ce16ec2eb85d90bb615942d1851501d61ac4381871d0692108a075c0eb0d661ab41c4833d05e103ae07580cf0ded039e39a87210d761c3c39d8055064501a608a8419023a089407387350dfa1c84369868d0d76092410781a100aa1df42778553054614342b384ed04f6040c05f80c10126190c31480f7029a020401880110e5601a4300801d06021c3c177871881cf045408e84c30b76176c54f851501ce08c402a80eb10e2221444686bf0cee073c09f81cd0a9108c63538671048a06ac0d286b50eea1a3a075c05504f608dc44640e78dde1b1433f86b1034213ba03ac07d091a04745518225002a0f8c237845703fa023c0738075022a03ac11884c3050a16ec2ed8a9f0a2a040c02582a1033218842c6826f0562067412284330dde13bc33f42458d5613bc33842318dfa1b4c321868d04ee0924137820f04621dd426d812c84631c8408a8baf0e76206c2868103009601540cc86ba81d701d403e8aa3002a03ac37e864304de0ac40db81b1025b1a94093c1630d7503ae1f1846f002a07f40478457023a0a142dd85d90bb6168c28a810300962b04310826f056211ec272819d037a057c1f8841d0bfe013c38e4075823a2a8c03e8225002a0f8c23784570caa19bc315864f04f209bc25882b1153e01d432281b7036219240b1864c80eb0674261827909de046c03a829b0bca070433440e787c611bc551801503fa029c047807d091a0474112845701ca045c07580e70986049c118865504f212c454f812d011908c622b82850b7603042ed86ef0a2a10cc08186ab00960a840cc412d802a112417a8083048a0ffc32786450cd206ac277412788ae023c0758ac301a6195412682790962175454184e501d20efc1dd865d0eae1982073c07d0cde123437e80c104ee09341f1846f1546) (ReplayFast.packedGroup 6 0x7544a28917035a1bf4060864283ab264408a81ad0dfa190c34680c102821f520d6c4590df21adc34486cf0316112a0d3c07d00a603241b8837f13e5066e35284590d41045e1f1849306e208241ab89f281d30dc41bb820111be03dc075801506fe120a064c05300fa00c403480e90402032407b80eb01ce03e447040f788b2117437540eb8e7e117c37340c98402236c064837501f21bac4ef84590dce13840a540e980d20f8c05580a7043a18f424b875113c5014e03e806907c6014c07487e30156029c359821d0c7a124c24b86f30ea2058c34e811713c903a639a83e3023a080436f845b01921cc43a88015090a12441048bd1044a2d7a064c8db03ea263a029c03100fa01a408e805301921f8c05580a70d66087431e81ff0de60a94154816303021a72064c735050a130c08a83e304021b7c22d8731002a120c0648623017a034c07486c915ee0e8c24840e988760f8c1f0811d0396081c22a808d094a03a40eb853f0a9606740c0869d034e06942fe801b0d0503a608e824904a21bcc34e848d0306010418340d38876112422680810e661b2431f820704aa15045d140c98122238204fc85910ed014e02980690fc6237403480530fc6080436f807d03ea2642029c0c90e6a01f401880690d66034c029809e81a70a1443b8b770bb61454081808f03ea080a04fc069006201f406486b305a20f8c02a871b0b820ce41e28491092e0d6c07484150e6a0f8410086df08b61cc400a83030412027c16683148193032402580310e6a0a140178ba501a3145415a40c98192034432b806481a301f403487e304021b7c4cb81f511b90326064871b066e27ba064c06900fa1cd4018831d00ca01841eb87e3073e080436f845b0e62005424180c9086e0c0c3118a9b0122238a064c09f17820c5204fc70707c20b2c38982bf11b2263430f89d480fb00c4034807d013e02ac47380d1012e06b44f380c9005e034c4f880eb0b820c741d1830881d704744b083e1001e002c4ed82f71085034e08e896107c20b842d5800f0016276c421852d13e10326034807d0062034404f80ab11ce025c39a85bb0baa161c49480d30e4603244f840d3813e01f403480ab11ce16b401880d1012e188c39a85bb0bb614545d2804b133a063c3598ab503d224a40f981150106020436480dd0c7e094c11d819d07b5034603e8069013e02ac47386df01a224a41d589f506e606b44f340d180d200c403e809f0156239c06886df01f202fc07d888f01a618d406186e30ea2279c1b9839f13e9034e13080f7047e0a9c144819b0179034636f80f907c6125c36a875113ce0dcc4fa83ab06ae24a406080b1810218d204fc06900fa00c41f18201014e087431e81ff092e09c404f802f011e04744b0899d016216ec2ed85150206063c3f084e5101502c63f1899d0d76063c1e2875a813f0804053821d03fe09c431e808f1252034c07f80dd0dfa143c03f85450da6092411c407d806201a403e809f01d603a411783e306ae080405886eb0dba1b7c2dd85db0a2a03445d281d506e60d3c3718751171226b20eacb891379034610086eb0b7617542e286df01621b7411783e306ae03ec06889bd114a147c52681c58312053e19b841881a300bc117834f03921b8c29d848d0a061ba42a380d081d700c403481e5015624240f680eb01f622244db83a3065a0f5a075c03100d201f40f280ab1212025c39a85bb0baa161c0f68723183e26dc064c3ad0e5a0ebc1cd409f806201a404f81e50156032460f8909019b025c11b86f2819301a41f18031013e0794055849701ba0eb406486f3012e23fa064c1c311fe024404b862300fe1b2204fc09f00d228fa04fc3e3092e01f40188069075a027c06482370daa1bf41008285011e1f8c0a740c987c2047448e800b001e20d42b8892c813f0f8c24b83ad006201a406689230192027c0c780d3116e1f8c35d40c987c6125c1d6806900fa0d5c49d8923072e00c443183291262032413d85150bb616ec37582010fc60194197894081931bf45d580d280fb00c403483e300fa032424980eb0dd61b7c2dd85d70bb6177454f85b90a2a1b5411980f901061af412482850986045411b8ba5009607141028227156a154c0c68230838b020c35e811d0412020437380dd0716084c48e81d308e903ae1f180c9092e0e5c249807d06ba00c40348201011e1f8c053821d03fe082413880eb029f270c11b86fd0d56063c61440eb822a047406980ff0e6a1aec37e873f0a221434263838b0b72160c1bc83530af614f40e282490426152423a818b03a62552064c069019203a607580aa819308bc03e8031022a01a410086eb0dbe130c14285bb0bb6177428a80b101f2020c35e80c9174a2e24074413f8102037a074c04b023a255449181cd039e08f42a9819d031a065435440c980fa01a410080310dbe03e404186bd023a03244aa81d3139a0da41b589bd00122682064c03101f601a410086eb050a0454017851f0312062c06440cf839a073c1ed40c9840207245d0853714b204e408e820f02460f6c43a824704a6094402f869310461722058c2010dd616ec2ed8515050a235c0698103017e012c0c780b10d5101f6018806903ca02ac03e8735012e242203ec35d07c604742dd85d50bae2a0c2dc80c911ae2314069807d03ce08cc24986f30932111448984490df2))))) (q (q (q (ReplayFast.packedGroup 6 0x227c30f8377112d049e09389ef03da07c461a83731359049e416811789ea23fa07fc3d10db6194c25d84b701f21aa4032805510b903e60cb819903660182069c11d187d032e1cf8b1e819303e42d68606818300c4060821d014e12d410040c38c9a024c30840c180620a4c06040538062014c05580a705260874060c4b503fd01f608e807d028a051c433407d823a21b40a0888080d322340c7899880a700c425a80c300a61bcc33281150062047410086df00fa1cc403484890e66032406081c30d9208dc07480dd075a099c03f81e30c4603bc042843b04161c8c47f83b9030607bc220869d02ea22ea060c05300fa1cc40188069091203243798733049e131410086df0cca09dc08a811d11ce22f446381eb0196030431f80ff01a614342a4819d02ea2c9c34e40ff8096063c359829707a206540d9871b009e17f2069c2010dbe103c33240cb916a0eb446e40c98de61ccc12782010dbe19941f183e10122188c0a5843b0192034c3918455077201fc251863f0b9a030458c40c98cca080436f80910c461bcc0f681f10386033449186c900fe0372034c2010dbe1bcc332872d01c601a406580fe80fb080436f80c300a61bcc3328031019201f4244872d01c601a4065c0cb186d01f623882010dbe1bcc1f183e10e66045c3648451038610fc03e41178e66199410086df0122188c23886f307c60f8404181170e46113c06e863f087a030461b8926819311c406180530de6199401880ff0912049c064811701ba20dc31f40c98e6611c41f183e101921b22093c2010dbe1bcc33281c30d92045c06e863f018203a208bc3e307c204741338ad303c503fe10086df0de6199439680e300d2032c074c8b303de22da061c66500a61bcc13b811500620f8c1f0811d054e0abc1558205002a1cc4061862301d21b2410c82210dbe16b42368683022e03fc126824b049e18fc34e873302fe00ec3ba8021080e05ca08bc1a103561acc340872e81ff0e542638ba881d3030c31180150e62131c15782a70cca014c37982770062092407482010436115c2598683032e1acc0d084fd07e20fd4215872e81d3072c0618623002a1cc402986f300620f8c1f086df0b5a11b40e1806909121ccc064c451171d030e00a873100a61bcc01883e307c2087411186df08da1b240e1806909121ccc228843f11ca01f64cd81f513f901a637986650e5a038c0658929116a07d448f40538062122c399805300d203242d6862300fa005411180c280fb014c018848b0e6601a406485ad0c4610ec15e86c9087e1cc425a814a80d3014c3328031051a123c396807d09161ccc1d980e90e6200540fe86df0b5a09f431180ff0d920954103806881ff097403f860e81d3014c3328031051a123c396807d09161ccc1d980e90dbe16b413e820d0c4603fc034825504b61b2403f863e80d3131408a84a30b86173c286855302020674025818d00d103fe26281150446089c364868304aa128c2e185cf0a1a154c08081a1034a012c35981af0d3903a62458733098a0a3408a820109d607f410d8457096613c40cb8205043a1a0c36486b30c46095414081a10a8605f2067c07f01021152064c20109d6119c27880c38e6210fc364407d817e030c11f82610c7d014e018866500fa1b7c029848f099e237203ec48b0e660f8c1f0820109d6119c25984f10e621b24228843f1219014e13e81e5091e1cb4245828d023a033c02981e700fa032436480b3096624340e988c281930f8c08e82bd002a088c110846d0e62188c34188c5028616f203ec733076610ec03e86c904ba08fc05f80ff0936143a03ec43b0e66131408a83e307c2072c12a8451094600542e185cf0a1a154c081819d0316012c034c2b10a561aca029c8d70966234a018c06900fa014c064803104021b7c0f880cf83de2342018c03101921cd4142805300d2023c05580a7043a18f408b86f28193014c03e803100d2032410080f701d6033c074828508be049c21d812d091a112437186dd070e0d3c1d78b5b0afa0d82096c20101ee03ac074845f025a049c374843b04aa0a1424e412d88be0a1407b80eb002a047435e82bd044a113421d86e90dba04b42ea84ae825b0ee424d40e9840203dc075801507c6047437581ef03e203a436982bd044a113424883570ea220b2074c11d117600541f181cb03a623541bf882d090a039c3a882f3011617d424840cf80fa01a4064820101ee03ac02983e3023a124c11280cf0dd61bf40e186d2819f01f403480c9040203dc07583e3092e1d4408e8493044a014c0188115050a117c36a86bd019e03a40b38692824f005424140e9823a09b458d40cf8402047435481630d261dd420a86e50346033c27d40c980a601f4018806907c6047404787e30156029c10e863d03fe124c13882a50552060406480e9024e089408b86be824f03a408a81170d561a540cf825116ee0f6c2ed820f0a2a19dc5cd8aa7003617ca08bc23701a203fa074c12d0df903260cd80c908b2049c37e40c98df2058c35b405380fa00c408a8069023a014c064837101d21f8c05580a7043a18f40ff82a9022e069c27f81d509ca06b20ebc6d308b21b3a0d6c993023a256c0ad8805035a050434641d580d200c403e8053019203a4055811d034e13fc053821d03fe0f8c31e81150fc60aa408b83ab07520d5c272808102b6) (ReplayFast.packedGroup 6 0x312c0dc4071806222ba01ccbc706120f2405383c7060a0f8c1f08027007201dc57d8535176a0c4c20482af09d611bc24281d48073009c15f8bc706120f240538ac3078e0e5c1f0811d00c60b0c2058409002a09b416282f7030600e40ac81ab0f6900e608e818315860f8c0b980390a56136c03881eb08de0d1415a426d95860a0c018824307c615ac13681730a56136c23783450daa0ad413242c380c6009c16142c5850600c4497880d0fde1f145d5881085870c241e483c70bbe06640b987ba857f0e7418442b58fce1b6a151c3ff08590a060188280853b10644f7429b89962ffa141c03113f10a064fc8237127d09f662783fa84f711a4606846e818f031c4514265926608dc4f4418584ca06120dbc1b70ea909e60188a9884ef0ebc28440a587aa0292136c7c10fea00243e94149836e0e4205ac3950b7213dc23b8149016909a649b88fb13da0024517425d8b8e16d4239425b8ab6158c17282d505ae0b0c0bb833b061e0edc1c38c0a84b30dc45f9425580622a52129c52b1555094614483928037089c00d80bc8443088400b424f805a196a126c3d5078e038a125c4eb182509261e783d3158509166198404847f224c0c7899e847b0f1c0ca4239884a101a119c1150881087e154859e815f093c0574207849e15d2034c069042503a610380e8841b0a146144207811e30da0fdc35d0465070615b8ade835b0a140814195885e30820c6c1e1170105de00782c4825700bc49a40a5879e11ba01fc295051e029201ec1770aa500e6324869b009e17aa018c03d040e00e402581ad00620834104810102e60704214403d840e00e4025812b007a00fc0d68031079a08c40cc86710c9a1ac435a86bb076a0cfc5ac8b76807300c41e581ad007208344548065051203e201cc1ad006200e40c683c3079a083410f81010eca0a242c881b5040606520c6c231006100e60188231035a08e40328193007200c420683c3041a07ec11f82b1017e00540c6423980620834118810104130a245e2415990de05e4417412b8062062408081ad0312081c03288a9031200c404c810187960f3420c403d806200f41e18765147502660c789c0807b00c41e58209035a00c420c84130362051c1e1820d03f6087c11c8289047e0ac45c6804b040602fc0ac8099025600f4080423384661e2421e86ce84730a2455e421f80620f2c0fd8613043d063604c81018cba1c642a68b76813302640c681010a2614542b785db095e0c8439040998cbe199c1d88321013215b20c6c115053a0a1413e87210e7e1cdc375833b031a08741ca86288467110c3c4423187960f34209422d8d26048435e421f835a00c41e1821e83f707ec131820c843f183c10642178956124a034cbdd00d1084e08e8870841b00c41f183c3088d06e60b988a880831a9c36280550c9d00fe01883e30ed2010401f803b07860f340dc8496841707bc0f888d2835f194c36d80550d5105061e58064813705cc3db4045835e0fca020c14103f609b43b481ad00620f8c104804500820f0c06f8b44808b1da4104803107c601141e1849701de026a104c3cd0061081e1e5803084070cdc03041fb80620f8c1e1880282e705cc32f85f9009a1ac20fcc8ab112621c41ee88a280eb029402f811d02ce07e403a887083f305cc2c9865f01221b6a03ac0750f75051608e814483ef0f84204848707c21024012811d03ee06bc2bb898083ef0f84204805f0c8a17a433883f30c4d07561f1846b08320b6c1f0811d080a057c0ea868d0cea1a241f9845b14a507ae08e87d902f21e9a0f4c295032d06b61e7803083230304029818b906607b4421416383da062a021c6d50d52058c349403983222cd2018c1ad00620f8c08e83d307920f5401c830909220a2c131823f01aa0ac408381fd08de010c07581eb0905010e02184131489010e0e087750086213c18c8034835b00c41f182a7055e00540d6821d08da07a41e983d502162774075819516fe29120f4c2ab03ee00c2031c0630bd20cc430541ad806206b41ea82ab006207a40fbcb47007106b60d68219010d00e61f183c907aa125a019c0430d2218cc33985ef006600e20eec469040106b65498015055600c411683d5035a077425541f58d921af40f9c053018107ae1128449011906b615582a707c6124c24880db047d05162bb81ad12a205144c04141823a2a4201ac141006a1a620f4c3e301ae035424b40f785222d4a075c0f701d61cc20eac11d0aee0474343898081ef03dc39a845b0dbd06fe1488c46835f06bc39c83f70e1506be1fa83f90e1106b608e87e50ba61fe20d5c5e10d2d004e00984e8806b050401a862e828306ac01981408357178c01b863a828300d42fb4039823a20fc41e81410f5100d601a80390bd5066e08e818303361c7a0d3c11d037a006c0ad41a1823a18bc0fb80708337047439986a303361c320cfc3e303f1066e1698070831b0c841d88b108317279c1b989f483031aa404b864c82e705cc32680510bc905ce02a804f0bd9059e08e88d3118605043e540ad815a182a0a3c015023a10040df412d8cea025c322412791ae063c42f40ff85ce19e2065c00f0019030641680c1135a0dcc4de40c186ea0ddc4d2405383de07d426f4031818202ac0298031019611f41e884b5078e12ec25b84cf01f2019409386530db61aa402a887d01fe)) (q (ReplayFast.packedGroup 6 0x4c22b804b002a07f40478111041a195201cc4ad009e07140014013809e01545bf8055009e000c141803104860f8c009808f04021b541e783c903da1bcc16f835b0181004e018824300aa000c02e86ef00b217cc1a0804b007203dc26881bf0c12005433b86f90352004a01cc03104860154001805d0daa00c4121805507aa1bf400183cf0792044437983090071015602782830062090c1f1865500aa1bf40368411052e0f341e3847d0de6030c3f1835b06121b54060809703de23fa036c04f00060cdc03240558062090c32a800300960a1402a806d0daa080404784e680db00c41218655050a000c025828303e2139a02ac03104861954142800300960a0c25885db0a2a06b404782010daa07b44e8404f813201b402a80310486013c379800300fa1b5406686fd08be034c088891481a700c4027806d00fa01540558910819b00c41ea84c1052e019204cc06d009e000c1f1807d08de0f5425f80f900c901f6001807d02220262036c04f07c601b406680d187a211ba066c0310486013c379806d0daa0f4437e845f00060cb452240c5823a262a036c3d300aa00c4121804f0006012c32a806d07a21bf414281ad0a2a176c28380c3961a0802036c0310486195402a8003009609c4149810301a21bf202ac0310486013c379800305060f8c047805503da1b54036809900fa1c041998a2106e628c204cc20107c60f541488469002a07f203ec07d00c901b60188243050601540f686d5000601b418483c90b5201f614780f880db0cb40014055811e00c4121804f0de6000c4d9832907c60cb4184839d07920f1c2d480c1157e03e2027c0310486013c35583cb079e03e414786d5079a1bf432a82850006012c14184af1396176c0f685150359013e0018189079e0502004c3e30dfd000e00183cb00da0024027800307a60cac0cc807d00aa056203ec00300120cac0cc83d300da013c018824300fa1aac04c885c80ab030c1418031046e015203ec07d0c11028e2d680c90c4501b6027800300da0f2c001400980060f2c4d98031000600241e8804f0506090c1f183d3014e092c0c1846f02b22ef447f409581d623fa004c04f000626cc00483cb00db0f4c05340098062090c001804f00da002430483cb07a601f637980930ca901b6018824302b21aac0c7885a80ab01f4036404f809e0154001832b0331013e02a804f00060254140803104861aac0c7832b12410256027803110c901f60c7886480db00c44924055806224e4027c283046e000c018824307960f141e9803f0de61bd40628637009e0cac0cc86ab018e0d3c04086f0809f000c4d9803104860a0c11b83d30caa0f2c06980ab03ca2e24450403f87c62e0a001c03f0012000a01fc309000600c41e18ac3073a0f1c1e48265007e06f40ea403f850600c412183e308de02ac0ac803f0dbe03a40668664807f0a0c0188373046e24f201ec69d0d26025c32540038062090c3778003061200f435583c70792106432a805500e100f60018309078e0f0c01882430de6000c18483c90caa045408e852b16361a5414183e30dfa06f426182850daa11bc055809708be172c46b88c50bba05d40f3803c8073117c47f400380da0f34001803104861bbc01f86550dfa06ac1428199082612bc2ed85150072023c55a8031048606b402785f30a622bec0d38adc80db00c4121803f0caa00e4055806d037a06aa036c0950062090c37786f31586288416986ed000600fc01c80ab043a19541f084670df2028c0cc852b0a62304c26d8ac10be608e437b8677009e01f41fa806c81470254018824313661aac25e821a812b000c01f80390156087401882430caa1f8c0ff8293035500fe018824305060f8c07d89b3007e09241e781130de60a4436a80a503da045a01fc0310486000c1ea86fd07c6028c05086f308de1b5422f8a48800700c41218003012a078c01f841903d61aac4e5821b831e227201fc199007e1fca0f5c09503c6075620c81d483c70f541e680a683ab0a0c0188237128506f60cc852b156a136c20941ab8062090c37786ab0832015444e4159850608dc01888b88187030c35940fb87c60f241e7835a812b000c01c83cf07aa044c1488295083200244d980310486182437986d50d5602540c7885c807300c412180090caa00e4069c8a101f6240201cc03113660a0c45c8bf910c900261418031046e24e2001c2830062090c1f18309057e2f1c1e383c91586029c004846f0006030437986df046e03a2001c00900062f1c18483c9014e0a0c0c180388013000c15f8bc706120f240538ac3078e0c141f1811d040213ac2348c13002a10640fe82a500e205cc03c831305f608f4004403980622f1c18483c707c600e40cc852b156a104c0da84db054611bc075891480731064018891080070afc5e383090792029c1e3830505060f8c01c8159004606f403c83130006104c0cc80711382034c23781af030607bc48740d38792029c08e82010436034c0fe823d054a00261b681e30115000e182815900460c2415f8039037a01e4189813d178e0f2405383c705060f8c2138401186211a420c8201031203ac00181ab134226f446b8009124506ae0538201050604740c188c5116e23b4015800f0c35060e2d681ed01921d72001c2830c3a229444a800310bd056601c830907920f1c08e850b0832) (ReplayFast.packedGroup 6 0xc01880e30c9e0f0c36480a70126241a020c01f000600c406a80d904821d34035828d00ca010420c88a2818b10ec04a8015023a13ca04fc6c9087e00da01dc11d04d600ec2e440958006027c06280d707860f1c04a4077803e01dc5a78064818b007c0188309148102c6100800301c60f3c068409f800600c40438099008a1dcc146810d0786025204cc3270005016e04c805b07aa0f1c04f405b80b60f3c058405b87c6016c062846b01a303ac01880891491033647a89ad03da279a062c0b100b6000c1f183cf08d2041c10040b1813200c400180b115f20372058c0310f05027e001803101be038c13782408133016c00f800307c6047415282a7055202640588089018e03140bf80950786038c128828700ca106405485a700f205cc10980c9113e027c0f8885c81931a4c0bc8830812b0f8c053846904020252063c003078e0a3407140c580060f8c062828701c60f0c05381dc818b000c04a80b387862dba04ac3e30b4e02a404480a3012902c608680028133000c086805b0162022415482a7003e000c1f1808101ba037c1288287013102c60448031054a129c15482a7003e000c1f183e108a601fc10f80dd01be13c404cc28d078611b407584191489025e001807f01ba037c278809680b700c402d84a8812f0f0c055403d870a022408e88ff007a25bc0bc884e8113007c044800280fb007c16d804f056a1f1a037c01f0006042c030405b80b6112408e822501d9016e0018031094e09bc1318326803f0f2c02d806f04c2007c0018107078a037a037c01f000600c4083805b01560a1c1204053847e051402987bb05da19e201fc1fb007e1b1a029c1451042284c07f8a22809b0aa41568240808b00c4554403f83f61e2421f8726806f00c452b40358d921afc36386a703ae1b4c36881fb04ea0ee4103401f80fa0f2c1f180d1008a00dc01a83cb00620f4407583c507a600fc02d801506061d3420a801f06ea03240c080bd003a017c063401f806a0f441e5804501d60054181805b07a600c41e2874d082a121401f801f006e059c4818bd106e223c2022c01f006e00d41e58031008a0054181803f078a0f4c1e8805b0e9a105448880310006037c13082410552032403f80e7018a2dbc05a877f045901161e5803107a601140518914808b016c01883d300060f1406f826104820aa43a68045006e0f8c1f0811d00fe2dbc04084530efe01340c080b30d4d013600f8037079604740588135012e00f44aa81210c9d011601b8035000600c403783c507a600fc02d80450dc6037c3a68653003a0394354805f0be2014c026834f114901be04c8045879600c41e283d300b6028c3a680b10d51007e01a83cb00de19d402283d101d603341e9805b0146004c00f80bc80df0f4c03740b582c60302037c037006a0f2c1e880b5019a028c037812c819b00c448a40b581d6117c022868c8163049c47f832f121d00de1e5803707a21cd201bc03507961b7c01883e3095a11bc1e280b10d0600dc075801506060f4c02d874d0d66105409a88d303e2266201bc3cb006d02c61f18035079612b4237804501d600da037c01f1511011600a8c2a806f0f8c256846f0dbe00c44ff89d103da245201ac3cb016a0f44022807d00b602c43bb80cd006a1c1c39a869d078a089c0d385fd0e2600dc261834702361cb41d883110e462a24040801100de18fa01ac77707c611bc11381a705ba00d437587190e1e18043528343071200dc069835b0321034e00180bf01b603643378643012e1de412b40358eee0f8c2378227034e0b7400180d308be03a406c803503162102074c45f07c60d6c18380c102c623fa069c4c3000602fc36b85f10db21a4c1c48343023600dc12b831100a5033605880b500060f841e283d301be0204166831a8163000c1e283d316dd014e05886dc808b01f402283d107c60f2c23780b505ba000c1f0814d0456052c012840908760dfc5e08c0f078a0f4c5b780df00f202041968337062e291406680c100a61b5c37586dd0db20c2c32940cd8e0e1cd4391866506161c4a022c3d107c60f2c23780b501d6011404cc099017901161f0840b000600c401283c507a6016c06f8261048203bc1548079066e10ac0228a4e816b016c01c83cb00620f4c051890a8133004c02d40198d06188c00c870680fb00e402d406d807211ba02dc003078a0f4c0714059844e069c01883e307c2047457c8455177e0fc40ab82b104e201643a989ed12ea1a7c34885eb039e073411a40598062215202ac81d0c2d013e1a287ed068a0f9c3e040398ca2004e01882a705560902001c281009e004c25e805500260f8c23783cf0062090c37e80390d5601541f1801308de1b5413f8457009e000c02582830caa080c02d84b10bb62f1c28a89b303da103a02ac01308ae013c001804b0062090c02c8299053e015437c806d079a0f3c37e865500721aac25881930bae176c28a81ad011e07f42cb821d0cee02d43044055802600c4121846700aa1bf2036c013009e0f8c23884bd08d1017616983d90b0a0dea02cc0310486004c02c86fd097a013a02cc01308ae013c001804b050600c412183e3095a130c01c86ab0326015437c8469079e195408a82850962175c2ed8a9f0b7214540d6808f03fa081410e82190a92182435f81d102f9015602780030062090c01c86ab0326))) (q (q (ReplayFast.packedGroup 6 0x8c32c820d0e1d006e00b800900060f8c00d846d08d2087414981fd078e2c1a00dc01f000600f400d810900c9006e01e828f052e006a01ec0170012008400d821d09a2030a00dc0eb0035008612680028037016c0018aff004200241f183e100361cc401e8083089e1c8c21e8036807b1cc41f183e108a2027a00dc00315fe005c00f8ac3001204740448099021601bc47f803b00fe038c00d83a1025a02d4116896e8043007c561871f0e661c34374804f0e79005e00f8ac300b60f8c010804d007a010400b80390e3e1ccc38686e90e7a11b4027c2d308ba0332026c01f0006042c032403d8032007c14481e901f1005e001810b0062007c1f18021008200e4236804d08320a24120825f04c20064009801701d62b0c0048003017e01843a681a7017a0e84576803d0e6218fc364843f093d013600f803107aa0f1c3a680648083008400f800300620f8c0828ae90fc61d341e3846880430064009804b00b6007c00180bf006201d4085814700ca0a243a680f9081a005c12080d9048e097c01080390c7a023c22b8027098a010c02280230d821964387867900821a5a022c01f000602fc390865f0d8a19fc020869a8087000c05f86650e6a1b2434e86830083045407e8285041e069458a4027803e1c7c386873300470e2402e40218006002400f8ac300b602fc1f18aff08de05342418aed0876066c24f81a0801302540218009028e01d408e8095002a0024021801902b605742018023000600841e18079079e2dba010c009012a005408e804300320574201802100860a1c03840218086006408e8095002a00240ad802300f200c4120804501e90066018804c80130024013801f05b6010c04a801507c2008431e84850152102400c820915f6018c02786db0be21aa402887b50f76040415a40198086025400a80210c7a02a40448009004e007c16d80030062042c032874d07860e84051807d11fe00640f980548043010c04a8015003e00c41f180930042019403a82890e9a03e420683c3014e01b2010c095002a024c0448009004e010c00f802104122bec031809a8043025400a80930012010c00f803107c2102419a80850012009c021801f05520a1c03d8145015900260218041012a005400f8031004201cc1ff8075001211e404983350332021c1308241055201ec0b988aa810f025400a8043057a021a03ac01f000600c4085806100ca0a243a680f9078e2a6a004c075012a010c00a863d0152008417e848300120e140188071010b09040228261010d01c6021801f051a0a2c144841900e20f5a03ac095004201cc1ff8043003e000c0188ac302c20e041e783c3046208043a680df00ca098412082a900f605cc03a885d0c8a19d4048860a80e7005400f82730909008604a8043002a016c00f800307c600840428485090e058404982fb00e602bc154828d050e01e4059846e815f00c41f183e104820114156826104be115403c82c9009101ce04a8015010a12140498043003e00c4032807305121d340cb83c71719021604a8043003e000c01883ff05f20214085806500e60a243a68bd9032d021604a83ff0112010c00f80030062021412082a9051a0a2c143828900f2104c5b78071811227bc054801f07c60f0c038846f014606bc24a8a44810b0ab4130825f0ece01e2021c095002a016c00f8003010a0c240718043018a043408583d5012607f424280d1004e0ffc05740d1812a021402180150006038c049848502160434070840302ae008c15880f300f103160018085020e038a021c003010a038c04a8015018a051c55387850362041c00f8417061227bc00180e309d6024c522820b00850316001808501c6007c1848095002a016c0188107021a042c1ea83cf012607f456180af06062bec031804f056a204a057c01f0826066414e8a450416185c37486eb0daa19d437286a9023208540d180ae810b0f2404a83c3002a007c00183e301ba029c04281fd01a20f1c23784190826051c0da8303004e0ac406280f30e89034600f808501f202541e18003014e00540fe80a307c602241e383a108de120c47f80d117ce007c14e8769008607bc46540d18006029c04a801503fa0f8c237801f01f22b0c14e80a301ba010402d8031089a07d45c980f106d60c5c1588769033a076446881ef0c2e1ba432986d504220ef411940858786029c00f808500ca0a3c051808911f502161e382a90786029c00f8085051e066420980c5812a051c00a83e308de028c1818bb5004e018c03e40858552000c06e801f010a05cc0778078810b007c20c80708083025400a801f00060f8c21d80c50906021421c80930082038c1e183c7014e11bc27581fd051e019420c80a580f206e2020c43b0062010404a8015018a120c0498003010a021c0788439003e02241ae822f01b209043a682a9051a01941eb8419053a01e41b7817306a2084c5b1857a8083025400a80c50876120c0498003010a021c078843900d6007c0448031023a010406880e30e9a090403282a9051a0292068c095018a10ec00a848300d602140208093000610e400f808907c604741e183c7014e11bc27581fd051e0194052c29d00f2074c0b9886a8127000c1f18092810b021415e809880d716840014041812a10ec00a84830006021c078804107c601ac049c107021a07f4052406b8c2a) (ReplayFast.packedGroup 6 0x11400a8937003a0954294803c802f011400a8937005e08dc26b853b039207940138819002e2822013ca6502ca1f8200bc34d002e09a2000c01500aa0004004804c8003002402a800f002a01a40158055000e003c0008045004e0054030818f0f2a1e5c4078a071416018c0a18b67141a149428e85610b1e00c418e803700ae0b54475806705c22cea018c4b3086a2ebc150841b04f900ae02a8045002a00ac032803106ce28ba018c3e90566095451f804300622c4a034c01f1409019602a800f002a2822031c04303de0dc45b58c5106aa149c18f838f04ed00ae015805480c30154007801500bb004c500405b83de14bc0b784cc80ab002402a402d805a13545894055802a015444d405181de02dc2df843906ba072c028851b0a76014a02cc22908d501560228015141200b426b853b0a66149428d818f0c0604ec0298121038605c2029cc0514dd01462ac857916d205dc1a8835307620e241a18508808310d42598a5d008100c653a8030809f0b84316404d801e2242025c479032a2c0c2354049801e2812013c015004e011e004803a808b00544f640438af614f42b98a591692048c59f4041896610d410b402b802a001c015403f802a28ea01dc00f141100ae50e81871031009e013803a8047008c27c4027802a2d8429d85330056093c4f68027046e04840e3403d979a291a01dc015113500e615b8278806f07b41b98a78806b2f4c1fe4033865e2e2a013c237004d00c66288b091671009e0e4813502e1008e15983ed0045009652c8a5b096604e409b81e503122a1459884188007000c0e0402380062b7a010c00302d5007e00182b8803b000c28b401b8a362d72002c003000900661b88a7e802f16941e78ad6802b000c543401380062a92004c5210007000c00b80190012041c055400980260054004801f0176006c0cc852b003a0f5414a84d30825007600a801b0a56066400480890032005c02d801f07c60f84010846f0826082404c807f010211540a580eb007e291a00dc0890032007c00b8ac3002a000c1f1801d0046037c1e383a108de006c060871b0d661374332401b80320f8c00b8009003a000c01180df078e11bc00f84190036052c21d8089053a02fc012849f003e18d431581ef03da1882011c0130012007404c80890176006400f80171586000c05f803107c6036c1ea809316fe0d6c231829d048e006c0a5843b00460304013802500660ecc24f84a30c6a170c54f85ca8067007c00b8ac307c60d6c060808900321b8c0f781ed11fd009600c801500b61ba401286b8804f006400a86eb0d7600960f781ed024d008e00b805b000602fc399849f0c7d006e0448019002e006a00ec013001202ec02d800307c60f8403f80f10102115400e80d507aa024c1e4814b0161007600f802108320072010c0030062031c1e38a76803b0f8402d83e308aa005c0448019001211bc0a5801b81d6291200cc0150012007c001821d003206f420c801b007207f427582911726029200dc009016e004a00cc009043a000c14981fd01420f1c07180df00322aea009c01700120f8c009801b029a11a4236829313c1006e009801f002e00540018031033e006c04980ab1726038c03b83c7037a05cc20c88ae8037006400d80170026067c00480930156025c55d808c8037005c009819f003e2b0c00a8009000600c41f1811d06ba020c0408089012601ac04c80df015608bc00c8397078e0a1c609842100f6106414e8469048205cc12f821300360bf43ab836b008e01a4019401b801204742108013003e005c5618015003620ac03484791782014a00dc01f002e2b0c00a83a514da225a009c0170012000c00d8013020e02ac10e863d01020262009c081017a004c04c401b8012006c05e83e107c6016c004801b029a113c10080170026088c010803f01d600da00dc01707c60054004805b003e000c1f0811d020e1f8c055821d0c7a030c5c98099049a0a94154807702fe006c03f8419084205cc227803f006a21cc034882a8037002402d83e307c2052c03f8454802f002402d801f000600c41f183e1023a0f3c1e183cd01c6037c00980190e9a106403f80170036008c22a801d084202f40fb83830906102c215401d802e008c00d800300120f3c1e180e30026037c130807f00322aec04483e3023a00940ae801d0b4e2bc45b7877f00b1008e00483c3079e04fc001401d803e005c16d83c3079e000c07180190026037c55d83e306b216941c2401b802a0f0c1e7800301c600645b78078802f00241e183cf0062000c071874d0032005400f80170b3a05ca00bc009011200541e183cf0062000c071874d003e0f3420c89ef002e004c06f807f00322aec02d83e307c2084c5b780810efe032422a814b007e221c0f788b0802f0b840018009079e0f0c071801301be01fc00f83cd00621d3420c801915760dbc00a805b07c60f8408e837d0706169c04080bd086e11540b98bbf05f207e200ac01f000600c400a83cf078601943a680e2802b002400f800315860054085806f00ca00740d98745002e2bfc3f1819f0c8e025c5c980ef011a097c3ab8048802f000c05e801317250056004805b00060f8c1f080170036005404c810b00de038c0d383c70046033c0a54023803e019401d804b07c6115c237828f0c8e07f41238267011e009c2628043008a)) (q (ReplayFast.packedGroup 5 0xd7451f876d145d002e0f0843107d60b1c0aa8a7d001604a4229808d011612940a4855d017a064c087805e801b07bc3b68371001a0d742db8b4c800f001401c80071439003e163815102aa10c400583eb08f2003c56c84b308d606341e184b8800f00141638155027a002451d8007141228fc517850105ce2062003c4b3000e06540c48100801f11e40074005802a287400a8a2f002a005c013802907d6001451f81ef06e200342b185b71672006423082e108e2102c0aa8818800b0fac259801d000a053a013c0150052005c1f58027147e1db4006856316720b04016889a804f002c1f584b3003a009c0028bf70832109411d83cb15162a12014c0090052283a011c015004500a61f58009004600840148a1480470024504401d896610d459580410265001600583eb051200740028631025d005e00b8015143d005e1f580170056008c00a8a30804700545218023148900ae00480151415005e1f580168053003412c402386be1db2000c023002a0002013c2a503be0072011c015148100762f3800b82a6002a003c431096611e4025846b063a001a008c1ef0a5e155c29b85730abe0044533401b8746269a008c5b3045e004200bc021147500461b88598801f0bf4122400d8a7a2c72000c00112e9002e0ed8ab0800f12cc150400583620882000c11f002a001c00e8017002a28cc00f8015000e004c50c800b11ee050c0008005102a02dc0068a0505ca003c082874f0b4a0dbc0f28aea801f001c00a801314320034502879b0f3a24dc5d8802904b5003615d800e800b005400380131432050c00b801105d6057c00482ff0cf60012005c00d003e002a007c0091409002e003801513d5001e004801b008a005c00080150062001c005800f140e2114407802311d607b41b98bf50a4a148c2bc802a80470b4405b82fb16e5006e022800d008a00540118143004e006c02e805b099a28340128a0a8037009c0a1861b09ae059400d402782d205b428c4023806e011400b8015140e212c3d0879f11f2004c0138817004604ac01780508047005c00a8a1b004e205c00084d7099a146c29d8a5b00a628d401d81d3147228dc012813d004500de01b802980520a6a01dc37116720b64170831d16e62bb405c8b9d02b900de00b8015146500c6007805c802f007c00b402b8cc6027200bc009002a00ec00a80171032009e013816d02d2298a00bc015141200ac00a89ed145e005c00a8031019602fc3d1884d0f4a014447d40318196005c00080150052135c28d8125027a23ec0828add009e1392015c0150026287200ec01f0012012200bc01f002a28bc00b8015008d005e00b83e90566) (q (ReplayFast.packedGroup 3 0x2bac28e836f0b1e00d2006c3ef1412000c50a8a0f00170fbc0064007800e005450e4007800a001c0118015145e28fc0f783711466097451e4007800a001c0058a1d00662892005c007000a00fc0198a33001e14dc1ef84b3086a0074117800a801f00240198a09096610d452d8aef06de09ea003c005000e287415b8a25096609545e483c51715001e1ef8021086a00140038a3b09660074117800b0a6e009409e8131025e076c0bd8287170d002e0e381c9039607940988059170d001e51d801d045e001c09e81b7004a04cc29b8aae800f04c4097818504a606ec5fb4005800e0014004800f007228741f58a3b0016) (ReplayFast.packedGroup 2 0x280030001001600a89b280072a34520801f008a004c0018a1d00362892001c007058e04f40f083ef08620014004800d007e000c005800f003628ba007c4310022005451f400b9496002c52740038862003c0018a32801f0b94259800f03ca2a14235836f08e2166c577400f8272))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19664 : (runProg 6 (evenMask 217) (s19664,get4 s19664 0) p19664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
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
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h69 h73 h74 h83 h85 h89 h110 h111 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s19664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6829 u89 89),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7733 u37 37),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2672,Z4046⟩,⟨⟨(R u74 Z498 74),(R Z7101 u83 83),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u32 Z1580 32),(R (R Z3099 u108 108) u128 128),Z4286⟩,⟨⟨(R Z748 u47 47),(R (R Z7376 u37 37) u61 61),(R Z748 u47 47),(R Z748 u47 47)⟩,(R (R Z1869 u104 104) u108 108),Z3446,Z4556⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7553 u55 55),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u111 Z2233 111),Z3716,Z6285⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6870 u55 55),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R (R Z7775 u37 37) u61 61),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2865 u55 55),Z4090⟩,⟨⟨Z544,(R (R Z7151 u37 37) u61 61),Z544,Z544⟩,(R u32 Z1639 32),(R (R Z3182 u54 54) u61 61),Z4358⟩,⟨⟨Z894,(R (R Z7419 u55 55) u83 83),Z894,Z894⟩,(R (R (R Z2001 u37 37) u47 47) u55 55),Z3501,Z4646⟩,⟨⟨(R u32 Z1206 32),(R Z7595 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u111 Z2334 111),Z3828,(R Z6607 u37 37)⟩⟩,⟨⟨⟨Z293,(R Z6969 u83 83),Z293,Z293⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2962,Z4182⟩,⟨⟨Z621,(R Z7312 u37 37),Z621,Z621⟩,Z1727,(R Z3259 u128 128),Z4430⟩,⟨⟨Z992,(R Z7484 u55 55),Z992,Z992⟩,(R u48 Z2039 48),Z3566,Z4730⟩,⟨⟨(R u96 Z1247 96),(R (R (R (R Z7623 u54 54) u55 55) u83 83) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2364 48),Z3868,(R Z6766 u83 83)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7069 u83 83),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1548 96),(R (R Z3023 u51 51) u57 57),Z4226⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z7348 u54 54) u89 89) u118 118),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1818,Z3337,Z4492⟩,⟨⟨(R Z1039 u83 83),(R Z7520 u89 89),(R Z1039 u83 83),(R Z1039 u83 83)⟩,(R Z2159 u10 10),Z3649,Z5163⟩,⟨⟨(R u74 Z1353 74),(R Z7699 u89 89),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u113 Z2510 113),Z3976,(R Z6798 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6835 u55 55) u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1418 32),(R (R (R Z7743 u37 37) u54 54) u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R Z2677 u115 115),Z4056⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z7105 u83 83),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u96 Z1600 96),Z3134,Z4302⟩,⟨⟨Z764,(R (R Z7390 u54 54) u118 118),Z764,Z764⟩,(R (R Z1923 u69 69) u117 117),Z3455,Z4574⟩,⟨⟨Z1148,(R Z7561 u55 55),Z1148,Z1148⟩,(R u48 Z2247 48),Z3737,Z6361⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6879 u55 55),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1457 96),(R (R Z7789 u54 54) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4118⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z7163 u54 54) u55 55) u118 118),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u96 Z1645 96),(R (R (R Z3208 u110 110) u118 118) u128 128),Z4374⟩,⟨⟨Z920,(R Z7442 u89 89),Z920,Z920⟩,Z2016,Z3509,Z4666⟩,⟨⟨(R u32 Z1218 32),(R (R Z7601 u55 55) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2338,Z3832,(R (R Z6726 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z7004 u54 54) u118 118),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1520 32),(R (R Z7817 u37 37) u61 61),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2984,Z4194⟩,⟨⟨Z633,(R Z7323 u83 83),Z633,Z633⟩,Z1749,(R u48 (R u32 Z3284 32) 48),Z4446⟩,⟨⟨Z1008,(R Z7492 u83 83),Z1008,Z1008⟩,(R u48 Z2047 48),Z3614,Z4740⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7628 u55 55) u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 (R u111 Z2431 111) 112),Z3876,Z6773⟩⟩,⟨⟨⟨Z374,(R Z7087 u37 37),Z374,Z374⟩,(R u96 Z1558 96),(R Z3046 u115 115),Z4238⟩,⟨⟨(R Z694 u10 10),Z7353,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1826,Z3394,Z4506⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),(R (R Z7534 u54 54) u118 118),(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,(R u74 Z2172 74),Z3675,Z5248⟩,⟨⟨Z1368,(R (R Z7704 u61 61) u89 89),Z1368,Z1368⟩,(R u113 Z2551 113),Z3986,Z6804⟩⟩⟩,⟨⟨⟨⟨Z141,Z6841,Z141,Z141⟩,⟨(R u32 Z1425 32),(R (R Z7754 u54 54) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2833,Z4066⟩,⟨⟨Z518,(R Z7129 u37 37),Z518,Z518⟩,(R u96 Z1604 96),(R Z3152 u117 117),Z4318⟩,⟨⟨(R u111 Z768 111),(R (R Z7394 u55 55) u61 61),(R u111 Z768 111),(R u111 Z768 111)⟩,(R Z1950 u54 54),Z3463,Z4594⟩,⟨⟨Z1184,(R (R (R Z7580 u37 37) u83 83) u89 89),Z1184,Z1184⟩,(R u48 Z2254 48),Z3760,(R Z6441 u83 83)⟩⟩,⟨⟨⟨Z247,(R Z6897 u55 55),Z247,Z247⟩,⟨Z1472,(R (R Z7799 u37 37) u55 55),Z1472,Z1472⟩,(R u113 Z2924 113),Z4134⟩,⟨⟨(R Z588 u10 10),Z7170,(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z3236 u47 47) u55 55),Z4390⟩,⟨⟨(R Z933 u66 66),Z7459,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u111 Z2020 111),Z3515,Z4682⟩,⟨⟨(R u96 Z1232 96),(R (R Z7606 u37 37) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2350 48),Z3854,(R Z6735 u83 83)⟩⟩,⟨⟨⟨Z310,(R (R Z7022 u54 54) u118 118),Z310,Z310⟩,⟨(R u32 Z1530 32),(R Z7837 u55 55),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2994,Z4204⟩,⟨⟨(R Z643 u9 9),(R (R (R Z7327 u54 54) u83 83) u118 118),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1765,Z3321,Z4462⟩,⟨⟨Z1028,(R (R Z7497 u55 55) u83 83),Z1028,Z1028⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3618,Z4924⟩,⟨⟨Z1314,(R (R Z7632 u61 61) u83 83),Z1314,Z1314⟩,(R u112 (R u111 Z2435 111) 112),Z3880,(R Z6778 u61 61)⟩⟩,⟨⟨⟨Z380,(R Z7091 u55 55),Z380,Z380⟩,Z1572,Z3052,Z4258⟩,⟨⟨(R u74 Z703 74),(R Z7366 u55 55),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1843,Z3427,Z4526⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z7538 u61 61),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,Z2203,Z3697,Z5800⟩,⟨⟨Z1376,(R (R Z7710 u37 37) u89 89),Z1376,Z1376⟩,Z2628,Z4002,(R Z6809 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z6858 u37 37) u54 54) u118 118),Z161,Z161⟩,⟨(R u96 Z1440 96),(R Z7769 u37 37),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2839 u115 115) u117 117),Z4078⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7140 u54 54) u118 118),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u32 Z1629 32),Z3158,Z4334⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7406 u54 54) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3488,Z4618⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R (R Z7584 u55 55) u83 83) u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R (R Z2318 u47 47) u61 61),Z3793,(R (R Z6549 u54 54) u118 118)⟩⟩,⟨⟨⟨Z267,Z6950,Z267,Z267⟩,⟨(R Z1489 u61 61),(R Z7806 u37 37),(R Z1489 u61 61),(R Z1489 u61 61)⟩,(R u113 Z2936 113),Z4150⟩,⟨⟨Z599,(R Z7306 u61 61),Z599,Z599⟩,(R u113 (R u65 Z1705 65) 113),Z3252,Z4414⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7467 u37 37) u61 61),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R Z2026 u104 104),Z3559,Z4710⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7611 u37 37) u61 61) u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2360 48),Z3860,Z6741⟩⟩,⟨⟨⟨Z334,(R Z7057 u89 89),Z334,Z334⟩,(R u32 Z1534 32),Z3005,Z4214⟩,⟨⟨Z654,(R Z7343 u89 89),Z654,Z654⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3327,Z4478⟩,⟨⟨Z1035,(R Z7513 u89 89),Z1035,Z1035⟩,(R Z2134 u73 73),Z3639,Z4979⟩,⟨⟨(R Z1333 u10 10),(R (R Z7693 u55 55) u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2469 48),Z3884,(R Z6793 u83 83)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z7097 u83 83),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u32 Z1576 32),Z3080,Z4274⟩,⟨⟨Z724,(R Z7371 u37 37),Z724,Z724⟩,Z1860,Z3436,Z4542⟩,⟨⟨(R u21 Z1101 21),(R Z7543 u37 37),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2212 u47 47),Z3704,Z6039⟩,⟨⟨Z1396,(R (R (R (R Z7726 u54 54) u61 61) u89 89) u118 118),Z1396,Z1396⟩,Z2648,Z4018,(R (R Z6814 u55 55) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R Z6830 u89 89),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7736 u54 54) u118 118),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,Z2674,Z4050⟩,⟨⟨(R u74 Z501 74),(R (R (R Z7102 u54 54) u83 83) u118 118),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u32 Z1581 32),(R (R Z3101 u108 108) u128 128),Z4290⟩,⟨⟨(R Z749 u47 47),(R Z7379 u55 55),(R Z749 u47 47),(R Z749 u47 47)⟩,(R (R Z1870 u104 104) u108 108),Z3447,Z4558⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z7555,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u111 Z2234 111),Z3719,Z6293⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6871,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1451 96),(R Z7783 u55 55),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2866 u54 54),Z4098⟩,⟨⟨Z545,(R Z7154 u55 55),Z545,Z545⟩,(R u32 Z1642 32),(R Z3184 u54 54),Z4362⟩,⟨⟨Z897,(R Z7421 u83 83),Z897,Z897⟩,(R (R Z2002 u47 47) u55 55),Z3503,Z4650⟩,⟨⟨(R u32 Z1210 32),(R (R Z7597 u37 37) u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u111 Z2335 111),Z3829,(R (R (R Z6609 u37 37) u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6990 u89 89),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7812 u37 37) u55 55),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2965,Z4186⟩,⟨⟨Z622,(R Z7316 u55 55),Z622,Z622⟩,(R (R Z1735 u33 33) u50 50),(R u48 (R u32 Z3274 32) 48),Z4434⟩,⟨⟨Z993,(R (R Z7485 u55 55) u61 61),Z993,Z993⟩,(R u48 Z2041 48),Z3572,Z4734⟩,⟨⟨Z1255,(R (R (R Z7625 u54 54) u83 83) u118 118),Z1255,Z1255⟩,(R u112 (R u111 Z2428 111) 112),Z3873,(R Z6768 u89 89)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z7080,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1549 96),(R (R Z3025 u51 51) u57 57),Z4228⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7349 u55 55) u89 89),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1820,Z3339,Z4494⟩,⟨⟨(R u21 Z1044 21),Z7525,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z2162 u10 10),Z3651,Z5176⟩,⟨⟨(R Z1355 u89 89),(R (R (R Z7700 u54 54) u89 89) u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u113 Z2519 113),Z3978,Z6800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6837 u89 89),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1419 32),(R (R Z7744 u37 37) u55 55),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R Z2678 u115 115),Z4058⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z7106 u61 61) u83 83),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u96 Z1601 96),Z3135,Z4306⟩,⟨⟨(R u111 Z765 111),(R (R (R Z7391 u54 54) u61 61) u118 118),(R u111 Z765 111),(R u111 Z765 111)⟩,Z1924,Z3456,Z4578⟩,⟨⟨(R u21 Z1149 21),(R Z7562 u55 55),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u48 Z2248 48),Z3756,Z6393⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6882 u61 61),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1458 96),(R (R (R Z7790 u54 54) u61 61) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2891 u104 104) u128 128),Z4122⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7167 u55 55),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u96 Z1648 96),(R (R (R Z3210 u110 110) u118 118) u128 128),Z4378⟩,⟨⟨Z922,(R (R Z7443 u61 61) u89 89),Z922,Z922⟩,(R u111 Z2017 111),Z3510,Z4670⟩,⟨⟨(R u32 Z1219 32),(R Z7602 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2340,Z3842,Z6732⟩⟩,⟨⟨⟨Z300,(R Z7010 u37 37),Z300,Z300⟩,⟨(R u32 Z1521 32),(R (R Z7818 u54 54) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2985,Z4196⟩,⟨⟨Z634,(R (R Z7324 u37 37) u83 83),Z634,Z634⟩,(R Z1761 u66 66),Z3317,Z4450⟩,⟨⟨Z1011,(R (R Z7493 u37 37) u83 83),Z1011,Z1011⟩,(R u48 Z2050 48),Z3615,Z4743⟩,⟨⟨Z1307,(R (R (R Z7629 u55 55) u61 61) u83 83),Z1307,Z1307⟩,(R u112 (R u111 Z2432 111) 112),Z3877,(R Z6775 u55 55)⟩⟩,⟨⟨⟨Z377,Z7088,Z377,Z377⟩,(R u96 Z1559 96),(R Z3047 u115 115),Z4242⟩,⟨⟨Z695,(R Z7354 u37 37),Z695,Z695⟩,Z1828,Z3395,Z4510⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),(R Z7535 u55 55),(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,(R u74 Z2182 74),Z3680,Z5271⟩,⟨⟨Z1369,(R (R Z7705 u37 37) u89 89),Z1369,Z1369⟩,(R u113 Z2552 113),Z3990,(R Z6805 u61 61)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6855 u61 61),Z158,Z158⟩,⟨(R u32 Z1426 32),(R Z7755 u55 55),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R Z2834 u115 115) u117 117),Z4068⟩,⟨⟨Z519,(R Z7133 u55 55),Z519,Z519⟩,(R u96 Z1605 96),(R Z3153 u117 117),Z4322⟩,⟨⟨(R Z771 u80 80),Z7395,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1957,Z3464,Z4598⟩,⟨⟨Z1194,(R (R Z7581 u83 83) u89 89),Z1194,Z1194⟩,(R u48 Z2260 48),Z3761,(R Z6525 u89 89)⟩⟩,⟨⟨⟨Z261,Z6930,Z261,Z261⟩,⟨(R u21 Z1477 21),(R (R (R Z7803 u37 37) u54 54) u118 118),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u113 Z2927 113),Z4138⟩,⟨⟨Z590,(R Z7294 u83 83),Z590,Z590⟩,(R u113 (R u65 Z1695 65) 113),Z3248,Z4398⟩,⟨⟨(R Z934 u66 66),(R Z7460 u61 61),(R Z934 u66 66),(R Z934 u66 66)⟩,(R u111 Z2021 111),Z3524,Z4686⟩,⟨⟨(R u96 Z1235 96),(R (R (R (R Z7607 u37 37) u54 54) u83 83) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2351 48),Z3855,(R Z6737 u89 89)⟩⟩,⟨⟨⟨Z314,(R (R (R Z7027 u54 54) u55 55) u118 118),Z314,Z314⟩,⟨(R u32 Z1531 32),(R Z7838 u55 55),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2996,Z4206⟩,⟨⟨(R Z644 u9 9),(R (R Z7328 u55 55) u83 83),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1770,Z3323,Z4466⟩,⟨⟨Z1030,(R Z7498 u83 83),Z1030,Z1030⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3619,Z4926⟩,⟨⟨Z1316,(R Z7688 u89 89),Z1316,Z1316⟩,(R u112 (R u111 Z2436 111) 112),Z3881,(R Z6780 u83 83)⟩⟩,⟨⟨⟨Z385,Z7092,Z385,Z385⟩,(R u32 Z1573 32),Z3054,Z4262⟩,⟨⟨Z705,Z7367,Z705,Z705⟩,Z1847,Z3432,Z4530⟩,⟨⟨Z1095,(R Z7540 u37 37),Z1095,Z1095⟩,Z2204,Z3699,Z5973⟩,⟨⟨Z1377,(R (R (R Z7713 u54 54) u89 89) u118 118),Z1377,Z1377⟩,Z2645,Z4006,(R (R Z6810 u37 37) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z6859 u37 37) u55 55),Z184,Z184⟩,⟨(R u96 Z1444 96),(R Z7770 u37 37),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2840,Z4080⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z7147 u37 37) u54 54) u118 118),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u32 Z1630 32),(R (R Z3179 u54 54) u61 61),Z4338⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7407 u55 55),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3495,Z4626⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z7585 u83 83) u89 89),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R (R (R Z2319 u37 37) u47 47) u61 61),Z3799,(R Z6601 u37 37)⟩⟩,⟨⟨⟨Z287,(R Z6951 u37 37),Z287,Z287⟩,⟨Z1502,(R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118),Z1502,Z1502⟩,Z2946,Z4154⟩,⟨⟨(R u74 Z605 74),(R Z7307 u83 83),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1712,(R u111 Z3253 111),Z4418⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7472,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2032 48),Z3560,Z4718⟩,⟨⟨(R u96 Z1242 96),(R (R Z7614 u55 55) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2361 48),Z3861,(R Z6744 u55 55)⟩⟩,⟨⟨⟨Z336,(R Z7060 u37 37),Z336,Z336⟩,(R u32 Z1535 32),Z3006,Z4216⟩,⟨⟨Z660,(R Z7344 u89 89),Z660,Z660⟩,(R (R Z1814 u67 67) u115 115),Z3328,Z4482⟩,⟨⟨(R Z1036 u83 83),(R Z7515 u89 89),(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R Z2135 u73 73),Z3641,Z4985⟩,⟨⟨(R u74 Z1347 74),(R Z7695 u89 89),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 (R Z2471 u47 47) 48),Z3885,(R Z6795 u89 89)⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),(R Z7098 u83 83),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u32 Z1577 32),Z3082,Z4276⟩,⟨⟨Z735,(R (R (R Z7372 u37 37) u54 54) u118 118),Z735,Z735⟩,(R (R Z1865 u104 104) u108 108),Z3437,Z4546⟩,⟨⟨Z1133,(R Z7544 u37 37),Z1133,Z1133⟩,(R Z2214 u47 47),Z3706,(R Z6153 u55 55)⟩,⟨⟨Z1405,(R (R Z7728 u55 55) u89 89),Z1405,Z1405⟩,(R (R Z2650 u50 50) u51 51),Z4022,(R Z6815 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R Z6832 u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1413,(R Z7741 u37 37),Z1413,Z1413⟩,(R Z2675 u115 115),Z4052⟩,⟨⟨(R u74 Z504 74),(R (R Z7103 u55 55) u83 83),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u32 Z1582 32),(R (R Z3103 u108 108) u128 128),Z4294⟩,⟨⟨Z761,Z7381,Z761,Z761⟩,(R (R Z1920 u69 69) u117 117),Z3451,Z4562⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z7557 u54 54) u55 55) u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R Z2239 u108 108),Z3721,(R Z6349 u83 83)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6872,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1452 96),(R (R (R Z7787 u54 54) u55 55) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2873,Z4106⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z7156,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u96 Z1643 96),Z3191,Z4366⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7422 u61 61) u83 83),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u111 Z2014 111),Z3505,Z4658⟩,⟨⟨(R u32 Z1212 32),(R Z7598 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u111 Z2336 111),Z3830,(R (R (R Z6611 u37 37) u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6993 u37 37),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7813 u37 37) u55 55),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z2971 u50 50) u57 57),Z4190⟩,⟨⟨Z628,Z7318,Z628,Z628⟩,(R (R Z1736 u33 33) u50 50),(R u48 (R u32 Z3280 32) 48),Z4438⟩,⟨⟨Z999,(R (R Z7490 u83 83) u89 89),Z999,Z999⟩,(R u48 Z2044 48),Z3591,Z4736⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R (R Z7626 u54 54) u61 61) u83 83) u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 (R u111 Z2429 111) 112),Z3874,Z6769⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7081 u61 61),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1556 96),Z3031,Z4230⟩,⟨⟨Z671,(R Z7350 u89 89),Z671,Z671⟩,Z1821,Z3341,Z4498⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),(R Z7527 u55 55),(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,Z2170,Z3654,Z5235⟩,⟨⟨Z1360,(R (R Z7701 u55 55) u89 89),Z1360,Z1360⟩,(R (R (R u113 Z2521 113) u115 115) u117 117),Z3982,(R Z6802 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6839,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1420 32),(R Z7746 u37 37),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2822,Z4062⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z7124 u55 55) u89 89),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u96 Z1602 96),Z3141,Z4310⟩,⟨⟨(R u111 Z766 111),(R Z7392 u55 55),(R u111 Z766 111),(R u111 Z766 111)⟩,Z1937,Z3460,Z4582⟩,⟨⟨(R u21 Z1151 21),(R (R Z7578 u83 83) u89 89),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u48 Z2249 48),Z3758,(R Z6425 u83 83)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6887,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1463,(R Z7791 u55 55),Z1463,Z1463⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4124⟩,⟨⟨Z565,(R Z7168 u55 55),Z565,Z565⟩,(R u96 Z1649 96),Z3211,Z4382⟩,⟨⟨(R Z930 u66 66),Z7451,(R Z930 u66 66),(R Z930 u66 66)⟩,(R u111 Z2018 111),Z3512,Z4674⟩,⟨⟨(R u32 Z1221 32),(R Z7603 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2341,Z3848,Z6733⟩⟩,⟨⟨⟨Z308,(R (R (R Z7011 u37 37) u54 54) u118 118),Z308,Z308⟩,⟨(R u32 Z1522 32),(R Z7828 u55 55),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2988,Z4198⟩,⟨⟨Z638,(R Z7325 u83 83),Z638,Z638⟩,(R Z1762 u66 66),Z3319,Z4454⟩,⟨⟨Z1014,(R Z7495 u83 83),Z1014,Z1014⟩,Z2083,Z3616,Z4922⟩,⟨⟨Z1309,(R Z7630 u83 83),Z1309,Z1309⟩,(R u112 (R u111 Z2433 111) 112),Z3878,Z6776⟩⟩,⟨⟨⟨Z378,Z7089,Z378,Z378⟩,(R u96 Z1560 96),(R Z3049 u115 115),Z4246⟩,⟨⟨(R Z697 u10 10),Z7360,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1834,Z3397,Z4514⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z7536,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,(R (R Z2183 u108 108) u110 110),Z3682,Z5592⟩,⟨⟨Z1374,(R (R (R (R Z7707 u37 37) u54 54) u89 89) u118 118),Z1374,Z1374⟩,(R u113 Z2556 113),Z3994,(R (R Z6807 u83 83) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6856 u37 37),Z159,Z159⟩,⟨(R u32 Z1430 32),(R (R Z7761 u54 54) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R (R Z2835 u115 115) u117 117),Z4070⟩,⟨⟨Z522,Z7135,Z522,Z522⟩,(R u96 Z1606 96),(R Z3156 u117 117),Z4326⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7397 u61 61),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3465,Z4606⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7582 u83 83) u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u48 Z2261 48),Z3762,(R Z6537 u37 37)⟩⟩,⟨⟨⟨Z262,Z6944,Z262,Z262⟩,⟨Z1478,(R (R Z7804 u37 37) u55 55),Z1478,Z1478⟩,(R u113 Z2930 113),Z4142⟩,⟨⟨(R Z591 u10 10),(R Z7296 u89 89),(R Z591 u10 10),(R Z591 u10 10)⟩,(R u113 (R u65 Z1701 65) 113),(R u111 Z3249 111),Z4406⟩,⟨⟨Z941,(R Z7462 u37 37),Z941,Z941⟩,Z2022,Z3553,Z4690⟩,⟨⟨(R u96 Z1236 96),(R (R Z7609 u37 37) u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2352 48),Z3856,Z6739⟩⟩,⟨⟨⟨Z320,(R (R (R Z7030 u54 54) u61 61) u118 118),Z320,Z320⟩,⟨(R u32 Z1532 32),(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2997,Z4210⟩,⟨⟨Z647,(R Z7329 u83 83),Z647,Z647⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3325,Z4470⟩,⟨⟨Z1031,(R Z7499 u83 83),Z1031,Z1031⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3620,Z4929⟩,⟨⟨(R Z1328 u10 10),(R Z7690 u89 89),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u112 (R u111 Z2437 111) 112),Z3882,(R Z6782 u89 89)⟩⟩,⟨⟨⟨Z391,Z7093,Z391,Z391⟩,(R u32 Z1574 32),Z3075,Z4266⟩,⟨⟨(R u74 Z714 74),Z7368,(R u74 Z714 74),(R u74 Z714 74)⟩,Z1848,Z3433,Z4534⟩,⟨⟨(R u21 Z1096 21),(R (R (R Z7541 u37 37) u54 54) u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2205,Z3701,(R Z5977 u83 83)⟩,⟨⟨Z1380,(R Z7716 u89 89),Z1380,Z1380⟩,Z2646,Z4010,(R Z6811 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z6861 u37 37),Z185,Z185⟩,⟨(R u96 Z1445 96),(R (R (R Z7771 u37 37) u54 54) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2862 u54 54) u55 55),Z4082⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7148 u37 37) u55 55),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u32 Z1631 32),(R (R Z3180 u54 54) u61 61),Z4346⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7409,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1977,Z3498,Z4634⟩,⟨⟨Z1201,(R (R Z7586 u83 83) u89 89),Z1201,Z1201⟩,(R u111 Z2332 111),Z3823,(R Z6603 u37 37)⟩⟩,⟨⟨⟨Z288,(R (R Z6954 u54 54) u118 118),Z288,Z288⟩,⟨Z1508,(R (R (R Z7809 u37 37) u54 54) u118 118),Z1508,Z1508⟩,Z2958,Z4158⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7309 u89 89),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1723,(R u111 Z3254 111),Z4422⟩,⟨⟨Z989,(R Z7473 u61 61),Z989,Z989⟩,(R u48 Z2035 48),Z3561,Z4722⟩,⟨⟨(R u96 Z1244 96),(R Z7616 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2362 48),Z3863,Z6745⟩⟩,⟨⟨⟨Z346,(R Z7064 u55 55),Z346,Z346⟩,(R u96 Z1546 96),Z3009,Z4218⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7345 u37 37) u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R Z1815 u67 67) u115 115),Z3333,Z4486⟩,⟨⟨(R Z1037 u83 83),(R Z7516 u89 89),(R Z1037 u83 83),(R Z1037 u83 83)⟩,Z2136,Z3644,Z4996⟩,⟨⟨(R u74 Z1349 74),(R (R Z7696 u61 61) u89 89),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u113 Z2508 113),Z3886,Z6796⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z7099 u37 37) u83 83),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u32 Z1578 32),Z3087,Z4278⟩,⟨⟨(R Z746 u47 47),(R Z7374 u37 37),(R Z746 u47 47),(R Z746 u47 47)⟩,(R (R Z1866 u104 104) u108 108),Z3439,Z4550⟩,⟨⟨Z1138,(R (R Z7545 u37 37) u61 61),Z1138,Z1138⟩,(R u111 Z2227 111),Z3707,(R Z6155 u55 55)⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7730 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R (R Z2652 u50 50) u51 51),Z4026,(R Z6816 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z6833 u89 89),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1414 32),(R Z7742 u37 37),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2676 u115 115),Z4054⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z7104 u83 83),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u96 Z1599 96),(R (R Z3104 u108 108) u128 128),Z4298⟩,⟨⟨(R u111 Z763 111),(R Z7382 u61 61),(R u111 Z763 111),(R u111 Z763 111)⟩,(R (R Z1922 u69 69) u117 117),Z3452,Z4566⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R (R (R Z7560 u54 54) u61 61) u118 118),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u48 Z2243 48),Z3735,(R Z6357 u89 89)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6878 u55 55),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z7788 u54 54) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R (R Z2887 u104 104) u118 118) u128 128),Z4114⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z7159 u55 55),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u96 Z1644 96),(R (R Z3206 u118 118) u128 128),Z4370⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z7441 u89 89),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2015,Z3506,Z4662⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7600 u54 54) u83 83) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u111 Z2337 111),Z3831,(R Z6718 u83 83)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6997 u55 55),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1519,(R Z7815 u37 37),Z1519,Z1519⟩,Z2983,Z4192⟩,⟨⟨Z632,(R (R Z7321 u83 83) u89 89),Z632,Z632⟩,(R (R Z1737 u33 33) u50 50),(R u48 (R u32 Z3283 32) 48),Z4442⟩,⟨⟨Z1005,(R Z7491 u83 83),Z1005,Z1005⟩,(R u48 Z2045 48),Z3613,Z4737⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7627 u55 55) u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 (R u111 Z2430 111) 112),Z3875,Z6770⟩⟩,⟨⟨⟨Z353,(R Z7082 u83 83),Z353,Z353⟩,(R u96 Z1557 96),Z3032,Z4234⟩,⟨⟨(R Z692 u10 10),(R Z7351 u89 89),(R Z692 u10 10),(R Z692 u10 10)⟩,Z1822,Z3385,Z4502⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z7533,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,(R u74 Z2171 74),Z3660,Z5241⟩,⟨⟨Z1362,(R Z7703 u89 89),Z1362,Z1362⟩,(R u113 Z2550 113),Z3984,Z6803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6840 u37 37),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1424 32),(R (R Z7749 u54 54) u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2823,Z4064⟩,⟨⟨Z512,(R Z7126 u89 89),Z512,Z512⟩,(R u96 Z1603 96),Z3147,Z4314⟩,⟨⟨Z767,(R Z7393 u55 55),Z767,Z767⟩,(R (R Z1948 u37 37) u54 54),Z3462,Z4586⟩,⟨⟨(R u21 Z1160 21),(R (R Z7579 u83 83) u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2253 48),Z3759,(R (R Z6433 u55 55) u83 83)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z6896 u54 54) u118 118),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1466,(R (R (R Z7798 u37 37) u54 54) u118 118),Z1466,Z1466⟩,(R u113 Z2921 113),Z4130⟩,⟨⟨(R Z586 u10 10),(R (R Z7169 u55 55) u61 61),(R Z586 u10 10),(R Z586 u10 10)⟩,(R u96 Z1652 96),(R (R (R Z3235 u47 47) u55 55) u61 61),Z4386⟩,⟨⟨(R Z932 u66 66),(R Z7452 u61 61),(R Z932 u66 66),(R Z932 u66 66)⟩,Z2019,Z3514,Z4678⟩,⟨⟨(R u96 Z1229 96),(R (R Z7604 u61 61) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2349 48),Z3852,Z6734⟩⟩,⟨⟨⟨Z309,(R Z7014 u37 37),Z309,Z309⟩,⟨(R u32 Z1523 32),(R (R Z7835 u54 54) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2993,Z4202⟩,⟨⟨(R Z639 u9 9),(R Z7326 u83 83),(R Z639 u9 9),(R Z639 u9 9)⟩,(R Z1763 u66 66),Z3320,Z4458⟩,⟨⟨Z1015,(R (R (R Z7496 u54 54) u83 83) u118 118),Z1015,Z1015⟩,Z2084,Z3617,Z4923⟩,⟨⟨Z1312,(R (R Z7631 u61 61) u83 83),Z1312,Z1312⟩,(R u112 (R u111 Z2434 111) 112),Z3879,Z6777⟩⟩,⟨⟨⟨Z379,(R (R Z7090 u54 54) u118 118),Z379,Z379⟩,(R u96 Z1561 96),(R Z3051 u115 115),Z4250⟩,⟨⟨(R u74 Z702 74),Z7364,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1840,Z3424,Z4522⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z7537,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,Z2189,Z3684,Z5666⟩,⟨⟨Z1375,(R (R (R Z7708 u37 37) u55 55) u89 89),Z1375,Z1375⟩,(R u113 Z2557 113),Z3998,(R Z6808 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6857 u37 37),Z160,Z160⟩,⟨(R u32 Z1432 32),(R Z7763 u55 55),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R Z2836 u115 115) u117 117),Z4074⟩,⟨⟨Z531,Z7138,Z531,Z531⟩,(R u96 Z1607 96),(R Z3157 u117 117),Z4330⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7400 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z1972 u104 104) u110 110),Z3467,Z4614⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2295,Z3763,(R Z6539 u37 37)⟩⟩,⟨⟨⟨Z263,(R Z6946 u83 83),Z263,Z263⟩,⟨(R u21 Z1483 21),(R Z7805 u37 37),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u113 Z2933 113),Z4146⟩,⟨⟨(R u74 Z593 74),Z7305,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u113 (R u65 Z1704 65) 113),(R u111 Z3251 111),Z4410⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7463 u37 37) u54 54) u118 118),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u111 Z2023 111),Z3555,Z4706⟩,⟨⟨(R u96 Z1238 96),(R (R Z7610 u37 37) u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2359 48),Z3857,(R Z6740 u37 37)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z7055 u83 83),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1533 32),(R Z7852 u61 61),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2999,Z4212⟩,⟨⟨Z648,(R Z7330 u83 83),Z648,Z648⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3326,Z4474⟩,⟨⟨Z1034,(R (R Z7500 u61 61) u83 83),Z1034,Z1034⟩,(R Z2133 u73 73),Z3632,Z4971⟩,⟨⟨(R Z1330 u10 10),(R Z7691 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u111 Z2453 111),Z3883,Z6787⟩⟩,⟨⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z7096 u83 83) u89 89),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u32 Z1575 32),Z3077,Z4270⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z7370 u37 37),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,Z1854,Z3434,Z4538⟩,⟨⟨(R u21 Z1100 21),(R (R Z7542 u37 37) u55 55),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2209,Z3703,Z6005⟩,⟨⟨Z1385,(R (R Z7719 u55 55) u89 89),Z1385,Z1385⟩,Z2647,Z4014,(R Z6812 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z6862 u37 37) u61 61),Z187,Z187⟩,⟨(R u96 Z1446 96),(R (R Z7772 u37 37) u55 55),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2864 u54 54) u55 55),Z4086⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7150 u37 37),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u32 Z1636 32),(R Z3181 u61 61),Z4354⟩,⟨⟨Z883,(R (R Z7412 u83 83) u89 89),Z883,Z883⟩,Z1984,Z3500,Z4642⟩,⟨⟨(R u32 Z1203 32),(R (R Z7593 u55 55) u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u111 Z2333 111),Z3826,(R Z6605 u37 37)⟩⟩,⟨⟨⟨Z289,(R (R (R Z6966 u54 54) u83 83) u118 118),Z289,Z289⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z7810 u37 37) u54 54) u118 118),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2959,Z4166⟩,⟨⟨Z618,Z7311,Z618,Z618⟩,Z1725,(R u111 Z3256 111),Z4426⟩,⟨⟨Z990,(R (R (R Z7482 u54 54) u61 61) u118 118),Z990,Z990⟩,(R u48 Z2038 48),Z3564,Z4726⟩,⟨⟨(R u96 Z1245 96),(R (R Z7619 u55 55) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2363 48),Z3866,Z6765⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7066,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1547 96),Z3018,Z4222⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7346 u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R Z1817 u67 67) u115 115),Z3335,Z4490⟩,⟨⟨(R Z1038 u83 83),(R (R Z7518 u55 55) u89 89),(R Z1038 u83 83),(R Z1038 u83 83)⟩,Z2144,Z3647,Z5158⟩,⟨⟨(R u74 Z1350 74),(R Z7698 u89 89),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u113 Z2509 113),Z3974,Z6797⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z7100 u83 83),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u32 Z1579 32),Z3093,Z4282⟩,⟨⟨(R Z747 u47 47),(R Z7375 u37 37),(R Z747 u47 47),(R Z747 u47 47)⟩,(R Z1867 u104 104),Z3445,Z4554⟩,⟨⟨(R Z1142 u85 85),Z7550,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u111 Z2232 111),Z3708,Z6237⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7732 u61 61) u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,Z2671,Z4034,(R (R Z6817 u61 61) u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19664 ok19664)
