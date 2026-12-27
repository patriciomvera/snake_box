import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s35227 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3227987) (lf 2113546) (lf 2113546)) (node (lf 57728185999399) (lf 7895990176750040891422) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 1157532865501102088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792478765) (lf 8559982881516640485388) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887797112474236461066) (lf 3473791) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879702701) (lf 8855274917277769089064) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 1157533965952270358) (lf 5436465169) (lf 5436465169)) (node (lf 9372063017957968363702) (lf 1125990074983677966) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118207768879251) (lf 8043735258429244735504) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124059) (lf 9372080992216517935150) (lf 4094124059) (lf 4094124059)) (node (lf 14564368585) (lf 1125991177113255974) (lf 14564368585) (lf 14564368585)) (node (lf 1056881) (lf 9224281846451064619030) (lf 1056881) (lf 1056881))) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105533) (lf 9371909869724328706120) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 5682272789415183171592) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 1107975676206350372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 7379535385880762466334) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063703115) (lf 1157509776025010188) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15503843503) (lf 9076545758776975998988) (lf 15503843503) (lf 15503843503))) (node (node (lf 25839664226315) (lf 963877534855512118) (lf 25839664226315) (lf 25839664226315)) (node (lf 499765) (lf 8855401018067335692328) (lf 499765) (lf 499765)) (node (lf 185823505596500) (lf 882794047985975322) (lf 185823505596500) (lf 185823505596500)) (node (lf 2056315) (lf 108858899480590) (lf 2056315) (lf 2056315))) (node (node (lf 3825410071) (lf 7379409281792660979736) (lf 3825410071) (lf 3825410071)) (node (lf 4094124061) (lf 9371846809433940754486) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 909835985037639750) (lf 67626072629275) (lf 67626072629275)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619609754) (lf 8043564128240474112028) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 178126521466949) (lf 9372026965513663807564) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105565) (lf 7231862342004387381256) (lf 2105565) (lf 2105565)) (node (lf 3506479) (lf 9224281855247157641254) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110512261111943) (lf 3441009) (lf 110512261111943) (lf 110512261111943)) (node (lf 1523886) (lf 8855364983772758523934) (lf 1523886) (lf 1523886)) (node (lf 59929625469003) (lf 1107974028415385612) (lf 59929625469003) (lf 59929625469003)) (node (lf 2056435) (lf 9224281840953506480140) (lf 2056435) (lf 2056435))) (node (node (lf 44531361898509) (lf 7379400270195359711248) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 9371846803936382615596) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401623) (lf 1107970179386490906) (lf 5973401623) (lf 5973401623)) (node (lf 140204578660539) (lf 7305604289999667413014) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738740763) (lf 6715425574329711493144) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 9298276005921082507318) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 1107996567665557578) (lf 8389369947) (lf 8389369947)) (node (lf 3244303) (lf 8560199061995336056858) (lf 3244303) (lf 3244303))) (node (node (lf 99517413531813) (lf 8855274910680699322396) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 9298276023513268551766) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 9224263824355973709832) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 9076843027138708570180) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 11879702695) (lf 7527046293573482151976) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989720716) (lf 127554154201102) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69827109511255) (lf 738675003700232206) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704687645) (lf 7527046280379342618640) (lf 5704687645) (lf 5704687645)) (node (lf 3825639449) (lf 7896026214343152943150) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 141298250907684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243728991) (lf 747680008763654166) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 981871590655615122) (lf 9150548914451132366872) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325175) (lf 9371909862027747311674) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 630578715562180616) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 7305793448880598712356) (lf 3473689) (lf 3473689))) (node (node (lf 127005875314855) (lf 9150566931048665137180) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745221) (lf 141300800765985) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608430249) (lf 1044912086343335948) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424585) (lf 9076843030437243453514) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 6715425577628246376478) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 1157536164036034568) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 7231862344203410636812) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95117487743109) (lf 878288799225069596) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686313) (lf 7896107275837910876200) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 1157552657650221078) (lf 7583965257) (lf 7583965257)) (node (lf 9372058511608756486326) (lf 1044926379994693646) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782161559) (lf 9372080975723843518480) (lf 118209782161559) (lf 118209782161559)) (node (lf 8254906427) (lf 7822320306140008218676) (lf 8254906427) (lf 8254906427)) (node (lf 16711884953) (lf 1157536168062566468) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 1107967979624955926) (lf 2105585) (lf 2105585))) (node (node (lf 34636696838159) (lf 8855148809891132719132) (lf 34636696838159) (lf 34636696838159)) (node (lf 1450145) (lf 9298239987019668127816) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 675614718144200712) (lf 778329) (lf 778329)) (node (lf 3162407) (lf 7453367402570055188518) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 8043618172535514284062) (lf 128105521160329) (lf 128105521160329)) (node (lf 12175328519692063694858) (lf 1157516373094875148) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131956832059566) (lf 8560172032700990390284) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 43433863553039) (lf 981894683016511560) (lf 43433863553039) (lf 43433863553039)) (node (lf 103366442524836) (lf 9150566937645734903848) (lf 103366442524836) (lf 103366442524836)) (node (lf 1744981) (lf 909811792090505242) (lf 1744981) (lf 1744981)) (node (lf 68727732002907) (lf 111057922768910) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 972865490711134344) (lf 7895918115857467949080) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094009373) (lf 7896134305132256542774) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 108862456561734) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 9224119719063502241818) (lf 3514795) (lf 3514795))) (node (node (lf 270365) (lf 6863008536317934354460) (lf 270365) (lf 270365)) (node (lf 117111747289221) (lf 9150666037728258162766) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777825) (lf 9076536749378697986056) (lf 1777825) (lf 1777825)) (node (lf 3309875) (lf 1107976775717978150) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110511187370117) (lf 3539313) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865974057410572) (lf 9150548917749667250206) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551661581) (lf 141297310679054) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980533429) (lf 1107962482066817036) (lf 16980533429) (lf 16980533429))) (node (node (lf 82209907429036952849072140) (lf 6715326490739862650896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322647) (lf 9298077842039919706156) (lf 135802505322647) (lf 135802505322647)) (node (lf 7986667591) (lf 747687708901818404) (lf 7986667591) (lf 7986667591)) (node (lf 1135045111048782010) (lf 6125057705276382412822) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10404369013426366930954) (lf 8043600154838469885976) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341883) (lf 8855337977568157040698) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1126010966175072330) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 9076843004048964386842) (lf 3490065) (lf 3490065))) (node (node (lf 98967590600869) (lf 7527172387765978988572) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393151111) (lf 9298239996915272777818) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 9224281838754483224584) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 9224480030123436720196) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033287691) (lf 3309947) (lf 5033287691) (lf 5033287691)) (node (lf 1433767) (lf 9297942731852075089960) (lf 1433767) (lf 1433767)) (node (lf 52232104534087) (lf 135250735710222) (lf 52232104534087) (lf 52232104534087)) (node (lf 1684412239320891446) (lf 909811792090447886) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 151738242203676) (lf 7379508356586416799760) (lf 151738242203676) (lf 151738242203676)) (node (lf 8120639513) (lf 9371783754641110941742) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 882796797234806822) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 7453367393773962166294) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1286173) (lf 9371927857734559154200) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 9371927876426256826426) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 7453115184498247565320) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 9076680879959936892964) (lf 3277083) (lf 3277083))) (node (node (lf 819750800968704134) (lf 9372026939125384740892) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485861384) (lf 725156514947497992) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 6051207673089068548108) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162443) (lf 9224480033421971603530) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 8043591150937750011934) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829174317131) (lf 141296371859464) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429734148749316948012) (lf 738667311950757900) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 112711552966797) (lf 981891931620196380) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873589) (lf 8855355982071061905448) (lf 3959873589) (lf 3959873589)) (node (lf 14027448521) (lf 1107974029086474262) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070710259286072) (lf 891820483057057806) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 118209782210711) (lf 7526974227183351070744) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107355) (lf 9372080995515052818484) (lf 12685107355) (lf 12685107355)) (node (lf 67626206978075) (lf 141300398391364) (lf 67626206978075) (lf 67626206978075)) (node (lf 3219847) (lf 7305649328194964455450) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614550798358) (lf 6641584557038233780252) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 9372081006510169096264) (lf 1614019) (lf 1614019)) (node (lf 106390194915959185433296928) (lf 6125012661583527231496) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309863) (lf 7453376409769309945894) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3342697) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 9371783745845017919518) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119860459299010) (lf 909804095509110796) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129722499121) (lf 7453376395475658784780) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43433863667727) (lf 1144052856904466556) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228309031) (lf 9298275998224501112872) (lf 4228309031) (lf 4228309031)) (node (lf 761941) (lf 1044919782924886042) (lf 761941) (lf 761941)) (node (lf 69827243630651) (lf 1108013059601661966) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1269787) (lf 6641584554839210524696) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 9150548930943806783542) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051466) (lf 1126008769299300422) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211529) (lf 882790196608270362) (lf 3211529) (lf 3211529))) (node (node (lf 1319069) (lf 8043600157037493141532) (lf 1319069) (lf 1319069)) (node (lf 954873085387358340) (lf 9372026969911710318676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2900074) (lf 7453232278088559411208) (lf 2900074) (lf 2900074)) (node (lf 3359035) (lf 891820485607211076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110512261177481) (lf 3342711) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686285) (lf 9150566932148176764958) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 141298384551950) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711852213) (lf 738672804676943886) (lf 16711852213) (lf 16711852213))) (node (node (lf 936845490254913676) (lf 7895918111459421437968) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1107989974287310998) (lf 8855419034664868462636) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426780905495) (lf 1157533966891794468) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732019261) (lf 8560027923010472411158) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 102814874558611) (lf 7896107267041817853976) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 9371864826031473524794) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 1157560359734657128) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 9224480007033692536858) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 9371864809538799108124) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9372081016405773746266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 1125974681821478920) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 9224281872839343685702) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42332338626571) (lf 3416479) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288719401) (lf 7379517376979811090472) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720590862) (lf 141304022384654) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140204444672215) (lf 1125984577425457166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447000599) (lf 9371765723749927010320) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 9371864819434403758126) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 909818394999078950) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889919) (lf 9224254824853300346902) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 85837127663781805736280076) (lf 9298275989428408090648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466993) (lf 9372080998813587701818) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 738665108095483912) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 9076689887159191650340) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981531652230) (lf 6715371534432717832222) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 725162012505718792) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621220008) (lf 7453160222693544607756) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3293515)))) (node (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 8043600158137004769310) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829979639883) (lf 88520081391628) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114734767) (lf 7305658327697637818380) (lf 17114734767) (lf 17114734767))) (node (node (lf 918828892453732493) (lf 927848736225869854) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 20535787574) (lf 7896134297435675148328) (lf 20535787574) (lf 20535787574)) (node (lf 14027432081) (lf 1157562553255018518) (lf 14027432081) (lf 14027432081)) (node (lf 16712130745) (lf 1107993268392067086) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026202252887867526) (lf 6198817661073102192664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845856923) (lf 9297996782744185028662) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 1126007669787672644) (lf 67626341195803) (lf 67626341195803)) (node (lf 3285391) (lf 9076536759274302636058) (lf 3285391) (lf 3285391))) (node (node (lf 122608365592727) (lf 8043555121041219354652) (lf 122608365592727) (lf 122608365592727)) (node (lf 46734412161093) (lf 9150566957436944203852) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 8559982879317617229832) (lf 2105567) (lf 2105567)) (node (lf 3391789) (lf 9224263840848648126502) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188989886728896521) (lf 3309933) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12483674284) (lf 7822338308443889827870) (lf 12483674284) (lf 12483674284)) (node (lf 59928820162635) (lf 1044923633632083980) (lf 59928820162635) (lf 59928820162635)) (node (lf 111225898279994892218925104) (lf 9224263826554996965388) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9961593105864873598986) (lf 7895891089861657165840) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7986405399) (lf 9371765739143089799212) (lf 7986405399) (lf 7986405399)) (node (lf 14832804037) (lf 88521021685786) (lf 14832804037) (lf 14832804037)) (node (lf 13946297033705294348346) (lf 1126035154961088526) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 50029725442059) (lf 7527046284777389129752) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058205) (lf 9371927874227233570870) (lf 12685058205) (lf 12685058205)) (node (lf 1126020867820175514) (lf 111059332333642) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3244301) (lf 8560181047596826542106) (lf 3244301) (lf 3244301))) (node (node (lf 1315079681447624741) (lf 7600896313666168111132) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 9371927891819419615318) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16242229442) (lf 9224119709167897591816) (lf 16242229442) (lf 16242229442)) (node (lf 3375425) (lf 909834884116725828) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 846773498580074636) (lf 9372026940224896368670) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 141300532297742) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355683926196) (lf 909809593067159566) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 10335994003) (lf 9371657637358869921808) (lf 10335994003) (lf 10335994003)) (node (lf 1515577) (lf 9372062976718496792620) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101254) (lf 1157536165915082788) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16980599005) (lf 7231871356900223533078) (lf 16980599005) (lf 16980599005))) (node (node (lf 120407194820755) (lf 9371864807339775852568) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 9371873833230728282170) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 137449758998636) (lf 16980353237) (lf 16980353237)) (node (lf 3293463) (lf 8560036937906308562980) (lf 3293463) (lf 3293463))) (node (node (lf 161631833489447) (lf 9371900838335818137628) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259987013) (lf 9372081032898448162936) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361844068098088) (lf 747674506507698188) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260743) (lf 1107994367904022598) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 9371765736944066543656) (lf 7583703085) (lf 7583703085)) (node (lf 13893198023) (lf 747686058896179222) (lf 13893198023) (lf 13893198023)) (node (lf 135805995245751) (lf 909817289648668686) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1252047979033067543) (lf 9150485859658302554128) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416524441) (lf 9371909855430677545006) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 91270270517286) (lf 14564384981) (lf 14564384981)) (node (lf 2105473) (lf 9224263832052555104278) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939724) (lf 6641539521041959993372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 9150512912042392404040) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 1044909887320080392) (lf 17114587355) (lf 17114587355)) (node (lf 3490079) (lf 9076707901557701165092) (lf 3490079) (lf 3490079))) (node (node (lf 22542605918217) (lf 8043537107742221467678) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 747686057956655112) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630370142566047818) (lf 6125012663782550487052) (lf 1630370142566047818) (lf 1630370142566047818)) (lf 3490125))))) (node (node (node (node (node (lf 1106053) (lf 3277139) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 8043564129339985739806) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 891801246032773128) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 59930564993069) (lf 693631315676971020) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9887797121270329483274) (lf 3506559) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702697) (lf 9150422822457658785832) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 909815645481811990) (lf 5436448841) (lf 5436448841)) (node (lf 9372063017957968232630) (lf 882796790993436686) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100615985504407) (lf 9371909838938003128336) (lf 100615985504407) (lf 100615985504407)) (node (lf 8254890043) (lf 7896026217641687826484) (lf 8254890043) (lf 8254890043)) (node (lf 16711885013) (lf 1157562554328760358) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 1044917584170647574) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870927) (lf 7822131141761518780444) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 8855419050058031251528) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 6051207670890045292552) (lf 17114587343) (lf 17114587343)) (node (lf 3260709) (lf 1125990074984267812) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 7600896314765679738910) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175256455500821782538) (lf 738678858970333196) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17114456239) (lf 9224119711366920847372) (lf 17114456239) (lf 17114456239))) (node (node (lf 43431850270731) (lf 1144021519950659638) (lf 43431850270731) (lf 43431850270731)) (node (lf 434213) (lf 9150548923247225389096) (lf 434213) (lf 434213)) (node (lf 22683500628) (lf 1157532866709061658) (lf 22683500628) (lf 22683500628)) (node (lf 69827377979499) (lf 1107994367903711246) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 5972893719) (lf 7526983234382605828120) (lf 5972893719) (lf 5972893719)) (node (lf 8389107771) (lf 7896125297933001785398) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 1157536168196784198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 8560036932408750424090) (lf 3416479) (lf 3416479))) (node (node (lf 999903581619609750) (lf 6862999529118679597084) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117111747322053) (lf 9298276018015710412876) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 7305649318299359805448) (lf 1810593) (lf 1810593)) (node (lf 3162419) (lf 1044926380263669798) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 9298086841542593069086) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 1125988426924900364) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846348531) (lf 1044912086612508684) (lf 16846348531) (lf 16846348531))) (node (node (lf 26939175854089) (lf 7526974222785304559632) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669463) (lf 8043699245025388494892) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054855) (lf 1157560354500165658) (lf 6376054855) (lf 6376054855)) (node (lf 1144052860663513306) (lf 7453178242589612261398) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 50031738707979) (lf 7379508360984463310872) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 9372062982216054931510) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 1157560357721391178) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 909811794372542490) (lf 3408145) (lf 3408145))) (node (node (lf 95119098552453) (lf 9150422815860589019164) (lf 95119098552453) (lf 95119098552453)) (node (lf 113812943986823) (lf 9372062999808240975958) (lf 113812943986823) (lf 113812943986823)) (node (lf 2023655) (lf 8560199052099731406856) (lf 2023655) (lf 2023655)) (node (lf 3522881) (lf 9224416979728653418564) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1812045835) (lf 3219847) (lf 1812045835) (lf 1812045835)) (node (lf 1450159) (lf 8855211866882985787432) (lf 1450159) (lf 1450159)) (node (lf 1695823) (lf 141302814277646) (lf 1695823) (lf 1695823)) (node (lf 69827109511223) (lf 747682203089190926) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 151736094523416) (lf 9371720687753653223440) (lf 151736094523416) (lf 151736094523416)) (node (lf 8120639541) (lf 9150404811357684154414) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553853078) (lf 1157560355171254308) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69827243728959) (lf 9076545764274534137878) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 981886983952629915) (lf 9371909843336049639448) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 8855419042361449857082) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 5534653800828964536328) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 7453367401470543560740) (lf 3490073) (lf 3490073))) (node (node (lf 127004935774343) (lf 9298140883638609985564) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 141303753916449) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 76973061816332) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457353) (lf 9224416983027188301898) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 6862999530218191224862) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443753096) (lf 1044923633363648520) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 7305649320498383061004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479126669) (lf 878304192388087836) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 8043681228427855724584) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 88520753250326) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 91266713174030) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488019) (lf 5829873772398985314328) (lf 100615985488019) (lf 100615985488019)) (node (lf 67624193450011) (lf 9371864822732938641460) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 1044942876494856260) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 1125982378402873366) (lf 3162371) (lf 3162371))) (node (node (lf 52228882882575) (lf 9150296715071022415900) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105521) (lf 9372026963314640552008) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 9076473698983914684424) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 882796793678037030) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 8855274911780210950174) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 882794047046451212) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654084542638) (lf 882782500026875916) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 25840603750411) (lf 981896882039767116) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 9371927866530652176424) (lf 1499191) (lf 1499191)) (node (lf 5973385285) (lf 909815645750247450) (lf 5973385285) (lf 5973385285)) (node (lf 68727732002875) (lf 1107996566926999566) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 972878685320454294) (lf 8043492068447412797464) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107757) (lf 9371900852629469298742) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 141300532609094) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 7305793443383040573466) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 7379517370382741323804) (lf 270361) (lf 270361)) (node (lf 954875284611965122) (lf 9372026966613175435342) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105553) (lf 9224110701968642834440) (lf 2105553) (lf 2105553)) (node (lf 3326259) (lf 1125991174495895590) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261111941) (lf 3211639) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865973856010252) (lf 9298122870339612098590) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344237589254090412032012) (lf 88521021014030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16309199029) (lf 1125976880844734476) (lf 16309199029) (lf 16309199029))) (node (node (lf 82209907429036952849072136) (lf 6862900443329807499280) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968320663) (lf 9371864818334892130348) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839052823) (lf 882795691481792545) (lf 5839052823) (lf 5839052823)) (node (lf 1144052310303523002) (lf 7231862349700968775702) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10404369013426501148682) (lf 9371765728147973521432) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309039) (lf 9150485882748046737466) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1157562556744679498) (lf 6241755165) (lf 6241755165)) (node (lf 3522833) (lf 9224416956638909235226) (lf 3522833) (lf 3522833))) (node (node (lf 94569275629700) (lf 8043681221830785957916) (lf 94569275629700) (lf 94569275629700)) (node (lf 8486466157489772093634) (lf 9372026973210245202010) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 9076842994153359736840) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 8560199086184591867974) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033385995) (lf 3342715) (lf 5033385995) (lf 5033385995)) (node (lf 1564847) (lf 9371729708147047514152) (lf 1564847) (lf 1564847)) (node (lf 43435743043599) (lf 135248588226574) (lf 43435743043599) (lf 43435743043599)) (node (lf 1684415537855774774) (lf 1044919782924828686) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1237015) (lf 7600878292670588829712) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 7896107279136445759534) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1157532867514368038) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577273406) (lf 8560172038198548529174) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1946378253) (lf 9150666008041444212760) (lf 1946378253) (lf 1946378253)) (node (lf 516153) (lf 9150666026733141884986) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 630578721870413832) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 9224254832549881741348) (lf 3293467) (lf 3293467))) (node (node (lf 1035927981531660455) (lf 9372062967922403770396) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614661) (lf 1157502079175065608) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621465800) (lf 6124994649384040972300) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195211) (lf 1108013059601694824) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 8855247890182446678046) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979623499) (lf 1157560353292206088) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788191944845393964) (lf 9076536751577721241612) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 774704907479523460) (lf 878297595452440606) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 168229171806260) (lf 9150503887250951602216) (lf 168229171806260) (lf 168229171806260)) (node (lf 16174948559) (lf 1107967980363235350) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445145505848) (lf 909834881834975246) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6715326495144419672198) (lf 7895909108658213191704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16845873339) (lf 7896044233139708969014) (lf 16845873339) (lf 16845873339)) (node (lf 6376087627) (lf 1107993271278157892) (lf 6376087627) (lf 6376087627)) (node (lf 3227907) (lf 7453223280784909303834) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798350) (lf 6862945485923151052828) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 9371900864724097204300) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 7231817306008113594376) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 8560181054193896308774) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3391851) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 7896107270340352737310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119860593516738) (lf 909815644810723340) (lf 119860593516738) (lf 119860593516738)) (node (lf 13577380161132188991536) (lf 8560181039900245147660) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 9961448981879765196810) (lf 5829855753602429288464) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 7986470967) (lf 9372062974519473537064) (lf 7986470967) (lf 7986470967)) (node (lf 696389) (lf 1044923634571608090) (lf 696389) (lf 696389)) (node (lf 69827243499579) (lf 1126027458379579406) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 32437673631771) (lf 6715371531134182948888) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 9298122883533751631926) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253801626) (lf 1157562556476244038) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 9076680874462378754074) (lf 3293449) (lf 3293449))) (node (node (lf 1319065) (lf 9150404801462079504412) (lf 1319065) (lf 1319065)) (node (lf 954875284410613892) (lf 9372081013107238862932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990887) (lf 8560036922513145774088) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 9076689904751377694788) (lf 3440955) (lf 3440955)))) (node (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992677) (lf 9298140884738121613342) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 107762944606222) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980287669) (lf 747680004065902606) (lf 16980287669) (lf 16980287669))) (node (node (lf 936845490254913672) (lf 8043492064049366286352) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1107986675685179542) (lf 9150566939844758159404) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 103367511432038939215052822) (lf 909817289648668705) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227553852) (lf 738672809508896790) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 120407060603027) (lf 8043681219631762702360) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 1157562558757945448) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 7231871364596804927524) (lf 3326229) (lf 3326229))) (node (node (lf 30239724216359) (lf 8043708243428550230044) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 9298276037806919712880) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 9224479997138087886856) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 1044943972449714246) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42333143932939) (lf 3473789) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288719377) (lf 7896026211044618059816) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 725164212468531222) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204444672183) (lf 747687700647411726) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 8043618164838932889616) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622761) (lf 8043708253324154880046) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1157536166049300518) (lf 8120901705) (lf 8120901705)) (node (lf 17114816703) (lf 7453376400973216923670) (lf 17114816703) (lf 17114816703))) (node (node (lf 121506572230797) (lf 9372062965723380514840) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788214909369626001440) (lf 9150503904843137646664) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 747672307484442632) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 9224263839749136498724) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 6862945487022662680606) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 1157507576733286408) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255283307) (lf 675616917167456268) (lf 8255283307) (lf 8255283307)) (lf 3342667)))) (node (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 9150404802561591132190) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033081278475) (lf 725162012774154252) (lf 50033081278475) (lf 50033081278475)) (node (lf 16174932143) (lf 7453232280287582666764) (lf 16174932143) (lf 16174932143))) (node (node (lf 918828892453707908) (lf 981891931754414110) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 8855364989270316662824) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 738678859909857306) (lf 16174948553) (lf 16174948553)) (node (lf 136905775456441) (lf 1126007667169984526) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7896026205551489900678) (lf 6420178589958019465240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1126004373065261210) (lf 8043681236124437119030) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8255135819) (lf 1157562556342026308) (lf 8255135819) (lf 8255135819)) (node (lf 3293443) (lf 9224110711864247484442) (lf 3293443) (lf 3293443))) (node (node (lf 855771900802187414) (lf 9371720694350722990108) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1459212463857270853) (lf 9298140910026889052236) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 9076491713382424199176) (lf 1826977) (lf 1826977)) (node (lf 3506477) (lf 8560199068592405823526) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188989886728962057) (lf 3342701) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12483674284) (lf 8043699237328807100446) (lf 12483674284) (lf 12483674284)) (node (lf 51132458688581) (lf 1157552656979132428) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175145137) (lf 8560199054298754662412) (lf 16175145137) (lf 16175145137))) (node (node (lf 1187857) (lf 8043465042451602014224) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 7527109346167288709164) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960776315076) (lf 141297579819034) (lf 120960776315076) (lf 120960776315076)) (node (lf 13946306040904549089338) (lf 6051225692985136201750) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 50031738724379) (lf 9371720692151699734552) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 9150666024534118629430) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331803290) (lf 141300801044554) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293453) (lf 891797395863027738) (lf 3293453) (lf 3293453))) (node (node (lf 160531650773029) (lf 7822257242551085383708) (lf 160531650773029) (lf 160531650773029)) (node (lf 179225630408775) (lf 9150666042126304673878) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908967) (lf 882780301003620360) (lf 1908967) (lf 1908967)) (node (lf 3408193) (lf 9076707919149887209540) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7379454317793297612932) (lf 3473785) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 9298275992726942973982) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 111055640731662) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 138554707181748) (lf 1044917583901540366) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 3557007385) (lf 7895963147455695224848) (lf 3557007385) (lf 3557007385)) (node (lf 3825655833) (lf 9372080991117006307372) (lf 3825655833) (lf 3825655833)) (node (lf 999917878962077846) (lf 1044925284308811812) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980598973) (lf 7305658333195195957270) (lf 16980598973) (lf 16980598973))) (node (node (lf 120409073901723) (lf 7896134288639582126104) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 8043735281518988918842) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 141304022384748) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 747687705345048612) (lf 3326231) (lf 3326231))) (node (node (lf 161631833538599) (lf 8043744272225569259548) (lf 161631833538599) (lf 161631833538599)) (node (lf 40136939708425) (lf 10805583886) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551554600) (lf 882782497342078988) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293511) (lf 1126008766681940038) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 7379535391378320605224) (lf 3288670225) (lf 3288670225)) (node (lf 14966972619) (lf 1157516373765963798) (lf 14966972619) (lf 14966972619)) (node (lf 140204310192311) (lf 1044925280483049486) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252047979033116695) (lf 9150503874056812068880) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622825) (lf 9150666020136072118318) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 141298385125414) (lf 14564384969) (lf 14564384969)) (node (lf 1056895) (lf 8560199059796312801302) (lf 1056895) (lf 1056895))) (node (node (lf 990895282853224588) (lf 6862900449926877265948) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105535) (lf 9298086864632337252424) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 74774038560776) (lf 14967070879) (lf 14967070879)) (node (lf 3522847) (lf 9224281854147646013476) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241189) (lf 9371720695450234617886) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 747672313591545864) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 7231817308207136849932) (lf 68727060930667) (lf 68727060930667)) (lf 3359055))))) (node (node (node (node (node (lf 1204357) (lf 3293523) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 8855220868584682405918) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 1157533965012746248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930637) (lf 9076491715581447454732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121271134789642) (lf 3539327) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879702673) (lf 7600959370658021179432) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 1157536164975558678) (lf 7583965261) (lf 7583965261)) (node (lf 9150697582724241866934) (lf 891803990382395406) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118208171548823) (lf 9372026932528314974224) (lf 118208171548823) (lf 118208171548823)) (node (lf 67624059232283) (lf 9371765743541136310324) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 891820489163980868) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 9076843001849941131286) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915343) (lf 7895918118056491204636) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 9150566955237920948296) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 6124994647185017716744) (lf 14966972575) (lf 14966972575)) (node (lf 3309861) (lf 9224480012531250675748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 7822257243650597011486) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328513094859710474) (lf 1157515273583230988) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 139654084739278) (lf 7305793435686459179020) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 25840603766799) (lf 981891933633462330) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 9371909852132142661672) (lf 12416622757) (lf 12416622757)) (node (lf 22683533396) (lf 891801247240732698) (lf 22683533396) (lf 22683533396)) (node (lf 69827377979483) (lf 1126008766681628686) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210760) (lf 7600770210677578252312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 9150503894947532996662) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 1044943976006484038) (lf 138003542139083) (lf 138003542139083)) (node (lf 3449251) (lf 747682207786909722) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 7379508363183486566428) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 9372062994310682837068) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777873) (lf 7453223270889304653832) (lf 1777873) (lf 1777873)) (node (lf 3195187) (lf 9076843010646034153510) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 8043735266125826129950) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1157562552583929868) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712097973) (lf 9076842996352382992396) (lf 16712097973) (lf 16712097973))) (node (node (lf 44531361898505) (lf 8043483056850111528976) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015642742935) (lf 8855355984270085161004) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986733143) (lf 1125988427864424474) (lf 7986733143) (lf 7986733143)) (node (lf 1144052860663513274) (lf 8559982887014198624278) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10404224882845128286218) (lf 7896017195049270280216) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341807) (lf 9372080996614564446262) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 1126010965704917025) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 9076707896060143026202) (lf 3440913) (lf 3440913))) (node (node (lf 99517145063557) (lf 9297996768450533867548) (lf 99517145063557) (lf 99517145063557)) (node (lf 118210990497927) (lf 9372081014206750490710) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892551) (lf 909801898767892488) (lf 1892551) (lf 1892551)) (node (lf 3547567) (lf 1107993268392394820) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3244411) (lf 5033271307) (lf 5033271307)) (node (lf 11879702695) (lf 8043564134837543878696) (lf 11879702695) (lf 11879702695)) (node (lf 44535523139655) (lf 10805411854) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440148023) (lf 882790193923571726) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 151738242007064) (lf 6715398548333900709904) (lf 151738242007064) (lf 151738242007064)) (node (lf 3825541145) (lf 8043618181331607306286) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 1125990077601628196) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893577470046) (lf 9224119716864478986262) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 981886983818403986) (lf 8855419023669752184856) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325167) (lf 9150566947541339553850) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 6124949611188743929864) (lf 6376087631) (lf 6376087631)) (node (lf 3195163) (lf 8560172045895129923620) (lf 3195163) (lf 3195163))) (node (node (lf 100617059360903) (lf 9371927859933582409756) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 141304022384673) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 1107962482066046988) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490121) (lf 1107996566927278154) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 7379508364282998194206) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 1157552656710696968) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408012) (lf 7453223273088327909388) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 112711552868493) (lf 900827138327379996) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 9298059825442386935848) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 141297311383574) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710259417176) (lf 1107976775717404686) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 118208171532435) (lf 6862891440528599253016) (lf 118208171532435) (lf 118208171532435)) (node (lf 8254873627) (lf 8855419039062914973748) (lf 8254873627) (lf 8254873627)) (node (lf 8255152219) (lf 1157552660737228868) (lf 8255152219) (lf 8255152219)) (node (lf 3187075) (lf 6125057707475405668378) (lf 3187075) (lf 3187075))) (node (node (lf 52231030431767) (lf 9297870667660967264284) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105505) (lf 9298276015816687157320) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 9224047651573859532808) (lf 761945) (lf 761945)) (node (lf 3227943) (lf 9076680881059448520742) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 9150422816960100646942) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981897982156300482) (lf 1157532865769537548) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 139653413453998) (lf 9076680866765797359628) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 43432789794827) (lf 1144026468625399884) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825655847) (lf 9298239969427482083368) (lf 3825655847) (lf 3825655847)) (node (lf 729173) (lf 909811795781828634) (lf 729173) (lf 729173)) (node (lf 68727731871803) (lf 1126010965704917006) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7969822190145161576584) (lf 8855148807692109463576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 8043744286519220420662) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356763) (lf 1107994370789785670) (lf 138003676356763) (lf 138003676356763)) (node (lf 3383707) (lf 7453367395972985421850) (lf 3383707) (lf 3383707))) (node (node (lf 270353) (lf 7527091322972686172188) (lf 270353) (lf 270353)) (node (lf 7822338331541218279556) (lf 9372081009808703979598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1712289) (lf 7231871349203642138632) (lf 1712289) (lf 1712289)) (node (lf 3359031) (lf 9224480013630762303526) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307602444) (lf 9371909846634584522782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 90170758299662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980582613) (lf 9224479999337111142412) (lf 16980582613) (lf 16980582613))) (node (node (lf 82209907429036952849055752) (lf 7379409277394614468624) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 855785096552431766) (lf 9371900847131911159852) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 7986667543) (lf 882795697723179044) (lf 7986667543) (lf 7986667543)) (node (lf 2072701) (lf 7305649325995941199894) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769747) (lf 8043618169236979400728) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309023) (lf 8043699252721969889338) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 141302814310504) (lf 8389369885) (lf 8389369885)) (node (lf 3178773) (lf 1107970178648211482) (lf 3178773) (lf 3178773))) (node (node (lf 98967322140804) (lf 7896125283639350624284) (lf 98967322140804) (lf 98967322140804)) (node (lf 8486430125394151096454) (lf 9298276025712291807322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 9224416946743304585224) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 909835983628353606) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 7379508369780556333096) (lf 12819226791) (lf 12819226791)) (node (lf 52232104501263) (lf 141303753916430) (lf 52232104501263) (lf 52232104501263)) (node (lf 140204444672243) (lf 84669643309070) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 30238650343447) (lf 7896026197850478526480) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639145) (lf 8855337970971087274030) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 891803996489564198) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893308837950) (lf 882787997585014806) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 4093878299) (lf 9298239960631389061144) (lf 4093878299) (lf 4093878299)) (node (lf 516145) (lf 9298239979323086733370) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 9224002615577585745928) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 7453376408669798318116) (lf 3391773) (lf 3391773))) (node (node (lf 1035923583082487942) (lf 9372080982320913285148) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125765) (lf 88519812956168) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621465768) (lf 7231799293808627335180) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3244363) (lf 9224480049914646020200) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 7600878300367170224158) (lf 97318121824393) (lf 97318121824393)) (node (lf 50032947060747) (lf 1125988426656464904) (lf 50032947060747) (lf 50032947060747)) (node (lf 17114734823) (lf 9224110704167666089996) (lf 17114734823) (lf 17114734823))) (node (node (lf 918820095555379332) (lf 878304192522305566) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 20535754804) (lf 9298077839840896450600) (lf 20535754804) (lf 20535754804)) (node (lf 14027432137) (lf 1157560354231730198) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070709319761976) (lf 1044942872669356046) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 7895918115861830975622) (lf 8043483061248158040088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325083) (lf 8043618185729653817398) (lf 12819325083) (lf 12819325083)) (node (lf 8255168603) (lf 1157560357318737988) (lf 8255168603) (lf 8255168603)) (node (lf 3252619) (lf 8560027925209495666714) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550765582) (lf 7379454319987958022172) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 9371909871923351961676) (lf 1663171) (lf 1663171)) (node (lf 1827033) (lf 7305604282303086018568) (lf 1827033) (lf 1827033)) (node (lf 3424553) (lf 891803992932794406) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188972293469110281) (lf 3178861) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8560118009301034107016) (lf 8043681222930297585694) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 909804099200434188) (lf 1679437) (lf 1679437)) (node (lf 13577380161132188794928) (lf 891789699281633292) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 9961593097067841052682) (lf 6198790635077291409424) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3691307031) (lf 9372080988917983051816) (lf 3691307031) (lf 3691307031)) (node (lf 5973385285) (lf 1044919784603189274) (lf 5973385285) (lf 5973385285)) (node (lf 67627146502203) (lf 135247849947150) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 50029859676187) (lf 7379454317788934766616) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 9371909859828724056118) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967399051418) (lf 1044946175029739594) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3326217) (lf 9224254827052323602458) (lf 3326217) (lf 3326217))) (node (node (lf 1319057) (lf 9371765730346996776988) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 747672312182259720) (lf 1892547) (lf 1892547)) (node (lf 3473723) (lf 9224263857341322543172) (lf 3473723) (lf 3473723)))) (node (node (node (lf 6198790635083801870468) (lf 3408249) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611185293) (lf 9371927861033094037534) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849541) (lf 141300398063630) (lf 121509793849541) (lf 121509793849541)) (node (lf 138555110080724) (lf 882787994900283406) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 7674638256168252833928) (lf 8855148803294062952464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651826838) (lf 9372026947921477763116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 909817295487451172) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227422780) (lf 9076536757075279380502) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 120409073885339) (lf 7822338305145354944536) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 9150512904345811009594) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 135250735710316) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 7305658340891777351716) (lf 3211543) (lf 3211543))) (node (node (lf 1324087980348211239) (lf 8043735265026314502172) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120453701) (lf 9372063014101892137072) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 693631310173945868) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211591) (lf 9076843028238220197958) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217674763) (lf 3506557) (lf 42334217674763) (lf 42334217674763)) (node (lf 3288703017) (lf 8855256902879259574312) (lf 3288703017) (lf 3288703017)) (node (lf 14027448523) (lf 738678859641421846) (lf 14027448523) (lf 14027448523)) (node (lf 136905775308983) (lf 882795691481792526) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252030385236410391) (lf 7527172381168909221904) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416622745) (lf 8855401021365870575662) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1044926383820439590) (lf 5973286937) (lf 5973286937)) (node (lf 17114783935) (lf 891795196839772182) (lf 17114783935) (lf 17114783935))) (node (node (lf 846764701413228684) (lf 9372080980121890029592) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564857) (lf 9371864833728054919240) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 882780298318823432) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 8560199067492894195748) (lf 3408159) (lf 3408159))) (node (node (lf 26940786663461) (lf 7379454321087469649950) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 725164211529007112) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742795) (lf 9076473701182937939980) (lf 7315742795) (lf 7315742795)) (lf 3391821)))) (node (node (node (node (lf 882795696314450053) (lf 3539297) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 128104447402121) (lf 9297978755151535980574) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829174300683) (lf 1157507577001721868) (lf 58829174300683) (lf 58829174300683)) (node (lf 17114652879) (lf 8560036924712169029644) (lf 17114652879) (lf 17114652879))) (node (node (lf 7527046286980976582788) (lf 1080971123556745246) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 466997) (lf 9150512894450206359592) (lf 466997) (lf 466997)) (node (lf 14027399313) (lf 747686059164614682) (lf 14027399313) (lf 14027399313)) (node (lf 16712016057) (lf 909835981346619406) (lf 16712016057) (lf 16712016057))) (node (node (lf 1253401) (lf 6641539518842936737816) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 8855337975369133785142) (lf 4094124085) (lf 4094124085)) (node (lf 6107521051) (lf 909835981346619425) (lf 6107521051) (lf 6107521051)) (node (lf 3318163) (lf 7231871359099246788634) (lf 3318163) (lf 3318163))) (node (node (lf 999887088878043286) (lf 6862972507520915324956) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 178125984563269) (lf 9371927886321861476428) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810649) (lf 9224065665972369047560) (lf 1810649) (lf 1810649)) (node (lf 3359023) (lf 909818391442309158) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 92918464454791) (lf 92918464454791)) (node (lf 1425580) (lf 7896134291938117009438) (lf 1425580) (lf 1425580)) (node (lf 59928551710789) (lf 88520082161676) (lf 59928551710789) (lf 59928551710789)) (node (lf 1153054011328954544) (lf 909804097791148044) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 9346855575561) (lf 5829873768000938803216) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 7527172396562072010796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1107970178647597082) (lf 1761367) (lf 1761367)) (node (lf 140204713140411) (lf 6125012669280108625942) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 32437673615371) (lf 7895990173451506008088) (lf 32437673615371) (lf 32437673615371)) (node (lf 12684992669) (lf 9298239977124063477814) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 1107996566926999585) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 9076689881661633511450) (lf 3326221) (lf 3326221))) (node (node (lf 160532187643941) (lf 7896044218846057807900) (lf 160532187643941) (lf 160532187643941)) (node (lf 179226167279687) (lf 9298239994716249522262) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577798375) (lf 9076680864566774104072) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 9224281871739832057924) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7379454317793767399558) (lf 3506553) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1360121175547961358) (lf 9372062969021915398174) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8117504253868195217548) (lf 111061479538702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138555109834932) (lf 82470620020750) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 5704491033) (lf 8855193839290336739344) (lf 5704491033) (lf 5704491033)) (node (lf 8120639543) (lf 7379508373079091216430) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101206) (lf 1157552658589745188) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153060609606779068) (lf 7453232285785140805654) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 120409073868947) (lf 8043708241229526974488) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 1126035157578367094) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 9076545771971115532324) (lf 3408153) (lf 3408153))) (node (node (lf 100617059377319) (lf 9371909845535072895004) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 88521021857818) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361843598065704) (lf 891789696731037708) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342663) (lf 9224480031222948347974) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703081) (lf 7600896320263237877800) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728646) (lf 882794047717539862) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 135805189939383) (lf 90167201529870) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 87421443301523) (lf 9371864802941729341456) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622809) (lf 9372026949020989390894) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1107976778603741222) (lf 16711885015) (lf 16711885015)) (node (lf 1056893) (lf 909809595349286934) (lf 1056893) (lf 1056893))) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 8855401035659521736776) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 1107960283042791432) (lf 14967038159) (lf 14967038159)) (node (lf 3178789) (lf 9076843009546522525732) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663433) (lf 6715398556030482104350) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 1157516372826439688) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712141) (lf 7305604284502109274124) (lf 62129722712141) (lf 62129722712141)) (lf 3162451))))) (node (node (node (node (node (lf 1597573) (lf 3342675) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 9297942726354516951070) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 909815644542287880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930605) (lf 6125057699778824273932) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720901) (lf 878288798419763216) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686383) (lf 7822320299542938452008) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 1044923634303172630) (lf 5436448785) (lf 5436448785)) (node (lf 9372063017957162926262) (lf 909818389160312846) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118207768879239) (lf 9372062961325334003728) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228341787) (lf 8043618184630142189620) (lf 4228341787) (lf 4228341787)) (node (lf 16711885001) (lf 909834887673495620) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 9224416954439885979670) (lf 2105593) (lf 2105593))) (node (node (lf 52231030431771) (lf 8043492070646436053020) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 9150666034429723279432) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 7231799291609604079624) (lf 17114587295) (lf 17114587295)) (node (lf 3326245) (lf 7305793449980110340134) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289417) (lf 7896044219945569435678) (lf 128104984289417) (lf 128104984289417)) (node (lf 12175328519691929477130) (lf 747686058225090572) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 139654084739246) (lf 7453367388276404027404) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 43432789811215) (lf 918844288233209928) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058213) (lf 8855419032465845207080) (lf 12685058213) (lf 12685058213)) (node (lf 22683533398) (lf 1157533966220705818) (lf 22683533398) (lf 22683533398)) (node (lf 69827377979451) (lf 1044946171204288526) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 101715094462601) (lf 7822131139562495524888) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 9371864823832450269238) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 1157552660871446598) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 9076545766473557393434) (lf 3482023) (lf 3482023))) (node (node (lf 270367) (lf 8043591149838238384156) (lf 270367) (lf 270367)) (node (lf 117111478853765) (lf 9372081008709192351820) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105561) (lf 8560027915313891016712) (lf 2105561) (lf 2105561)) (node (lf 3277107) (lf 9224416963235979001894) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92919001325701) (lf 3506545) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068316686594672459788) (lf 8043744273325080887326) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 44535388872717) (lf 88520752545806) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980533461) (lf 9224416948942327840780) (lf 16980533461) (lf 16980533461))) (node (node (lf 82209907356971112272592904) (lf 9371648630159615164432) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802505322663) (lf 9150503889449974857772) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054807) (lf 1157562553523453978) (lf 6376054807) (lf 6376054807)) (node (lf 1144052860663316666) (lf 693636813235109910) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10404368998033204142090) (lf 8043591147639215128600) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341791) (lf 8043681238323460374586) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1126010968322555978) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 9224281848650087874586) (lf 3457297) (lf 3457297))) (node (node (lf 99517413499013) (lf 9371783744745506291740) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 9150666044325327929434) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892519) (lf 9076707886164538376200) (lf 1892519) (lf 1892519)) (node (lf 3178821) (lf 1126007667170312260) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1812062219) (lf 3277179) (lf 1812062219) (lf 1812062219)) (node (lf 12819226791) (lf 8855220874082240544808) (lf 12819226791) (lf 12819226791)) (node (lf 44535523106831) (lf 17247862798) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826975031351) (lf 891797393312530446) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 151738242203672) (lf 8043564121643404345360) (lf 151738242203672) (lf 151738242203672)) (node (lf 8120639529) (lf 9297996778346138517550) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 1157562554194542628) (lf 5973401673) (lf 5973401673)) (node (lf 14093889002893577470014) (lf 7305793441184017317910) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 981886983952621714) (lf 9150566928849641881624) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325151) (lf 9298140900131284402234) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 7231754255613330292744) (lf 8523604059) (lf 8523604059)) (node (lf 3244315) (lf 882795694166409252) (lf 3244315) (lf 3244315))) (node (node (lf 127005875364007) (lf 9298239962830412316700) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877768) (lf 137449759055994) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 1125976880843964428) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539273) (lf 1126010965705195594) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 106662426886276) (lf 3318163) (lf 106662426886276) (lf 106662426886276)) (node (lf 101716168335525) (lf 7896017198347805163550) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 88519813726216) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314407980) (lf 8560027917512914272268) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 112711552835717) (lf 918841536836894748) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686377) (lf 9371846801737359360040) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 1107967979624341526) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070710259417144) (lf 1125991174495322126) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 118209782145171) (lf 7379400274593406222360) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104751533025091610) (lf 9372026952319524274228) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869851) (lf 107762944933956) (lf 6241869851) (lf 6241869851)) (node (lf 3195139) (lf 7231862351899992031258) (lf 3195139) (lf 3195139))) (node (node (lf 86441664234464075638292494) (lf 9371657643955939688476) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 9445588753034933305504) (lf 9372062992111659581512) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 6051225685288554807304) (lf 1056857) (lf 1056857)) (node (lf 3260711) (lf 9224254833649393369126) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 9297996769550045495326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 113263389532354) (lf 891801246301208588) (lf 113263389532354) (lf 113263389532354)) (node (lf 1974385) (lf 9224254819355742208012) (lf 1974385) (lf 1974385))) (node (node (lf 43433863536651) (lf 1144046259834699888) (lf 43433863536651) (lf 43433863536651)) (node (lf 7986421815) (lf 9372026945722454507560) (lf 7986421815) (lf 7986421815)) (node (lf 6241820741) (lf 1157536165243994138) (lf 6241820741) (lf 6241820741)) (node (lf 69827243630683) (lf 127550597431310) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 972878685320454280) (lf 9297870665461944008728) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107381) (lf 8855401025763917086774) (lf 12685107381) (lf 12685107381)) (node (lf 138003407790235) (lf 1157560357452955718) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178761) (lf 8560172040397571784730) (lf 3178761) (lf 3178761))) (node (node (lf 1319071) (lf 7896026204447548293148) (lf 1319071) (lf 1319071)) (node (lf 918844288368394372) (lf 9371909876321398472788) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445732885817342951584) (lf 7305658325498614562824) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522871) (lf 7453376426261984362564) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110511187435657) (lf 3277175) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686309) (lf 8855419026968287068190) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114897932) (lf 91270269943822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980582581) (lf 693636807732150286) (lf 16980582581) (lf 16980582581))) (node (node (lf 936836693155217544) (lf 7600770206279531741200) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1107989974287311014) (lf 9371909854331165917228) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65427317907479) (lf 891802896977936420) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732019293) (lf 7453223278585886048278) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 102815008792731) (lf 7822320290746845429784) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341879) (lf 9298077849736501100602) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 1108013062487457896) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 1125984577426128922) (lf 3277077) (lf 3277077))) (node (node (lf 98967590576260) (lf 8043699236229295472668) (lf 98967590576260) (lf 98967590576260)) (node (lf 8486466154191170060422) (lf 9372063002007264231514) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1107960283043561480) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 9076707920249398837318) (lf 3293509) (lf 3293509)))) (node (node (node (lf 15944059559947) (lf 3391869) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288719405) (lf 7822230227550390878248) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720623686) (lf 137449758998542) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 136905775538391) (lf 1107970178647539726) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47830836387863) (lf 8043600150440423374864) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 9150485876150976970798) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1157533967026012198) (lf 8120901717) (lf 8120901717)) (node (lf 17114816759) (lf 9076680872263355498518) (lf 17114816759) (lf 17114816759))) (node (node (lf 6241361947) (lf 9372026936926361485336) (lf 6241361947) (lf 6241361947)) (node (lf 499761) (lf 9372026955618059157562) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 675614712372772872) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 891802893421166628) (lf 3473693) (lf 3473693))) (node (node (lf 1035927981128999046) (lf 6420223629252828135454) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147973) (lf 141296371089416) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129196200) (lf 7305586270103599759372) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3260747) (lf 1126035154961088620) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 7896026205547059920926) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829040082955) (lf 1157562552315494408) (lf 58829040082955) (lf 58829040082955)) (node (lf 17114734799) (lf 7231871351402665394188) (lf 17114734799) (lf 17114734799))) (node (node (lf 918828891648401540) (lf 900827138461597726) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 20535787572) (lf 9371864816135868874792) (lf 20535787572) (lf 20535787572)) (node (lf 16174948557) (lf 1125988427595989014) (lf 16174948557) (lf 16174948557)) (node (lf 16712130793) (lf 107759387836430) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026205551489900690) (lf 9371648634557661675544) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16845889723) (lf 9150422830154240180278) (lf 16845889723) (lf 16845889723)) (node (lf 6376087579) (lf 1126007667169984545) (lf 6376087579) (lf 6376087579)) (node (lf 3260675) (lf 738675008532152346) (lf 3260675) (lf 3260675))) (node (node (lf 122608365592731) (lf 8043537106642709839900) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 8855419052257054507084) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 7453178234893030866952) (lf 1827025) (lf 1827025)) (node (lf 3457321) (lf 9076689888258703278118) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989885655154697) (lf 3244397) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12550791341) (lf 9150485867354883948574) (lf 12550791341) (lf 12550791341)) (node (lf 44535388921925) (lf 1157536164304470028) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161131920359472) (lf 9076689873965052117004) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 9961593105863934074890) (lf 7379382255796850196496) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7986405415) (lf 7896026213243641315372) (lf 7986405415) (lf 7986405415)) (node (lf 14564368581) (lf 1157552657918656538) (lf 14564368581) (lf 14564368581)) (node (lf 13946306041455445885018) (lf 137447141638158) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 32437539397643) (lf 7895963151853741735960) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685058221) (lf 9298140897932261146678) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029609626) (lf 1157552661139882058) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 7453376403172240179226) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 7379535384781250838556) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 9298140915524447191126) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 9076545756577952743432) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 8560199085085080240196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992653) (lf 9298239963929923944478) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 108862456250382) (lf 112713566560397) (lf 112713566560397)) (node (lf 138555110080692) (lf 891795194289242126) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 10403111059) (lf 9297870661063897497616) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220062870) (lf 9298276000423524368428) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116066455) (lf 909817293339967524) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025498287898684) (lf 9224110709665224228886) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 102815008776339) (lf 9150503878454858579992) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325111) (lf 9298086856935755857978) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 141303753916524) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7453232293481722200100) (lf 3277079) (lf 3277079))) (node (node (lf 161631296618535) (lf 8855392004271011168284) (lf 161631296618535) (lf 161631296618535)) (node (lf 48933166964805) (lf 9372081028500401651824) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 738667307118739468) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227975) (lf 9224416980828165046342) (lf 3227975) (lf 3227975)))) (node (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 9150404808059149271080) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 1157515274254319638) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204310421687) (lf 891802890870751246) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1252047977422454807) (lf 7822320286348798918672) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622837) (lf 9150548926545760272430) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1157552658723962918) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099733975230) (lf 9076689879462610255894) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282853224602) (lf 6420178592157042720796) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564849) (lf 8855365006862502707272) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 909801896485699592) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 909817291930681380) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174565) (lf 7895963155152276619294) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 738678858701897736) (lf 128107132035269) (lf 128107132035269)) (node (lf 8255266891) (lf 6051225687487578062860) (lf 8255266891) (lf 8255266891)) (lf 3457357)))) (node (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 9371765731446508404766) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979607051) (lf 725164211797442572) (lf 58829979607051) (lf 58829979607051)) (node (lf 17114652847) (lf 747674511205515276) (lf 17114652847) (lf 17114652847))) (node (node (lf 17043571204107) (lf 1135014319085289502) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094074917) (lf 9298086847040151207976) (lf 4094074917) (lf 4094074917)) (node (lf 6107619413) (lf 1157516374034399258) (lf 6107619413) (lf 6107619413)) (node (lf 9445854497302006923448) (lf 1044943972181000206) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1677910025) (lf 6862900447727854010392) (lf 1677910025) (lf 1677910025)) (node (lf 4094124077) (lf 9150485880549023481910) (lf 4094124077) (lf 4094124077)) (node (lf 8255135771) (lf 909835987185123398) (lf 8255135771) (lf 8255135771)) (node (lf 3326211) (lf 7305658335394219212826) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104918) (lf 7379481341585722294300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178126521434181) (lf 9150666036628746534988) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810641) (lf 6125057697579801018376) (lf 1810641) (lf 1810641)) (node (lf 3457327) (lf 9076707902657212792870) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499207) (lf 3408241) (lf 110510650499207) (lf 110510650499207)) (node (lf 1523884) (lf 8043708244528061857822) (lf 1523884) (lf 1523884)) (node (lf 42336231399437) (lf 141296640294924) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023667) (lf 9076707888363561631756) (lf 2023667) (lf 2023667))) (node (node (lf 26939175854093) (lf 6862891436130552741904) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107859607) (lf 9150485875051465343020) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401671) (lf 1107974029354909722) (lf 5973401671) (lf 5973401671)) (node (lf 140204578857147) (lf 7231817313704694988822) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 50029859659787) (lf 8043564126041450856472) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091053) (lf 9372026953419035902006) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 1107996569813041226) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 9224263834251578359834) (lf 3211535) (lf 3211535))) (node (node (lf 160532187676709) (lf 8043618171436002656284) (lf 160532187676709) (lf 160532187676709)) (node (lf 179226167328839) (lf 9372026971011221946454) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638257863) (lf 9224254817156718952456) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 1044942872938086468) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379454317793767399556) (lf 3539321) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11142112670088899641358) (lf 9372080983420424912926) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 990906280989769868) (lf 111059332055054) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023543) (lf 1125982378402168846) (lf 2023543) (lf 2023543))) (node (node (lf 5704687641) (lf 9297915697060171284496) (lf 5704687641) (lf 5704687641)) (node (lf 3825639465) (lf 7600878309163263246382) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270018969750) (lf 90170758889508) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089087) (lf 8560036930209727168534) (lf 2089087) (lf 2089087))) (node (node (lf 837756402579759250) (lf 8043744270026546003992) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292335) (lf 9298122885732774887482) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 1157562559697469558) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 9224119724561060380708) (lf 3424537) (lf 3424537))) (node (node (lf 96218610196615) (lf 8855419025868775440412) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 141300398063649) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 909804095508955148) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375433) (lf 1044946171472969802) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9887652997286160605194) (lf 3441023) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703057) (lf 8043618178033072422952) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 891801246972297238) (lf 5436465225) (lf 5436465225)) (node (lf 9372063017957968363734) (lf 1107975676205760526) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100615582834835) (lf 8043708236831480463376) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 9372062977818008420398) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1157560355305472038) (lf 14564384921) (lf 14564384921)) (node (lf 1056889) (lf 9076707893861119770646) (lf 1056889) (lf 1056889))) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548449) (lf 9150548940839411433544) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 1125974681820708872) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 9224416962136467374116) (lf 3195173) (lf 3195173))) (node (node (lf 57727649128487) (lf 6862972508620426952734) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 882794046778015752) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712109) (lf 7453178237092054122508) (lf 62129722712109) (lf 62129722712109)) (lf 3195219))))))
set_option maxRecDepth 524288 in
private def p35227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450459584ef0d2945063818707168630448a18d4d07ea0ffc6888d2b07a612a48a084e9228f0ef41cf9145a01e1f4a8a1c2e705d229e4029894aa28330443818709167e44fc31988410e4a215c3838b430df21a52319c7030e122cfc37c8632a27f09f413f8a7900a223c289ec5a7071a0e1c097513b8e061c2459f8705168a0e8c593860518220ffc6a6513984fe44de24680cca26b0e8c25d5133936a02440bd5131865a153434a86d7225f2154896c87110dd44ae024800ea2531c84478802d224f04bc4a547218b560e341c5808d01a906e666e8d0d0e4206e23e7c7850f0f203c3e747218f0e1c841d0512583820aa2891cd371aa61c0c2d085990a62146c59c5121a156215288fc39d223b16c43e3911b90c2207a88cc5a7071a0e1c095801f025d445e2d0838d070205ea88ac38106f61d9418d511380d21092888c1fb155d2e663848707173218145e3510f894e1c5e0008803107a1c5a886c7090e0a1c0c31285b30d89442e2e283d0a21316ac2d380190022102a883c039220b1e24397c8610e5d42263c990890779440e01383d0a2031bfc27485630b210d2e27486ff05ba0d2c33283730d2643643de43d187260f42877c49521dd43fe3818626a1fb0dec2cc81a0a1f7054400750f9836205da87bc591215a433c4084339867206c40a98176a1eb19042dc50ef8746100a870c391092215dc87790e10b5e10ac28083b28c7b1c2424d863c985b30ac616838ea1e7190c16850f18e1218f2877c54f0aa20eca876c42b08f943ae3dd8372a1c3124487085aea1d308ac11a85c103e1439e1c883b0a1a343441b950e5838208d2871c63f0d0143861f6847ca1bf0e4c1e1800e8d071a0c2d98686a1bb190c33f50db8e56207286cc72510ad435e2c8876d10e2204a86ac373048e1eec869c8710f31206639488190b211fe62658f708f371524305824d089e1e6c40d87f8a1a31ee4867c87b10f11d564318754a19b14747bd50cb846600a420450c9829630964008767909a1d9a611cc2518460e3a863cce519ce0e3a862c1b3025a169c1c750c38c8616e2860c5c10b7142fe0d781b3123142f637986268fd7171c2dc412d836604b20cdc1af06b6066a39fc4250e7e218c3f550bb8fda20023ebc0b9216a1f5a85cc5c50b7142de2e185b88f1b02e43c690b5909a1d02219c395086542ce26384c10b2142c637785c30d111ec643d87b0a15f103c22543cb87260f2a856c6fb0dd942ae438876ca1531c0431b8373108621143df50a790e220fa852c84d10c9428e1c883ef0795428612a8092901321ec40447fb90f61fea41ac8611069427e82181d6a13b20842d8509b8f1e1d5e41e8756960316842cc81590a692bc638487050e062c0457e860515e142662d585a1003e003c00a90978022118284ac51f20cd2a0e1c583810036006412c4a818b560e341c5808d01a11aa638287030d521aac35886b517a129ee3848707150629ec2e88a808d531c14381909516d21aa45b850958d5e1a8c5b35075a0ea0eea3edc80f0fb5424e8108788a1231c4c3b3508f88c63fea834c7090e0e41a2390c7210fa142363908792a1171e4c1df90898e421f723b2c7070e0a1c0c3b286430b86421e36186c50cfe1a0428582ff210b12f415590408e231c443ea83bea0d7218c39f47658e121c14381906b0c4a18ac2d985bb04b61b0c362850b05fe08dc81b82b7198631b46a880672106075c3c587110eca1e943ff8149052e0384252508383e6080c0fd8c1319c6004c0e55037a06e076a835c7050e0641ac32086c2a0630adc8189026a1031c2438385eb0bda0f4c0f983bb20ef075c83ac7db101e1e42835c4630e121c1c835839508f210ac83b9075198631b4033870f0e221f541dd83d320fa354483fc5bb0bd541f61e983d907be34546098015075d41ee3208654a0eb1c1438182b720f61c443d29075053141ee3ea907989920efa83bcd2f194e316403390710e0a1c0c83ac2ff20e719043625071a04e41be3d3871920db1c5c000506b8b4216642994b3b8e121c1c2ea85d7167541a62ea85d71775419e2649065877e418e25390618faa218c3ff47ed909a1fb282fc06320bb0e8482dc7c70e1a1c2e3858000a0b31c843c35057872a006422b83b2a0ab403c3fe500780c6401a804c001201206fa3a6c8610e99414e031816b0291414615b904f89924102826c01f001d412e4078804a08f411c2d850498b621294823c825208b20f440150438b621e2c4318820a083129c14c903f900a203c3d4503d83f6076281dc2b7203716c480d8298a073006400750378f161c443d28298a06b1c2438385ab0b4e16fc20185f0a06705ac074503183b640be7fa87a4a05b0a543d2902b8e221e2c0ec5029856a3252813c2b70531409641285b0a0471e8c810c8610ef9407e15486568e6f218439b501d8bea1c527fbcff70fd9406e4129019907a1e9a389c84d0e252bfe3338afe9ff73fec21447f1901e1fc280bc43d084d1c5621387ed0e2a405638980009ff73fec3f650139ffa1faa808c7e9201f21843e3500d83b64006800878a8e3b16c4413871b8e3a1c6c000500b800240263be88610e15401e0b58084a00b0efc801c7d520031c44387c70f00013ffe4108ffd90c61f527fdc7151ff3208c2d84ff7909a208a7fac8630f153fce384870304d2189a7f8c5cb0d01) (ReplayFast.packedGroup 6 0x89410980d5059e23f40c681ad04fe16c414d87050e0e197425487030e122e845d3860715960c9c5d288250e32200c1488b51046e2bc41a584a295730b3c15b818c8f4f1e9c40182950cca128a53cc7030e122e843828ba71a9a17ec3838a790cae195414d84a915712c8688e83a0960b207c2d84ab98e0a1c0c2d888250e321e9c4018297094a0bfc35686c51aa529e6381870917421c145d38d4d0c0e2b2c45687070b4e16841c68387070229e4585865d166a2a0c0bd81cd075e274406d895900a604ba53cc703115a192c1b78b93143f12cc68649b58b623fdc212494b873a23c63e781ba90871c9c42148a396a21ab45ce483f89ee44c23fbc38b0702003c0e387e3802209623cbc1690486181c03b809d187d1c8638487070bda014c2f545498d2a0fa442d844f908a1f8a19cc01b0417005411a41b9844a072a0c6c7030e122cfc3838b43031a2c842e884f309121c145a288a30df2169c2d0838d070e06e42f585b30cae082c55c82790c0e0cac31c883f10821c8c392886f10ae1b5c34a854d0a82152417489b516722c9c4a583392279082e0dc87070e0a1c240c685eb0b66195c2f88387070244920dcc44f09521c0c3848b3f0e0e2d0c0c68b210ba213cc3828b450b5616846a686070c0a2ae4593820b08c201b4046809111e226d450f82e705c629e458281c10371082e3818709167e1c145a287071686063459085d11a9a18145938607157213cc1c38381041601b422b808d0122448c47889b50c82287c32b82e7224a29e2105c7030e122cfc3838b43031a2c842e88705168a35343028b270c0e2ae445185a70b420e341c583870702096461d817b136a05ac65b820b129604bc09580d72131082e0db87030e122cfc3838b43031a2c842e884f30df20ba406d8695160a216c0e0872714f21e5c13e80330415113e3818709167e1c1c5a1818d164217443828b451146113c1d88a8315721c843038d4c889f1c0c595818d0e4216842d587030e0a2d143848b3f031a2c842278b2708c201b43838b430ba20e1c1c08d4d0c0e2ae4046809111e226d48a482e705c629e48928b048e431c2438387050caa16cc2f5444f8c0a0e64688418d8e061c2459f8705168a228c3908b270c0a0634595836f096634421b7c7070e0a0e1c1c0865d0766006c154418d8b56063401585a7226a10242e78b35072e1c0c3848b3f0e422c9c2428705168a18142a486f9206a01b422787f50fee1c8c393883f10e618e41b786d6a26b2cd41d387030e122cfc3828b450e422c9c302818d00561c1c5a1838b070e0fbc6a685d314f208d481a91272253095404b51278b560e341c580d2a06b1c0c3908b27031a00ac2d5838d071603548a088f0966b169c2d084ba8e43063401587090e0e16ac2d38721166a0e8c20590350bd92cd63818709167e1c8453c818d00561c145a285a7071a0e1c59a860722522ae259ac7030e0e2d0c3848b3f0e4229e42e98435166a3532390c18d00561c0c45185ab0b4e16841c6838b070e0e0439091270b9e102c204823307460e940148b2b025e252c06e811f136a32340bb913381ae003a893c721086a35348938b3587a61c0c38387050b4e166432e8655053618fc6ab82950f461c343e3839d1a220fbc69584d909922cd2893c5a70b4244d2390c18d00561c0c3848b3f0e0a2d142d585a70b42181c89b8ab90e4223c48998461081601b404885cf136a287c0c6802b0e061c1c5a185a7071a0e1c27b9126943f1c143818b45065a15343848b3f091a09fc0d6870716861be41c68a1ea2931c143818b45065a15343848b3f091a09fc0d6870716861be41c684ef143f1a5442a88570e461c943b68745102a05c406485910262061487e8a1ea2671c0c3848b3f0e0a2d143038ab9031a00ac2d385a1071a0e1c1c083a3165604bc4a580dd2265450e01485cd0c6709a40f8418d8e061c1c5a18709167e1c145a285ab0b4e0e2c1c386330b9e174c53c818d1822102c11a86070c0a2ae4593913f83820e8c32e418d8e061c2459f8707168618cc2e98a790e0a2d1437c913f00a601444a588f1035612340c68b270c0a450403680cd0e921ca44238634a2831c0c3848b3f0e0a2d143028c3f00f2452a0c6c7030e122cfc3838b430c66174c53c805111e2014c4a59143227e16ac2d0818d08c20e8c8a09149157201dc8a5d117136945263818709167e1c1c5a185d314f21c141c5838104b2070432e51418e0a1c0c5a287070e122cfc1c58381187e181c32e8ab92277070412c418d8e061c2459f848d0e0e2d0c27b81ab0e0a2d1403680cd0e861d143a387230e4a1c9c3b687990ebe1efc40b8125031a26d40488ab90c0e0cac124418d81d61c143818b450df216641c6837b0a9a0cb42c8817106e60634098819f143d18ce2d385a1226e18cc89d84baa27b44f484c812aa26f1c0c3838b430b4e0e341c382e92286449a319c7030e0e2d0c59584ef0e0a2d143848b3f0c661814593860715721be41c583810d2a215c39287452282303439088f104fe197432a91370b6609640e085eca2831c0c3838b43165613bc3828b450df21a5442d87270f2e215c39287450e122cfc3198605164e181c55c838b070244fc89b8259036e082c32e81c114f144de036808d11e206b489b46338e061c1c5a18709167e1be4608913f0c66210439288572286)) (q (ReplayFast.packedGroup 6 0x2e742f080030b320e2c1c390df08fa43fc22b81df012e095411550df8e122eae38186248f2b002400187090e061c1c2cc838d07160e1c1bd80270052068c1198a590b7e452c2f58bbf21be03bc5d580a7189108263818709120a0024001913712de06ac0368aaf005a09ec8ab8b5104121c943a280cd09022eac86f9148841309ec01687030e0e1c245ea82e909ee06ac37c85ab0b4e1d7c3ca8857024a03ac5f784090b9e082434981d10cbe45425f7c00900061c243818599071a0dec86f8bab17de068c0538a58a2af1c0c3848905155e09ec89b896f005a000c3838bd505d213dc0d5806d0b320e341c3837b003e008c010805f034629648ab80cd0e8a1c943af812522b703b48acc2cd0319455e38187090e0e16ac2d38599090e120405d8bab08fa115c5788400a2ab1d7c42c8744a2a716ac2d3838b070e08cc2048b50a2a31c2438185a70b320e1c1bd84e105aa453e5df80f1031945362908bcaa2971c2438185ab071a0e2c1e48023078a2eac0698b8b120a00bc0538beea2931c0c38485ab07160e3406989050b4e1664240848b090e2eac5c580bb08fa115c2015137a23244d48a487af81d61c24381870717aa1be407e9137020203fc06b8a5913d22efc0c6868309d2199416e834d198604cc5b78691222a217c15e872b0f5d452689e91418e121c0c457800ea27b169c1c68387002204ba89bc5a1071a0e0489a80d702ed44d61c683870b4e04aa86bd0d702e144c62658bbea2530f642648d1498230d341b94a8f8e121c0c54785d118212a3e3848703151e2e2a872c38b070e43923cbc5d30f2d449e89188108e4f1c9c3a3512390f61dca88bc66b0f4a212e431884aa1970c3480d50a78e0e1c14381863f0cfe1a0432b84bd05560a6c81ac4a3205340fc14a501f991a0e1c1bd82d11aae0ae40c64cdd8b4e166426e8cdd11593ffe38387030b921a027fbc7070e060e1c1bd82cd059e18fc2e484d70cfd34ae1c58381012a096266ec7090e0e1c0c66e4b959a5613246ab434b8e121c14381834b172a2f5a401cd57070e0dec4014c118bae2aba4acc5ab0b4e102c38387050e062d44608860517b22e444ba8ab50ba22562608c5ab0b4e102c38387031a9a344460883e3151e2e3a686cd15087a350a547c5d3151d338e4b9866512c5338638287030e0e2f643848bd70b56169c2058b910ba200bc6064cdd974218145ea8ba58cca2efa5d0c7070e0a1c0c5ec866517892e563048ada86971c24381834a96a31c2438385f10e062f544b78aaf1716175c4acc033181922b68148cfe869718143058ad4817733741a585cf0e0e1c0c5d2870917421be405d911912b213dc34a88570e4a21044568b5111fa29e613f848d0c6d22b61a5870914f102ee1a580bb0e121c143838387070222b42f68b0b8b66407a4e8c665192922b64e88703115a003c1a580bb0e061c141c0838b13a222b43838ba50b4e16641c382a91616195c31c863f0c820ebc1f783ff09b208ac5ca8ce1031a19941518ce299c30e1c1c0837b05a2077406b831b0481337605d87030e0e2e941c3838105c60aa45854b518b560e341c5803d01a52cfe3e781bc95971c2438385c1043a17b254bc7030e122e843828ba707020e2c05d82591596181c6708387167d27461a580bb0e061c145d3870917421c1c2d0838d07160e0454b8b5104b22b2c3038c3f182205ec4e8807711fa010c02285f096eb1cac3a54a97952e2d4600c8639070202ec1c382a8952f00ac1c580bb0e061c145d38709174216ac1c6838104b2035456588fd0c0e30fc05e8c668f2f00b4606434b8e0e1c0c5d2870917420d2c54b85d3017633741c38b50869702ec3838703174a1c245d0834b07160e1c11a822d00421e5c5ba85d119ba2d461c08b3f85520a8c585479787020e2c05d825900221c0c456806d00561c1c5d2870917421be42d0838d070e0dec028805311fa02544ac81ad04fe123406684f705d21d14392875f10ae049434880eb0cbe05dc87d82a905a22d44585829103190d2e05d87030e0e2e943828ba70e122e841c583871596181c6a685d10ba62dd454b823500a2012c47e879713a2025c88b40bb8696005c05d81cb04aa0d2a126cfff0b6102ee1a5801700da06dc38188ad0e0e2e943828ba70e122e8437c80bb16ea12242e8824d159607041d786398e0e1c142d385a109761972126c2790c0e0cac1268639214e1e6205dc703167e014405d88fc967f1c0c05d912711f902ee05d834b002e44a21a5c7070e062e943848ba10b56169c2d0838d07160e1c1c0834b0b9e17442e98b75152e2cfc0e08b0b02f627446868409046617347f94d0d80a6036c4ac4b9d8b56169c1c583870082432a5c9c02904652cfe3818707174a1c245d0834b0ba22dd42e98a97168623f43828ba70b420e341c08acb0c0e30fc03b8b3e968716ac1c6838b00a2035259fc17b13a12cae3828703056e357c3628b2786321d9253cc70715e10d2e53c87030e0e1c242d0838d070205ec4e8834b15e316ec2f6434b8e060d2c5858a790e0a2e9c3848ba10b560e341c581c1038a089456580d50f2e23f255cc7090e0e170410985ec869729e438387050e120e1c1bd829b0696195c2d9863f0bda355c1098803957233ea1a5c7070e061c145d3829b14f21c245d085ab071a0e2c1c3837b0bf6195c2d9863f0bda) (ReplayFast.packedGroup 6 0x4140808109020e29640c682dd069a0dcc3818709021616ac2d3838d07160e1c09781e30e121c0c457827b155e011c00740bf8f761dd438287030e122f5c19681a902161c1c5ea86f90b560e341c582e301b625bc086858909d213cc5df8b8b226a04140848a59031a0d341b980d1120a02fc15e472d8b4e0e341c38101025502fe38487030b4e0e1c1b6827b017e2abc0ca805314b2041409642bd8e061c243838bd5021a13cc5c584e9177e162406d896f05c61eec3ba870517ae0cb40d4810b0df23074082810914b206341a68373032a09ec0618aaf00a62faa0c7c04d009e2a3a060c8130eea1c14381870917ae15340d4810b0e0e2f5437c85ab071a0e2c332818d020629642b68591031e03040f1c0d1120903fe38187070e1203fc5ea410d8e061c1c3848bd505c61be442a86910d2a036c4b785a7071a0e1c097812b03be043407fc10101fe2efc332818c83bf01240238a8e821b44648a0410b8e061c2489b896f03c62c3c15e8743021a1c0c384810b14b2077c89b896f035622bc2d0838d070205dc09890fb0ebe003c5b7886d02a60d1c3968bcb0ee615a40c8475f8e0a1c0c3848bd703c62c3c193810d03be22bc37c90fb001e2dbc0a98bcb0a821ab436a47438e0a1c0c384870703c6042c52c913712de0e1c1bd80eb01de03b45df818d05a219e432b41e383c604341c38381055209540e541e3821a1c0c384810b14b2078c0ef913712de16ac2d0838d07160e1c1c082a9036e08440e08ad50e860634076875f0f7a1eb408980d702ee034c04947bd8e0e1c0c87147ad8e061c1c3848bd50b4e166464a84dd17491d7e38187090216296489b896f031a03b40f181df0e0e2f542d385990b9a172c26c8bbf023627423a1c7050e061c245eb832b021629640f1870717aa44dc4b782e9035601b437c81dd15fa0d4413790d48e4b21643af410d870e0e04392410b83be1c2438188af070e0e041bd810d0f5a0b4408587428f5b077c3818709115e0e1c1c087430e061c241bd8599071a04340f182cb033e04c432f870717aa44dc4b782e909ee06ac036870517ae1be40a689e90a9a0cb40b891210d2104360f187030e0e04342e590e2821b06340ef87030e1222bc1c38381021a1d0e0078725802e00641548638857b036c4f4424b8f7a0dca086c7030e0e1c245ea85a70b32092c3328bbf021a1372125c7030e1244dc4b785a70b32092c06b8c9509ba1c92125c599071a0dec125819e829b16841c68381029a05da125c0eb03c6074438187070e122f5489b896f05d213dc3828bd70df216841c6838106f605dc4f486910a9a0cb442988550e5a1c8c3d6886f057a1b541a186a1040f0c6c5b741e383be1c2438188af0e0e2f5412581e3001e035c1038a59021604340c68bbf0d0619946618cff0eca44546af873f861a2dba103c7050e061c245eb838103c6092c0ef88af001e035c2d0838d02ee27a4196913712de03ac3838bd505d213dc0d586f907160e1c1bd873f0e461d743dd8855024a1a54348802b0b9e197c11982cf155e06341038c108e7f1c14381870917ae0e040f1824b03be22bc00780d70b420e340bb89e9065a153489b896f035601b437c85990eda21bc0b886d5026a1a8429a8bca83c71c0c384913712de078c38487030b4e16641c3837b0e7e0b340c680f1177e136c7ff84dc8e7f1c2438185a70b320e1c1bd863f05aa13748a7472581e22efa125c709226e1c1c2d585a707160e1c00b8011003208ac5a89109080608262df85ec83c71c0c384913712de1c1c5ea820921fe096c62485c50c4a118c23c8c850e4a078c3a1824b0f3221c48884725a1fe0e2c1bd82090e121c0c2e2862508f232142318c7b189216641c681a314b2096c3838bd5226e25bc17484f703561be41c3802b024a1d743af87230e4a1e643de824b18ee1cfc8a4837303ea2abc11683f50bd5452638287030e122f5c1c38381064e0aa4587473f870e0dec1a69158849701a403687090e061c145eb81b704aa2b541958247049609dc300834b0e7e02da888c85522211d0e5f98c7b0e121c0c1c58387191208cc3a1511185d213dc37c907ea1ff082486fc7090e061714313474384062aba104c7030e0e1c245ea913712de0ba427b81ab0df2082401581250ec61ca442e874320ff173c34a47438e061c1c3848bd5226e25bc17484f70356082401581250ebe1c9440a875d0e461e643b6859906f60e340d18a591892320463d838b070e32243a1822d222231da3a1c7030e0e1c245ea913712de13dc0d5806d0e0a2f5c37c81b704aa2b541958247049609dc0ff834b120a2abc05d805101162e2c4f483dd0a9a05c40c2859084131c0c384859906f60e340d18a591892320463d91370b560e2c06991530412241412d80a70bc316ec840420983c6095411e41e397e631ec384870307160e1c1158c7703f22aba0efc7030e1244dc4b781df0e061c1c3848bd50b5616641c6838b070e0dec069801f004200fc01e81a3151e17c452c915b1911077e38487070412077c020907f0e061c24482820903be01045c5848b004200ac1c58387045a06dc3818709226e25bc0d5806d0e0a2f5c12a8ad5065609dc12380cd0f3221c43a141df84121c241c583870bc2437c11981df03c643fa86fc7090e0e41fa2f0c7030e1244dc4b7890504121e542d385ab0806))) (q (q (ReplayFast.packedGroup 6 0x6345d08bc512ea1cae0788c948e3317341c987070e0a16ac2d385a10b320e1c1bd84611506003c2dc80d70c7e137416883cf227e07ba07fc38106f603fc18d83c78c821cfa0f1c3c713ca271c0a0898e81ff0e4c38c81e301fe16ac2d0845f0b1311e421943c7878e28c409a8b6881ff16841c0838d02f202fc3828703017610c43ae85890c0a1cac07f475d817e1c1438189ed13ca271c35687438c0a356a39fc39321711cae5e8813b16e11c66382870320e5078e2d085990a6e1c6421581e28e330e4c23c842e8e1b1cac3bd4589997605ac61f43c7827604cc52a42bd8c7e3ffa103c38b070209620f1c7090e06077e2e286248217042c463807d11c5042e03c807b1335041e67b82b71aa102fe38487030b420e341c0810b017e05ec4f440fd869630fa060c38b070244ea05fc0c1021616ac2d080bf08be2a5a05fc1a90e0a1c0c3848bd70a9a0cb405f80fd020e05c207ec7710e5221d43b6872310aa1c0c38480fd057a25bc3828bd70a9a0cb43838bd509ee0ba406d86f90d221b5436b85f30b62209438c87a681ff32bc2218c20817f02fc07587090e06169c2cc838d070e0dec098819f14b204d40ef8bca81fb1c0c38480bf01d6169c1c6838701f9030605f80eb0e061c242d3838d070e03045d880fd81ba078a060c0fd040e1c2438183c7179602fc2d385a1018212ec07587090e0622bc2d38599071a0e1c1bd8015001e008c0d184db14b22efc07781e2818314bc07587090e0622bc2d3838d070e0dec580812b14b203044b740fd840e1c2438183c7179614bc05f80eb115e0e2c1c3838106f643144b780fd16022964060c0ed01de06345df82d1090e030207ec7090e0603f45d887030e120e2c1bd8381070e02fc07590c512de16ac1c6810b01aa241445785a70b3203fc007870d0e7e00b4557879509b616245df80ef14b11cfe38187090b560e2c1c6810b01aa241405f80eb0b4e2fac5f7807921de2a5a386c7030e120e2c1bd8381070e03ac862896f0b560e3408580d5120a169c2cc8b8b16a200bc3ca84db2262301207fc4a90e061c241c5837b07020e1c05f80eb218a25bc2d5838d0216035448283c70e7e2e2c0178beb00f2129454b87fd01fe1c3460087c707411cfe2d385a1074e12ea1e3c50b078d16262cc80eb06f60e340d143c7886602fc07587090e0622bc2d38599071a0e1c095896f01b603745878bb10c9616e4243818d01e22efc1e384da890f0e1c1bd82cd0b960b42103c0bf01d61c2438287030b320e341c3837b033e29642438bcb026a0af44b780ed031a081c66390f30d85081e38287030e122f5c1c0837b0d421ab41034487817e03ac38187090b4e0e341c381de857b02fc075913483bf077c0f1c12b12dd077e381870906f6166405f80eb071a067c52c870517ae1c1c5ea86f90b4e168427b82e901de2efc26e85350cbe1a840c7c32d0a9a1b54086d12f0d21041607580d881ff1c243818015075203f45d840c18cf216e205fc0bf02161c2438188af0b5616842308105183a030484c80fd01fe2ec41d18b8a81831c0c384810b183a03041c383810f5e25bc15480db161d0416381870902160e041c580c104b22b542d5838d00ee078a060c10501821c0c384810b115e16ac2d385a1071a0e1c05f846107462ec406e896f0256043484c40bf817e1c8c437876d0e0a1c0c3848bd7065a153437c86d5031e077a123c5350861077e35087050e061c245eb832d0a9a06a41c0837b02e204c418d873e831f1c0c38480bb020f042c2d5838d071601e40f141058182004c3818709115e041c0828b0f01b625bc88c800f021b0e341c385a70f5e04aa083c0c10026042c3848703115e1c1c5ea8a8f0be2322461d801f02d644cc65b4105836e02fc39187990e061c240e08ad50e0a1c0c3848bd7065a042c2d5838d07160344482807704ee091a060c7090e0602fc39180fd176216ac1c5838d02160354482886f0e0a2f5c196854d0df2169c1c386d7025e25bc06d8b0f020a030420583a3017601e41a58beb038200b455741058e061c241c683870b4e04bc4b780db161e16ac1c5810b01aa24145c58b5101fe070403b8ad481fb1c2438185a7071a0e1c06e80fc81ff1c0c38485ab07160e3408580d5120a169c1c38beb005e03f6097896e81832ae438187090b560e2c1c6810b01aa241405f87230fea1db43828bd7065a15340d485a10b322cd41cb83a3017601e424381711852112c0988765081a311429b914c817f1c14381870917ae0cb40d4810b0e0e2f5437c85ab0b4e0e341c5875d10aa02fc58780c112de13dc17481250056037406a8bb1120a00b40178aaf171603f40db81c115aa01dc07f907f081503fe13b8397074602ec243879a81fb1be41c5838720fe08d2060c5a7071a0e1c095885502161c0c383870917aa1be42d5838d071604145df84e901fa241406a818f009a013c55785f105ce30ec349816b018103f638187070e122f540828bbf01fe0b9c07e8aae81ff1c0c3848105177e1c0c38486f910aa1c1c5ea84e90b4e0e341c3812f01fe077c34a40ffa2321c0c383870917aa13a445786f9001e03fc34840fd871a0e1c2d3812f22321c0c383870917aa13a4409870517ae15340d488af0df2014c0238b8b091616442b68a5901fa003a082c7030e121eec3828bd7065a06a43838bd50df2) (ReplayFast.packedGroup 6 0x4bc4ba804f17221744606802f023e242464480872265013e38287030e0e2f641c683870b4e0134097897509ee0ba402083810b42012c0bd806d02ee22c405f86f90b56102c2049109072e003c0a6815301ae297c5e8810b0cbe18fc2e486910caa19fc42a83a3078221c45d38bad0fea121429f90ae809b01041c085a1071a012c0bd817702621c14381870717b222c405f86f90b4e16641c3802b0022003c87d814d02a6035c5b88a5f17a204ac0858347034e15a44ba865f0c7e0ba427b86910caa214c25d887b072e1dcc2a48191172203bc1f8868e80830e3438287030e0e2f6405f8599070e0dec88c8975009a008400f81a314be01045c885d1191203b41668b448083013400f80230e0a1c0c3838bd9017e169c2cc8041156a136c2e984e8809b1c0c382911912ea1c1c5ec80bf071a16ac1c5837117222e7455a87970099012e38287030e0e2f6405f838d0b560e2c025911912ea013c1b8809d172203545ce89090f2e2ad2027c7050e061c1c5ec804b223225d417489ed017e1be40158023009e2e442e88549072e040a027c5ab0b4e013c200409d8e061c14025911912ea000c4f6838d0b560e2c04e83711722133c069809486e31c0c382911912ea02741cb870717b20ba405f86f9071a16ac1c5854905bb00bc026409d8e0a1c0c1c685ab07163384026c0d31211012e38187050e0e2f6405f85ab0b4e0134025840b05b9012e02687030e0a0274588870717b202fc2d585a706e217442e98b91156a1004025805101fe0e1c1c0912501250dc6026810285cf004400742dd97221744081c7050e06169c2d084bb143e2eca026c7030e0a027458889ed03521c1c5ec80bf0df20e342d38387072e1ca45c884890ba213cc395802b0a920fa41b5837105ba0b9c17487df0fca1f845a28ab512ea21ec40d8859009a04ac3b9885d0e8a2424075810902061a340668bc514be05ac26281908e5702fc38287030e0e2f642e888b1071a16ac2d385a10b320e2c1c3812f181a25d4019802f023e2ad44848c89046a439406a81c5013640e422b80d71a6e14cc65b851d17a11ca61cb87030e0a027458889ed03521c1c5ec88b1017e1be41c685ab0b4e16842cc8387009e04bc204897501fe0ba427b806d0032133c5d3809b090a152c8728ab50ba6303434a811f10aa215c644887110b2003c3fa881501ae112c2c88cb7081a145c2998bd0899f1c143818746809f1c14381870717b2013c17382e9156a014c4ba404f87e200ac38287030e0e2f6405f86f90b4e1664027897509ee1ca42e98ab500a2242413f848d0e7e1a4432f84d9178a133c3954747874603745d944cf8352152c03c80cd0e961d1c3e28845103a1d842c884cf02491cfe05f848d04fe1c1438181a910ae21643a280cd00f21cae06e8ba707462eca394c7050e061c1c5ec804f12ea13dc1f8802b035202fc37c85a70b321a5406e885710ba2ecc42c881b074620543b18ba7024a12142a580eb21661a3e26d8bc4809f0fc401581a90e0a1c0c3838bd9017e1be4027805312122ad413f848d0ba6349c3948d510d1e18fc42b865510b20e8c3a28ba700f20332394c7050e06169c2cc865f099213645e2409d8e0a1c0c4f6870717b202fc37c838d0b4e0e1c14d82e30c720e5c06d8975025e00ac2a4809d1721152624485d109e6152204ec639071a0e1c2d3812f002a1c14383865d0e0627b41d1804f00a62e9c48481cd00f234ac04e80fc8e470b4415e44e99a4e32242658bc4890f1c1c38287030b4e166426d8487168a1a0c19542bd86562d12104c63f038316f42dc410d8e121c1c2d5859908fa16ec1e185ea82171c14381870717b2169c2cc838706f613741688bc5031a19940798c9481ff070407f83930e0616ac2d0838d07160e040bd810d01ae082405d80fd021603540078015057908261d4820881fb03f405d43a98e0e1c141c38381001e0ea400d82a90cb904361c9838706f604340c682d1090e1d7a1a5c393002a0fc41d742bd86961c0c2d385a10976344425989d900fa2b32104c5ab0b421182086c2ab057a0e341c385a702560e042d0817b038202fc38387030b321374086832b0e46181c10489eb09d22772391c7070e062b6456784e98cca1caa104c2ab057a169c2cc84dd03820e042d0838d02f60e1c095810d065603fc09887070e0608245e180f119190cae382870317421cac5e2420989ee0b6c0d580bf0e061be42d385a10a9a0cb410480dd0dae174c2e8886f10ea1c8c39488550ee21a440b88665159e2ebc5528b8100ee01f425d8b43074623f2086c0bf0e0e1c1438186f91276245c4b9897512c61dec195854d05ba181c274810d0dad1c6640d877084130ba441f42078e121c1c10441c181fe0e4c38487070b56169c2d08599071a0e1c10387191fee063415e88030eba003c06b873f025622b426e8a9708c21db40e0877b0f2a08243ba479587e2016a3bac7030b560e341c580d50f2a1dd448147958e0e1c0c33280f11566241c0168bf28ef71c1c3818ce28eeb02fc383870317861e5c552476d87261c1c382865d0cae0e8c2d983ce8ebb071c00d86388e7f035c66e471981fe081c1c985cd15721c6405d875d001e035c39f875f8c7e16e23aec5a7071a0e1c009801b038604bc4ac473f817e1c1438185a70b320e341c3837b09ba407c09582d10c0a)) (q (ReplayFast.packedGroup 6 0x1c1c3a3906909fd1a8e2e386a2915f1d1c5bf85d3151122b60df877d8b62446c3be46a38b8a1a8a41fc2ff0b661c1c382883e90df147c28d8cae90db1c1c38180bf179e174c55548578b4216642984405880a0ea4382818d080a1a9c59b45218752101415b8cc30a42350a420c7090e0a02fc5e486a716c51a8e2d987050e061a8c36283190eca314241fc2970536195a412ca9f0baa2dea39fc7070e7d200e00d81ca8fef2a0c1d747e78d5616c239fc73f0e821caa3f2d08b03b51f7e83a81da89d31c1438184e907522d843528b5e8f8f21843be81ba8f773fd43e444e98e0a1c0c2748b5c8f5f34cc8658ca68f5b34cc65387a78a3e1c8a3cdc46308651e66384870717062f1c2eb8aa68e571c24383872a8ef70c3465b47758ba62d2a3b9c2b519311d866af8cff0ec2330a3b8c2b70ec30c3481b47498e921d84697474989921d22351c5c318e2316462887050b4e16641c3837b059e31b415b818d09b2132459986a70d46406a3b6c25b206d1d8e38487071776198c5974761899a32023a3c7090e8d1c863908c7b057222b23aecd271aa2041c82745498be215223a5c5f10e121c1c22586a714f62dac2eb8b4888971c24383870508951d262658c948e8f2a848348b7c8be31c1c38180bf151e17c42ea8b8e8e83174c2ea8aee8e7f1c143818a6b14d21a94532472b95f6299c2eb8aec8e531f5424246ab8d561ac401e4723a08e129a347c7090e0e1a3c59d8b1d0ba62c7a390c2b711591c4e67b8107206d1a3e384870714ea29dc2e88a708d1b410c0ec46478d4e2cca31bca9b153a174454245f18e0e1c0c5478ab2829b1c1c381814d0be2198c3308ae08be31c0c383814d031a199457c4549870e0dec1678107031913fe2e88aa289d32edc3538bb8899f20a42d844c58cce1aea243c013001d121625e83be88972f4c55685d71711101e67d82b71aad1016382818d162a1a9458c43a98d661ab401e43a58b6a00641d743718e0a1c0c5a98b590d4a2d5a195c70501762d3c3528b4c85bb10f465142bd988a110c6ad428b8be6427a103c1c111a602c447341c1814e02a4501417b97362e5c3038ac280bf05fc05c80010e261d0202ec05f000601720bbc6470b71054e14580d0829b2b8c57f8af6821710142d284068207123c87640ff892a15442d740fd8e0218da064c49d01a103060d8817a813b190c0e040878b26165c22f405189f615f424885ae809f16448938194809b00048488144809713fc0954049a1120762023c7090e0e16fc1f785ea8087115c04a404189ee123413f81ad0ba200bc06683e90e961f143f3403f90361d2201ec7050e061c1c5ec80bf0df201042e78043223225d417484f70d2a215c42c8841007a29e4484403d8e121c1c1c685ab0716034c01f803d0be1011613f848d0191010e02085cf0e0a1c0c3838bd90e121be41c685a70b4216641c3838106f6012c0158acb008601141fa804702f627b40d4804912ea0ba427b869510ae217442c881b0e8a1d8c09280eb009a2d0c2f685bd09c20b5415e404d835200ac05f87050e060e2c1c0890900aa09fc24682250099012638285a10082012c02283ff0e0e169c02440478082012c02283ff0e0a1c0c38385a70b42011c4ba80498e4216cc25d8654808f01b4025802b0082173c38287030e0e2f6405f86f903560ba427b869510ae21643a2804722722422023c7050e061c1c5ec84f705d2012c01581ab0082173c37c869510ba206c3b1812501d601141fa8709071a169c2cc837b00a2068c2f68a5f0b7a03bc2708bc4808b0e041c3804100961c2438385f1044a1c1458585ea8087012c01580410b9e1c14381870717b222c405f87090df20e342d08381000a0054008863902f627b40d48045172217c424484f3008e010c4ba890905d209fc34a885710b21d1406680770fee2b6a022c7050e060e042d0838d002205ec4f681a9002600ac02085cf0e0e2f6405f86f907160124022897512120ba427b827f091a1a5442b88590e8a0136066807704b22b6a025c38d0b56169c1c38381025e012c026804f0c72100c07f8087002e0aa2043c7030e0a25d4458838d0b4e16841c0913302ee27b406e84bb1765013e38287030e0e2f641c683870b4e04bc4ba84f705d201042e786f90d2a217440d87630356013407581250096215c42c881510aa21c43fa88b10b5616841c58381072e013c04383a3174e02740bd80d513da242406d802d00f22c4455a80c101f9027605f84850e0a1c0c45886f9071a16842cc838100da44cc0bb89ed0a961644225840d0a66144c5e840878e0a1c0c458804b009e0e341c385a7025e25d402685a107022ecc1d980dd13da05dc06b83a8809f0e941d3836e809b012c020804f07de081c2df804d0c7201042d38599070e0e041bd82a904260b343de84dc809b010402785bf0e061c141c683870b4e04bc4ba87070099013e3828703071a0e1c2d3812f12ea169c2cc84db0e0e1c0c243804d809a18fc33f404d8e0a1c0c1c3837b0e45012e38287030e0e2f641c683870b4e04bc4ba82e90082173c37c84f70d2a217440d87630e1216641bd8b910bd616f42df85c1059e2d1402584e10655012e38287030e0e2f644ba84f705d206ac1c685ab071603ac16e812480831c14381870717b222c405f838d0b4e16841c38381009605dc0bd8041009a) (q (ReplayFast.packedGroup 6 0x40c13ecd2f1a660adc0ed87930f161edc43188290f4a09f2203c40505fe40da13ec7e7204d040e2d58703020e1c24312859908fa05e408182478e0a1c0c18c827d0d8d040e0bc81071fe61c0c384862508c6189c12d824701ae16642d5847d072a13a43a085210f32040c15b840707760f7c83e90991825040e08387030e12189c11b8ff306f60e1c16785ab0c4a166423e839504b6118c20287df02060f4c3fb912889d3357c274873e8e831c242d3859909b2041c38186250c4e3fcc1bd8387059e096c23185210f322e542f985b11042218c3ea878b0776075c1e981f3069e420a290c1070e061c24313825b0c4a118c3f28407077d091e39087490fc905e62d58703020e1c24312859908fa0e540bc8209020e1c0c384862508c63fcc1238c510a42327a2a4d003077514860338cef02b64012123c179020e1c0c384862704b6189423190810eca091a0bcc5ab0e06041c38486250b3211f47f987070e0a05e429085490c86421a351c50b0c6f0bfc8204549993e33dc1ca87070e0a16ac2d385a10b320e041bd831b1a0614d4186851f086221045b285d1168e10041d1863f0ca914860bc87070e0616842cc8765222a14d42908d330d521eb42a487ae8a43041c38187090c4e05e4312838d84b6118c31f81070e0e1c0c340867f055612f43f241798b561c0c08387090c4a166423e84631fe605e46778cff071a190464f90951a050e361ca81070b7105e608387030e12189c12d876502f2091e6978d330ee2329a0bcc1071fe61c0c384862508c6189c12d86a30b56166423e9115047e1d941ca863702f2357c3b0840707760f4c83e83df07b2040c5408c131a2a1aa400f80150a4201620bcc1071fe61c0c384862704b61d9431b85ab0c4a166423e9115047e0dec1c382cf071a43f42d385a107160e0439f84bd0e8e05e412a8247045a1d023a3d1150eca1c1c38282b7031a198458b8a1b168226cc3538133198d091e1ca85a10b32091a3a1c3950b71101e0838ff30faa218c41085b10be6101a3a0c401069d18de31b8d52848f115c123473f820e1c0c384862704b61894231872b856e1f92351d1150eca1c84395873f1a5e34cc653830d0d451cfe1bd8387059e1c840c691150eca1c1c38287610d4619842688b410d4e3262395c72b18a233bc63d8c9f077e019c0bf87d68e571f9462c8ca71902019c0bf878d03b51c4e26883be869f0d3c2f846ed8ee6340a351c37b070e0b3c38385a70b321c84270818d1626198458b4647942e029c47644878046121a02fc06700bd18de3bd871289ff28dc05388f8829b1c240a684ff0bae174c5bb44ff8e121c1c5d485d516f10d3e1a784fe8a9312f4155868287bb20f44274371907a219a1a7c6670d1d09f62978764820f17142e385c3020d053638487070c6d041e2dd837b070e0b3c2d987050e061be41ee8747020e1e640ad814d04821b1431084e906e2035c48289090a921a3c3a586670ad60d3c5f18d2f0dda0ab443c887b0f72191c1db86a306061a9c1b9827d15191a8e383877514f5191e3a587070e0a20943538a7d0ba62d521b8c7030b661c1436284e90d46056c3cc837b070e0b3c2d085990a6a10cc20286a906e214860f9909e89d334cc2648d5e86e3148443686671a5e330c6a1830d08d60dc20a6c10702b62c9c0a6415b915e33fa0a6c5bb020e1e643a380eb07ba0dec1c382cf0df20e0418d813101ae241448485490d1e199c2b5834f17c633fc6af86ed1106206c3bc8191029a08dc841828b17290536383872b0e7e1d040ad89ee820f1d1c1ee85bb06f60e1c16785a70b3213642d0814d0c4220fc886810719ee340c274853501ae241448484fe820f169c2cc84d906f60e1c16783dd029a18842dd8747107e4434382874301ae2414484854909fe1d746a981070c8d1d0e1bd8387059e16cc1c685a10b3214d487e84e916561d0a41fc5b30e0a1c0c4ac86c30a16129c402880f0f5220fa4acc2ff07020dec18d80d7120a1d74484c5b507160e1c1168233120f004c82649058b6a16ac2d38401081223f600a904c829b16ec3848703029a18ac6978cff1aa2118c47e474787ba0dec1c382cf0b4e166426c838d0e42068c3a48743831a1a8c384870515c22cbc5998a170c422ca405388ed0e8e08fc8868b1315021a9c3a18b228e8f2b843828b330e122cbc17f8237156e181c81b8cfa87bb16ec1bd8387059e1c2438185ab0b320e0412d862b047a0904231847d0e8e03ac4ac831b1212035c48289070a921e6434783dd0cce33fa3cccd27099235421eec56b06a604c42da86f90b321a3c0e9866717c634bc3768d5f10f2220c43d881b10221de40c883dd0a1a040c0ad907d13e91436383879887bb1c1c38286a50a1a2a3455883dd220125662d987050e061b0c18c850b222a33bc8338cfe92130bfc1c0837b0636035c482875d120f16d41c58387045a08cc0e1904c8ebb0dec1c382cf0b4e166426c87050a9213fc6a981070eba1a9459949058b6a16ac2d38401081222c6541904c8e8f1d243518599071a0dec0d1872104b6090417f823d070e0b3c2d384d90b6a1c2438385ab071622c45978b311502034421882550a1608b43a3875c91fb1c243838af515ee0efc2e990768f331e64473caa90ba22a2a457c4c919dd13fe38384ff115d22c647680a5142d1d1e2e98a7289ff) (ReplayFast.packedGroup 6 0x436434a4afb87b63662544c4cd15112be626483bc95ef084c0f64af5a1a21baa577c3e30f8d2bb63f684268c7b006c31e828f051a072a571d05b10c12b861118adb854a073256ac4a9159b142c2524acb894629de1e984bd079d07a687481e8901b0ffc53b47f7a02a2a943f6880c85af11ac3fb42d385ae0dd416947f78fee0eea55bc3d907392ad612d81da9567080c0ec4aaf87de0eba406c3d310192aae41a8b049553408453d4aa7a01e0e72419c4a310021ff43f6900f084a20cc1cd4aa38b822a8a552d05b07392a8e10d82bf03dd2a8614d8294953b1704132821703d905ce0b081b102e616ba54dc01500b12a5e1d98a8f89521292546c02914cd2a2615d80fa8e7b1cf43e84a85802a0fc48734a8187d60f3253ec5bf07de0f3253dc1f9037529e62549045094529de00a90e694cf16fc5334a758576076a538c75501f51de63bc837294d70f743db4a6981be0a52533c3ef079d299612683bc94b310d425483b2946f10f44da4a1f8a16129a50dc3910b7127be1e984a921cd27b60fc909e93d319a42eb81d8920f0f4c48390e693bb0f641de49d987be0ef24e8c3e31b29271e0d7811518fd202e40585b0936711ac2129013077d25d61d783b307a612a44b9c3bd12df41842514963823e256607c875720d9242638d87a90529241e25484a2920b0bb416848f98c821b2c36486f30db60e3a458c2a5041e07322afc29501be128a1a0c55f06820302457c85510f744b436a48798b8e099410681ec90e311ac802486d85361962433c3db0779218e249886290cb1b7c316480d901a0f32431c28f21e1218621e885989660e82427c205037521360f981ba908b10a425e846307a120fe28e83cd079e118c25e842921761f1241ed04b0f0920de151882890670f4c23183cc905b096c31786288fcb12cc3f2482b817a405439c808290530a54413d023037d2096808839c90470e4487a48218546402240fc29b0486073a40ed09d109619a240dc5c521e9205e40c8882902b1b34317860c90271e7c38f481180360eca407c43d07411f5601383930fa9203623184249017412c25148058036073a3fbc42507a610d41d747f58e1e1f9e7fe83bc8fcb128c82a83a08f870e4c3e147e187e2008c02b47df888610923ebc42520220e6a3eac01722651f1e21e839c8f8b147425347c3804e44ca3e0c46b077d1ede33584a70dbe142c365418f8dfa063a3b1c763017d1e5600a87948d2b1bfc34a46938dfe1a4a0b8c1a902e11ba637d86e88dd71bec37546e58df61b92373c6fb0dcd031e0d680c68d231bfc34846d38dfa1b4a066c1ad019904960d581248dab1bf436a46d78dfa1b5a31ac7010c691de640d877880031edc00047ab8f6e1eaa3adc7b70eb51d4e3db87528e7b1edc39e47358f6e1cd23b5c80f0ed51d6640787588ea3203c3a8473b901e1cea399c80f0e651e7e422879e8f7f216440547bd90b21f822fcc8710bf11ee6438880c8f5f21c43fa4769907a1da23a7c83d0e9d1eb642688368e73213439c479d90c620b2398c8630e611e66430882a8bf320cc2fc45b1904e16c22c8c81d0b211e4e40b85908f1b20542c8478b902616423bdc8110b210dce3e083728e3f1efc1b940018e3e00023bac709020e2eaa3b9c391207106460d381908327069c0c940cb835a032a0cac1a70329054e0da8152819306d406440438032010a025c1b300950ec600d83b0808b06b4022436f87220dba3b8c017214103560da80d4819f06d406740d3836a034a1d7c391075d03460da80d082eb06c40ba442f872a10ba0d1c1af0345067e0d7819e875b0e441d643b387220eca1d5c39107550f3e1c983ce879b0e4c1e6412f836604ba094c1b3025104ae0d9812a885b0e542164431872a10c234fc7070d3d06760d7819c834306bc0d046f78e061bda36ec7050db91d8686f81028ebb041c3de474b8b8e3fca3a4c3730b22436c3e147478b621f1c40f47418f720dca39fc3730f8a1f0a262c5b12036209c411880f109a201443284c5094d091e26482468e5310f480e46ab84b60902354c87b0f391a1e22b82588bc33ff43bf452185560a62274c2ff071b090c11f42478a3641920bcc0691ff5056e18c82408207041c38487030b561664312847d072a040c10485ab0e06041c38486250b3211f40bc8103071a3fcc1238cf702b6340a1c6c7050e0614bc32186c282b716ac38181070e1218942cc847d1fe6118c1ca810319de0e3411f817902b6035c27488630faa0eec1ef83d917fa22c4675438d85fe041c383870319f617cc80d85b10556208434388630e51091e0bc81071fe6040c0ad80d70b561c0c38486250b32189c23e839504b6091c1c68d271a6614842f081d70f16218c27445e183f6080c6688907180913a63d287ff104213a2290c703020e1c24313810304b60bfc81b82ab0f790e3638181070e121894313838d020513a62d88103020e1c0c38386ab0d52142c14c84a7055612f4343427d85360a5a0adc1070e0e1c0c2d38599070e0dec16684db0d0d040e08387030e123fcc081862508c633bc382870302b60efc3ea88630f4a1ffc25384a30a1609f414b82ff07521b1c681427d89521c1c382829b0cb9040e0bc85ab0e06041c38486250b32189c23e825b08c6091c08185e104f9040e2d58703020e1c2431285990c4e11f40bc824704b6))))) (q (q (q (ReplayFast.packedGroup 6 0x40c1c986d1021219843a581030726044428585d1017e18340848661035a1d2c08181110b9e0f4c1c583871a96340c2d887f10096082c119846307ca444c63843e5886a0d2c367404b97ca0e4c2e880bf0ace0f4c08386f9156215041f28c170046004c02543e5899e423427985d707ca206484f81d911060d4c370460d820e1c1438185b90d8e190c17f83190c1a1d9467f46d1820e43d46ad41ad82221d2c2e7838b070e08b4558854102060e4c2e880bf0ace04241e98107035a008c1e785b90dc61b4400a87950e5a003a368c74b0b9e0e2c1c3822d0bae174438485ab0b42116c3688a90835b2ac42e880bf09e6175c38486f90b560e2c06988dd035a122c3c58819225a220c37583690da91b8e3208d5a8dc3198c374460f8c861372225c02108951836331901a8897004c108805a8753004c5e541118212041c088860f1ab509f61c985b88223174408483d30b9e1984088844b160a20d4306843504fa1b42105c10707160e1c1054111821219842eb85d107a6173c08884350c160ea4368c10917ae1b3e6a5843d1a35198608385f51a96183e081850d872643d20a7c74b1a05044608885d10bae0f4c2e781070e1216ac2d0838b070e40942d890450fe21084231814f08b6040c548820b879a008c5c9414f951e053a088c3d30b561684088850d08b504460848d4b0bae17441e985cf020e1c24548902504fa41145b58d0907c6302401183cf097a1c1c38284a1095241ea084c3d30e1216ac2d085990d42082c05f8aab0be6042435281110a1a116c2988b968a1b053c16ed025208a2a3a0a7c5ab0b42439c1d5801908bd0446084820b017e1a9435087090e0e27ac0848aab0c16082c05f86a50d421c242d08599022204c429b884117662b42088c5cf07a6082c21a81091556182c2eb83a9017e04442b986e11a1a02fc35286a1020e1c2438387030b320dec31f867f0206215c26b81a3149d044655585cf07a6082c21a81090c16175c1d482dd0a1a13cc24186cf0df21e2c08890ab029d14365ef843d17c10b7616e8cae87531c241d78a8304fa298a0a7c5a10d4216641e9820b155602fc08486a50d9e1b442eb8531086a173c384850d13be09f40b8844908863422088caab02121b3c27986f909061dec89188190bae182c21a820b017e1a9435083d30b9e1c242d385a10b320444298850d108209f40a78d0d149e1b8c3308191176a03ac26e411190ba1a842d085990cbe1a4417185310e120e1c1c0850d15a244945864109955617cc10580bf0d420f4c2e787090e0e1c1437c85a10b32112c5e984f30a622f241d4856710de2c145b68131106a18343078435090614fc13e81090cbe0ca44f3814f0222295a194c1a9065201f486b41118df2069c1aa90f682131c2438285a10d4216642988bc90a7e21bc09880bf0ace1c1c5e986f90b4e343437186630cc22cf45de84dd01d60424088896d14ae06ac0c8870d0b212aae10583d31a7617dc56c844b03e62aaa56ccd3b0bee082c05f86a515b2175c5554b99897a129a56cc6a10e121c1c4f5c5a10b3214c45e3420b841617544f58ad30c0a17dc3b0874b04b61dd4231909f18a22b5e03489b495a717dc555c7610e96096c84f8cfa93d7174410586a10e0e1c142d085990a62146c5e644899556184a13ec339075d082e2e885d50e0e1c142d585a11a7617cc1058d0908b609f45d1860908922b5c61b84cf20b206ec12a8cd884fb34ec350860501761a9442b8b98841734ec2f98be10ba2122435083d30b9e1c1c38186f90b5616842cc827d0c0e1b3c368860515a617c456c80bb204a082c22f8531208a12a40368091179e27ac28f851502e2128c85584e70f1509f669d85f30ba21a841e985cf0e0e1c142d085991562133c58287ab106a14c45e683a906720ebc21a861304862eb413e81ce86730e2c1c3833884170e441054ad39a7617cc35087070b42166435286070a622b4c8128a83208a2a3c8734bd782062f561c9810721e9012e02583ce97a307ec0eb4ab187a61c1c382844b0baa17445584bcb8422072a5e2c51b00ca1c525d6c38b070e2eb25becb7d052d2f0e390868e977f07ec0dd8bb9a126075a5dbd08d10612ece11b8760961707cc5854bb180460b9a5d7c1ef0e412eb63a5822c92df25bc1df4a1f943e10ca5d5c1070e121c0c23c862497531ea414c4ba780ce1c6a5d2c023079d012e1c3800f00b604040254ba1a23a0e7a5cec15d001d2e56011800e972344b43c54b8f8caa12a48534b8b8a36129a5c4c67916f5082e1c583870762082c8734b819a060adc6af482b80c220aa5bfc4d70d052df681f84a496f70e1c1bd82d096f306ec5bbd02b0efd2dc680081d896df08445b44b6b9a6e348c1ec8d0896d300840f64b6189961f925acc3d916b12d7e8a283ba96b30eec55387d296af0f6488f4b5580360eba1b1c02903e106861b181a096a3140427c83ca969f314c62a85ae9697102c2cb84dc9693084c57b81ef039a0bac1af82d0968b3224643838e968713344b14b41899a128a59dc2ab03dd2cde15b81d8966b0aec0ec4b2f8b7616e2595d019164f0ae414c4b23a0da1da40a34b1f866e0a041c74b1d8b8a0f3258cc26d21792c5e15b81d496270adc14a4b11892e43c2587c443087a385a585c29b03992c0615b8aff83b22a860f98aa103992bde2e08af695fb) (ReplayFast.packedGroup 6 0x118c3124109829a040c08387090e0e17ac5b981091aa50f160a7803d02f6053408187090e0e1c142d585a1008e354c33083c516e62e345c3845f0c0e095455f43c5829a040c01e80eb0e0e16ac2d385a107160e1c1f8812d182e101422f80d512ae23ec01683c4880b053c27981f3078903d63ab80f4829f00f419c814f0b56168422d801902060e4c0868107001e43d40818047029a043408383c503e61cb41b743c582f6101c2fa814d0ec21d2c12d909f1a05053e01e817b029a040c08387090e0e1c145cf8ba30c0e0f24673814f0bda17ac02381f307a6252c68d414f829a05ec01e87090e0e2e7c1e48ce70e0a2e8c3038103078a0d2c68d8d530cc2252c0fd814e879300f407581030726041c383838706f616e432182d1164a1d2c39043c5871600f438380eb029a040c1c9810d020e0e1c1bd823515260dbc2dc864305a22ebc592436f9aa6305c1028ce6867305ec38487070b5616841c5838108be0964531432b82f60534622824519cd06b6384893911c22b143cb8a60831f011c19c4159930a03b4489403d884203ac1c3837b05a2040c086810701d616642d384dd07a2118c01e840702f617d40a6870517ae357c266866316661d8c3028159136906364e78a3b02662d320acc14d080e01a46384157882a1c7205fc319047d02ee14d8638811b0bfc14b408b8e0a1c0c0ac81570d8d01062fa871c807b03ac2cc837b226a068c2d585a102f602ec22f806d007a0534381818f008202340458916811b01040c785ab0b4205ec05d845f00da02fc01e8607029a1c0c37c81ab05d213dc0c681ad0312062c195808d065a15340b8871921560dcc318878a811b266c04688c68657101c034817b0dda17d405389b4835b01b4045898e831b01040c785ab0b4205ec05d845f00da02fc01e86070e0606344fd898f011a0cb42a688d902e20114393876e831b13dc17485ab0b4205ec05d845f00da02fc07580ed01de0634195808d035a01143a290d90d22197c5bd41ad8e06240c5c481ac865716ac2d0817b0176117c03680bf007a181c0a687031336022e196854d02e21c6443a86d4808316ac2d0817b0176116c1cb845f00da02fc01e860701d61c1c38287030122022c4fd893b11c603b40778041031a2b3c5608b89074619520c7c5a1070204c487c81310e0616842cc853303c60bfc0c7840700d605ec37680eb0bea040c08681070b4e166432f84dd07a2118c2128b2b0fdd063e2d081310b3214cc01e814d080e1c0c28e89e512d20ba427b818e835b06b4081417b820605345ea8d5a81771bb405d414d820605343838709020e17b41c585eb07ea0e1c0bd874b045505ee1b785a10d42101c2cc85310a36040c0a68ab91fee1d742d585a1008e116c203817b0656101421e8d0d056e33aa0bdc5ab0b42040c0a6804708b61c2408387070bd60fd42f6840707161d8411b80d302f618e44f581c5012d0dbe0a68709020e1c1c2f681f315a6101a1a7c20303ad0536203814d0a3617dc08387090e0618941e28c62829b0d3c330836f0b421a842cc8531080e146c0a6434f869e0f22210c1070e0e1c1431f8b8e8793101c2fb81070e121c0c3128463080e3fe482487ed095210a42108069086a0ecc55843c588c605e21b7c5a10d42166429884070bee0d3c1b78c3f00ca041c3848703211e18921b7c5ab0b42117c20385f7078a27ac82484a906dd0f160bd8bb306550d3e28d8406841710a42318b9907a10536384870707160e1c8848011002e2e145c182350ba6239a086c1030052009c56c8a73005231442d5838b0046034c2cc837b004e068c08387090e0e0e1c16a8cff021a0f241e285eb041633dc330814d0be21a3c33184fe821b29cc014838706f6009c16a81070e121c1c08685ed13e20d3a086c029070e008c1c58233021a1dd2539c1070e121c1c53985eb13e2040a539c10315a227c61e18774926727c453980ef1265236e4fb8a99014e236a568c1d1004e2b4456ccad907921dd2568c38b070e07440118233004e101c1bd82d517860e2c1c3838106f635345a28d510bea0aec568434f99ee0d3c67f4b6d87a60eea5b5d00b14f5101e3a58406967b190c0d64ad98e0e1c0c1c3837b059a1a0a203c10702060e4c20390f51a95101e56c81070e121c0c2038626961b135c1674407820633cc12d8ff70b421a842cc8531161a350c15b8406961b1c1c3818b7e95b333cc64282b51a7617cc568c1070e121c0c313825b2086076a563cb670266278a558c5ab0b4e16842cc8c67087a2d3a555d06b016d1b3e3678d5a94c7279c5cf432b8e0a02ec5cd86a7065505ee384870502f527ae1c5838707020dec4f58443185a10f44f5cd11087e30fa4f3c7070e0a2e8c3038ac692db01ac21448f1805207ba46ed02510df406414a47958f0e0e7a396c3f10f2a1cb41e74857894a1ff4822900f204a180c1d045d58baa06ea420c8f1073d1d9612d823c8ddb02fc302803c8dc700940f646e1a04206fa368c457085d1986081810982122f546ad8d4b0bea012c1e986610da21d2c37646d1820e009c1e784d70e962e02330d025208a133c3d5909d1096041c14a86611932009c1e784bd09ae19a46af466185361c1c382865d0cae12a431f84a3099a357a306c0690e3513ce12a8017039506b6083827c829b173c105814c82230ae440e404b8212)) (q (ReplayFast.packedGroup 6 0x94c1278a1784ce067a4fdc2530b82084c11b8af703d6000c1ab81cd05d6067a47dc25511f527c6249861b047a093c87842f185e2067a47dc8fb047920f62ad883c93d718fc85b49e784aa1182360c5790d821bda4f2c36506ba0902281c5070a060ec24e7c35f0d1d266e31189918c821b2a4abc01b12ad20f61e2883d0db9160e2c183610ded23e647c842e8c4b18943168287850e43c24c7c575035a13ec27c83b080a301442be83b109f206b247cc01b11f124ee56a84308e8f10bc21983cd07a216062ba8746834316040d048fb84d608fc00b825509e623ec49d81ce92e30c6431186c692d72e4436a49618a3612924abc23f047a072c0e78929065e255a49dc32f1275256e2e2862882cb0c640b2495786b224ee141819e8abb157406049398f920e7a494c1cf05e6072a48bc0130442072a489c01304420732481c3e3073923ee12a801709e60bcc0e748f996aa0af421845ab805216aa473c01304222382471c557035923860e583370399236626b8118918f00a41e8486384a608fa41ec335047d20d61348774905f1cd43e847e987b60e721b1c5cd06c51f562d785dc8e5b146c396479b87b20e7a3cbc5c121e91dd6120833104791dbe130828d04791d8e134823c8ec30c440af875d867a08fa3a5c5c70c591d1e27d80fe8e5b10a4390d0bb094d1c2613481ec8e0f09a40ad4705862608fa0aac33302aa43e21f6c45507da06b2376c5cd005207b4176824106ae16163768240857f0afc0cf435b84d2171c2c285a706b6068c11e802503e207b415f86e48b0b16142c3862c8e07095c11f46f984b608e2376c23d0dcb0a24198819e8d9f171c0f6468f86ae0902332c24f0479198e18a819e8cc331d45f88649836a06cc01080130422015231cc63107410e062e483808c634154252460b89964192304c1f903ae17c655487888bbf06d40d781b312b622e405389288b5f1f6c41745ab8b9a0f322d3c2690481168607d83bf0b331d6c3ee44ff803e44ca220c5c30dde19fa21cc6270c5a218c0f644219fea3ff41de866503b1101e15a8b70850b0a1411e42798c0e09e2202c5bb21e90f96171869084f309e431a43c98afe0d8433d86f6878b0cfc36e438f840617745db81d8871714240954387a1e21b742ef90f48703009c26b83d086f724c453780dd1321046e32485b8822f045c004811a86df190c85b433984360b040f7403d807a2c7a195c03d11f105ce01e817281ff00f407f4051807a014215ec03d21c106b601e85ae833f00f41c7418f89920ee20bdc17f0572285a0a7c50b0f35053621a810388c610ba01ec03d020504be0f981d4825b0bfc120410d854622b2084cac714a5041e09a89c481ab018438d40bb95ce2ba43528ae4811706fc41e84a481132cfc1cf403d975600f2023c1f3039900f62038103029a05ec2fa803d17ae32640238435029e1f0c663804b80d6147438a4047807a05345eb8c990206101c02582bd008e1f5404485a107020954086404782062f5c0a6804b0d9e011c0bd8d5307ca305c20385f507160e1c673823506de022c3be884e81171c24382808a80972f5c0a68107009605ec05d80d51a35041e5eb8109017605345eb83d31a3605ec06ac4070bea447a05dcbd7029a040c383838b070e011c1a58d53182e02ec3a58d030466080c54940bb82060d2c1c58387008e02ec04480d50486041c0e5410da1f2026a083c74b046503565eb814d020605ec0238d53080e17d458288350c22174c267908d17ae05343b0874b04b6075c68140bb82f62f5c0a68103008e0d2c20385f50e121c141c5838719ce08d41b78a91152a181c3a3408997ae05ec0a681030b56169c1c58387033e022405d8d1b008e0d2c541801b031e0354096812f065606b205dc40717ae05340448c4500ca067c0bd85f5020e1c24383838b070e0e041bd80bb218e004c60b810d08c610943f4900f073a2bbc1e983c8821b040c086810707a212f43f240bb97ae05340448c45033e05ec081870907160e040db824504b20ce4562804b12962af41e285d307ea354a044c19f17ae053400c8011002e346c6738089078a012c1ce87d120b202ec0de404b97ae053408387090e0e0f4c02583c98bd6354a1e2cbd7029a041c384870703e617b41b74089829a2f5c00b8ce70022305c00c8d1b227a067c0bd87090e0e1c145d18b9f12ae04b4084860701120f4c47d802d1295067e5eb814d080e1b3c00c82bc829f16ac2d0845f0032116a096c7090e0e298a045c60b0c122ab201ec10307261c1c38280eb007a053c096808b033e2f02045c12d029e05ec045803d01d6040c1c987090e0e18140cf8bba825b022c01e80eb02f6053408185a7070e0f940968c17023e1c24383870512d618144b8414f899a13040a684bd029e05ec04586ed0ad6101c22084390df2206444186e4829f2f941e28be28117101c0bd85f502060434083814f011612f41e88463078a0f2456b8c6c8793133404543c5820e1c1c38190dc81170434075814f0b5616841e2845f08b6022c01e8103020e1c1c2d38599070e0dec59e84dd05a20f3c5248b3107e203b40968960833f041c2d385990c1e16e2045c59906f6067c0458772878b0f240a7c14f007a101c0bd85f5029a041c38487070e0616ac2d083c508b6346c5cf89e702120f4c12a8c4500ca0e743e587ed084a) (q (ReplayFast.packedGroup 6 0x23260da81af014602b446449438b52166c1c281b5035e0de42858a0d139201840338c41183e2a1c26e82d11836133415c8942950f06bc0d881b301ae057c17f9031184e0094536c113210a04524e4ca0d0b3606bc0d883790a1630646348063189614bc37b88ed01ae057c17f89c914da18b2476cc690b52166c1c281b503620de426e8c4705a2133415c88ec94db09a48188c4e941b166c1bc850b04b6233c60c8c6900c6312c29782410dee0bfc31689c98b8216fc6279051134926be26484cb192126ae1ca820891eb06d40d781b1036623d24d2cc2f00c2315a4cfc4cb056a4102467c1b5035e02ac05780a1119d25461e9894f83e617ba47ac15900de22e2039c1b5036201cc47a806f139123b6476806f135d250e3238b288f2b008c2d481b50b5a06cc200879500b9237e54f80a311bd24e60fc894a926b32941ed8bf492430a8c413c827052d243e1ed81c491ef0ad40ed48e9a04e3242460c5a90b3616b42d184b3169d22de2598c2a8f2b0e141c48235004208b20e2c1b5036206cc47481c5118222dc06e8ad911ed064e2b9835503250a4e19686d4838b06cc14981b1121e23a40e280170f2923362d4859b0b9617342704795870a0dfc56c894f01c20aa44a14293838a004400b88e9000a000c149879517fe047c63e88cd054606cc0d7811305562422466c003000a06bc3ca88e9038a004400b82930b52166c1c2837f0b5a168c15482a3141a027c5a74795838a000c002801700220a4c3ca80db119a00b44908bed070a06bc1bf809f055228323cac003000a071400b80110f2924860da81b100021c2c55287d1204210d41cf809901be090c0df48cd85262bbc3cac1b105260e141bf82a905462692149c385035e06c41c481b317ee047c0168c7502260a4c4be8995045607743ca899e852706cc0d78bf7023e31d4089802d070a0e2406d829314da283411581dd15ba1e560528c4c85270e141bf82a8838b23a41c281b5035e06c41bf838906f230ac5738293119a25f449c89f501b62bbc50681c518450a4e57388e9185600141c281b5035e06c41bf838906f20a4c17f893502be230456a8c1f12722fa409e801312a21c2a149cae711d230ac0da81b11356230449080dd05261e543d449ab95ce23a4615838506fe0e241bc8ad712722b446138a8713562b541558be903aa004c3c4895192a2308a568cae7127223a46158385036a0dfc1c4837903662b4c5f4864900ba308c5778ad103ba26aa569cae715aa24841498ad30f512c26837829892a3403c810839f01be06f2149c0db052524e60da81b303e600b402e8be8926b00140d781b105fe04cc0af8c1e92432a1c00280030b52166c0da81af03660aac0898c1b124207cc02e81ef17d2172c2e68c4109c230bc26888b9005a2542490c003000a06cc0d782ab0226306c49a8a8711d230ac4908211038a2fa408f803b12861cc40708938924306cc0d788e918560e140da837f07120de46118aef116e248456c894f01c206f43c28ad395a61c6a577c0dd01b6022249ac1af036627d4076893495d31a5c2f74a87950e2b9e0d988e918562b64259894e95b316a42d184ba950f2b640da81b300ba2fa447485a90b460374573802d150d2b9e2d481b50b4612ec47b4ad9984e001400181af03662b641558113056a306a56cc1f3036a06bc0d98ad9116e248456b88e918560e141bf838906f22b9c5f48013184607543c887890f0e40841cf80e103792b9e01d910503a92b660f988e9185616a41c2837f0b460e241bc80dd01b6022461181c509762c2256ac02b11d230ac1c281b503620e240d988c1121e00b44ca8ad104b626ac15581dd0456309c0e281d5134a1e4406f8794935706cc0d8890f035e25f40028003022626ac0768c1a95a306c40d7897d036a2b4446048e9800a000c1c281b5035e06c41c481b30036005400c8be911d223044be890f023e00b460d8995022608ac0ee8ad195ae267a474c01500322fa447481f315a123a600a801917d2006c0028003070a06d40d7837f071206cc56a811f01b6306c08982a911d22834536822b03ba2b7456bc0a518312b5600a801917d206d40d781b3116e248401d87310e1e2b4e04f8c1895a3006400d8ad115a60de41c4838506fe308c0d982a90546250a569c385036a0dfc06d802d055223a2568c38506fe06cc49a80db055229b2543c4bb150d01ce0da81b100e201cc4604acf87c60f646014ac585e60bac0f74ac18aea14ca55fc51f094d03060af8555018123461fa80230799127602a805b093a054a45cc8d101da22e227dc05b00aa13ec24e81ac957b09fc24680fc8b2b16dc32a865906760bcc0cf44e385d213dc09291550195137e271859509bd271e052835103291e36005800d0726271a21dc5b7000e0a9c32b833f039d10de21b843b0f192ae61c883950ab6116a558c2ed0506077411945878b0e068a556c51f09490e9622b83a49533128c54ad055073d2a4e2e680290b560f4427d840a9523172c8614a838e5e00e2539c025058a07c2537c4cb094521e63a987d08193171c010801304220ea45b78879039a09b4064803c94c7084400980210b822bdc0e683a905eb07bc1af82eb00790326010801301920bd40e6444b84aa08fa064c0550192112a530c40b079d29262a986dc8873171c21c49fb849e27ea51dc23f0482) (ReplayFast.packedGroup 6 0x2db622b80190da210c415e83ae969f188c3654b45843a17040f7805b0bde0bbc1c54b3f81c20e820a7c7c90f9a3ff482283bb029e129259ec28104b12cce00483cd07a20f4c25e8a98961b1c5c2524a61961a2982598c3d914c92ca620286f68abb02442ae4b2580ce000258fc4b7097206b258ed10b0b022c72586c3cf09220f42577c33705512b9e32186ca95bb2afc28f90c895b341b43a7901901d22b5e09d829695ab0fc45d24151800a054404d4ad38fa2201c2598a6d8c0210541d0499f854624960df84e989d20a5a46fc39d08220eea1d8c391076123063a78782894316f450d43a7800a0252039c5a30b3601cc2988533036a06bc0d885ad0632057c002808b012a116c03985a30b3614cc29880bf011606d40d88771035e0c640af80d704860e9c0348c47189a20dc15a82b9189e028c63443a7990633541518829056a0ae46788d3f0147172c411408b811601840348c32811731740328c1880e716a42d1850b0146118c21588c111be12a403984a50ffe3ff425d8b6d075d01ce28580a30856230446f84a908c60e541c2837f07120de40018005133e022c1d3801500e6128426589af17e208241ef8b448e231c443ff48df814610ac04583b3014610ac045881106f20e240da81b100860e141bf88df184623040d781b30a16000c002822d02be0bfc15182970f52412c25384bd0996045460d48df811606d40d880431182142c4928003000a237a4cfc1af03662b5408a48df835e06c40d9822d02be0bfc53688de924b028c21583b301151a2612281ba8117249446083b5014610ac2d4859b036a06bc0d885ad0b46142c3448099012a00441218005080601cc0458ccd169e019c650815f05fe2482045c24307b62fdc259808a89430efc83084a0924b028c2158689116f06d40d8801701291a262cd80a311820ed423185a9070a0de4285822d124a057406b824109b6096c311862104d222dc16684a50ffe3fd44cf88ed0c7e1a224cfcc1b11ee309a492c22d076a16a42cd81b5035e06c40d9815f05fe2b5c60c8c2b15a6136c60d84cb133e410445c8c27124a02841348a0095a706bc0d98ad295af08b40d881af02be0bfc2d4859b0b5a168c0d98061169e237c569cad30556045c56ac4bd20c92b4e11681b1035e057c17f82990f52412c30048df80c20ed42d4859b09b6311c26588f52081230605188df08f2269245bc8c100c222da46fc0a311be250e23c8c5691bf028c21581b1036a025400b8005008606bc285806708f234146678ca50966057c17f82a316f9022e151808a90b30e140d783790366009c0898b0d022908b6116806100ce307a116cc1900c6312a051c42f086a028c0da81b1045a31840308c3900862164685422d814606d40d885ad0712142c116804321e2237c60c8c6500c6312c2978c6f0be6427426790251fea1eac82284a7097a250c54f8c4e9287250c568c1db0532272612d812c928706bc0d982ab056a045c62348df814616b41c4822d21e206d40d88043035e06cc285806100ce233c61e8c1f0a5e310c2f9909d204a3fd482284a7097a2a7c61381db05560ad408b8c1a90b321643e6904510af142c300c4b3094908b621784350146142c300885700c230ac116839d0f9a411445b84a4845b0e140da838903660f4c1ec83e3185e2fa42d5802300ba015c009822c90af10bc21a85a90b3616b42d18b4f10ae23041d048578f9a411446084a48c0310bc21a80a30b52166c0da81b10b5a168c0d9850b0ee218045a78c65189a215c46d88df129607cc1028bed0f2a015246fc5a30b5a166c2d48b4f07a60f8c4a18bec91b7168c2d6859b0b522d3c036801108162fb41f181c490af168c2d6859b0b522d3c46088568c03233c0da81b10ee2028c2d6838921e210bc21a860119be343c46d839d0f923fd45e88a9f19f1236e68783d307c6250c6074601919e019c0da81b10ee2028c2d6838921e210bc21a850b153e2b4446f85f30c0234042978c9c8c03028c1c283890b5a43c454f822d00ce236c30048df960a409480790451732272246dc3950b52166c0da81af0a5e19042dc836f197e326c2e284d903f6329426488da8c0317cc46781b506fe168c36e8ce517a207ec3c488df204218040dd4ad1999a3284674852f03f60a2c68c4a9f8b8e09a431449c9873a0f4c4a18acf0b8a0f2a4a1c1b5036600443ca805691db0184476407380e60712051c5bb072a26ac4e48a15128610bc21a90f5014523262f985b08147168c2cd85350a1606d40d88043014606bc4648a9f02be0bfc15c8c8b192e17cc2624a9f8b52166c26e800907a20ae463e8c7f135e1f92464c5a30b3606d40d880430b5216b44648b4f188e2a1e26687e4947b13348204a15870a0de416849c993560e542d4859b035e168c0d98a150556272250ac11711d6136406b85bf21ea14d24e4c9ab072a166c1c285a306f227240d781b10366142c50685c1004a43d408a8535097a18dc0af4a0d870a0de416749c981ae14d43cb82ce814716a42cd8385035e06c41bc81b318d2019c65f80a301ae057c17f88eb05560b3c8208025097a0452475c113022e009c26c40a38b52166c1c281b5035e0de40d984dd05a23244464892511d6028c45c80f1116524960da81af0366027c07988b891d706bc0d9892501e228f2464c1b5035e2324475809f1429)))) (q (q (ReplayFast.packedGroup 6 0xd2450c85e903c504de0d78109026606d4469889b0642179406381a5036204dc4fc802d04f60b941b581e30382293c380848d0a8a0d0c50c85e914a2174c0b580cd15fa1d122a2c2e504f600b41b9803f0ad907060da81af11a6069430b8619147e280c24081c1068a2f6c38f436b8bca0b940da81af0266234c13d802d0642069437d83490e7e0dcc0b58885007e03342c586ea826f06bc0848133036a234c44d85e5018e06940d88545026e0dac16d82e905c228645288a111702293c24685e903c617ec32f8675148e15ac37488831032193c42445fb835e04cc0da88d3064216a41c2864f0d3e212452985cf0daa21cc4218abc8bd316a42cd838506f219cc2b7cb290d3d04de0848133035e226c09b80c7036215bc1a283430692280c50c81e303ba186452785e914a6188c50686ef1ab217ec30284330e2a351a2f4c37f0b4617a436e456f821204cc2a281b5035e234c06381a503620dfc2d1869304e609fc5018a4f0cda186c30c8a35147e078c4c8848b0ade1b743758849102d1a4e0848133035e1aa450885e5034a1514190873f10ee1a4c32986d381ba2912354c10901b61792349c109064204cc06381af10921a4636a8a528cdb16b41c485e721e1181e017848b0adb05ac0664545835e1c0437f8a4f17022942084c5e5036204244f185450c9e19344d380df13a915162d1837f036204244f186dd035e261c1a385e50b5a0e244f0854521e2277c2b68301036206d4462827f05d21bfc0d78987034a1d043548607014a029c4d0862313a5181e0d8889104ba26842f4c61f21e915b60d8810913c6168c1bf89910db915160d885a306fe1b7432088910d9606362cd837904122ca2084c1af0362261c1a381b5118a179436683230212278417484f70ada1b1c0c685cf0a8a09cc13f89a10c32277a2a2c4f705d21bf40d28606831b0ba437e81b1036a23140d285ad071243c44ef827f091a1cfc8548877018e1b4c0d883890b5a43c44ef85d1139621dc0d780c70c0a063436a85a9036216b42d1854513aa0e8c22d8589080115b637e81b1036a23140d78987018e166c0d285ad07120de42b686f703c615cc2f485cf21e2277c13f8af48c0f1cfc42f86948bd306bc0d889870ae61bac57e887e8adb1bf40d881b5118a031c0d781a50cbe15b42e7869310a6217c867873f04e609fc4d089df0c321b9c0f1456d8cbe1bf40d881b5118a06942d6838921e22dfc4ef410986461bf436681af0362261c1a381b5118a179406385a9070a06942d6838902121b1c0f1856d21e21a7c4ef865f04fe1b9c43e8885225a1cfc36a82e10a8a269c32889d48adb031c6ac81b1036a23140d789870ada277c3028607031a26643368c15005e00b44e585e9132d19b60da85ad0b4606cc33686910bd20ffc84b80548d2306d41bf83890366017402b82250fc519b600f8c6f02fe325a2b6c1b1036a23140d98b810bc6265c28cc05d005a3052084c6cd0b360de408486f70a23190436441098d9a06bc0d889870bca031c0d9866d0ce619c44d8811701da1b2464b40c78b360de435080c70dee042433986710a3e0c340d781b30b460dfc35086dd036a06940d885ad071228a44798b67137e25345ae8b150dfa153419684eb0ada0b6c1a6869721e22d8c13f848d0e91042606385a306fe1a8436e81af03620424288814102761ab44c645118d42166c1bc86f70cbe06d40d889150a22243409a88bf091a12044e086171371144642d84f705d2168c1bf86a10dba041c37e85190a220694348491f836a06bc465827f145524560d781b1145a04d44e14107835e06c4083490d836a06bc465848d090228ac30b8a2290b706bc0d881b3121a04d448f46919032217434841098d42166c1bc80c70dee197c2d1837f0dba06d40d781a50b5a0e240d9810921e224545c28a2911e62d9c4a68b6516c61bf419682e909ee09fc42d8b750e7e060c022c16b00892e160da81af034a0c1418585e50266294452988d3170a293a48ac1b5034a06c40d989bf13c62784462891513be0c141858b858dfa0ba427b8b7f84fe2d1e39f885b90be1a42084c6a10b360de406386f70cbe168c1bf86dd0b9e0c3408448498266153452945e5835e06c40d9892b02662452084c1b5035e06940d881b3145223cc5b389bf129a2d9437e854d05d213dc349885b10ba210c55e8b630c2e2d4c2b884811031031e2d1837f0d421b740da81af034a06c42d683890366078c37d810916fe28a44798b67137e25342b9854d09ca09fc13d827316c629fc05d90f10bca179c30d8b65168e2d4c27b802f0916029c3c9872702d6031a272c1b1137e168c1bf86a10dba2d9c2a6832d035e28a42b98355036625340da88f30df606942d6838909ca1cfc442885f215a197c4248b6321e2173c5c28b650bc62d1c24584f50e912e160d9894d170713dc34a4849834a1cfc42481b3129a06d447985a9070a123455e87490b9e13dc34f8b6489cb06bc514857306aa06cc4a681b511e61bec2d48385034a0b9416d82e905c229fc58a8b65160e2e045b1848d17061a7c328865f0cea2d6c8568b5d09ca205a5c1c5cf0bd203f45a3884709ea20625c0c5ad07121794878471f81961c9c38f4109835e06c435986a702112dfe0d781b10d4a041e0838a2e96f706d40d8837f0712096400c809496e732ac60f84431971) (ReplayFast.packedGroup 6 0x1e4c3938843019a18d480a8739030226340c1c11b02ee25e406f8982830309e43028084826f16a42d6802b1046102a099c1b1036a06bc45e85a9070a16ec2e285c70b86187c30e869f12ee26044c580a918d2315c6308c4f0ba2174c210870e821306c40d788890366242c27584f7130a0d0c4c54107836200fc016813b028206bc2b289810ace078c444861d020e0c8c18e898d023625e2083c02d007e050409d81af0362159c0f185651302188c4bb83450366242c4448563130a0d0c4c582e9036a22f40658989091a09fc0a180c7034a42a42e8897d078204dc69880fda0060ee2065c03f005a04ec0a081af0362032c2b3856503c6185c4c040cb807e00b40a0813b01fa032c0d781b1111216b41c490f102da263419185410dfa031c0d2896a81fb06bc0d981b1121613d427b897d0212262a065c02d035e00fc0a0813b036222242d6838921e205b44c683230dfa06d445e81b31216031c0d2858b0902122c4c0897d0c2e186c08481e312ee262c1a4827305d22bd2016c03f018e06d40d781a503620dfc2d685a30712216c016889512f6232c0c080cb122a0ba407e858b091a12042458a2b1446288430b861b070e078c4ff810706a609cc1968af481fb00fc42d80cb122a13dc0d281af036200b44bd8543030203f40f18567103221d444180c706fe168c4c886eb0dba0da436a810681fb060401f885b0196245427b81af036200b44bd8543034a060c40c885d05d216b41c480fd21e2173c34a40fd835e00b407e8a23030200fc42d80cb122a13dc0d8897b0a8606940c1859116ea1dec3fd8819108e04e40da88cb0b5216b4515891f026618d43038185144200ac20483b5008211ba07ec181007e216c065891509ee06bc0d8802d12f6150c0d281830b222dd440c8847027206d446585a9070a16b41c486170c4628ac48f813301fa181c2e98a2113e60614015840904661c6c1b187a90a4106165ba856c830700fc0d7802d0aca288c0b7c623048104de37785a90b361362099c5cf005a06bc01f885b0196245427b82e9036225ec2a18895018e05b4083832d02dd032e0c081af005a225401f81b1026604dc06585630ace289c1a181e2830306bc0168895036216b41c487010df628ac0f1818d21e104de0d7802d036225ec01f885b09e2289432880db141504262d68389021104ce0d781b5119616b41c4848d091628ac51081098bc643c2065c03f035e06c4016897b0a86069440c8875007e06bc0d8802d12f6150c42d80c7035e06c44bd8293145e193406e8a24805b06d40d8803f026a22fc08489c1091a06bc06581e30df600b42b4885b018e06941bf85a30dd6220c4c886dd020e150440c84f7122a21f48968883034a06c42a086d510320c9c27889a30ca226ea084c1af0362032c0f1802d036a00fc09a88bf111615a442d80c70b5a0e240d990f10b9e05b437586c710fe436408489151702178c28c899282130ba45c140cb836a06c401f8135117e222c06385ad0712032c4e090f10c322674052840518dd032e01681b1007e04d4445885b018e16a42cd8385035e0de40d980cb021224542f483431352045c0768c970dde15ba084c1b5036204d445f899d014a123413f8701027e15a442d81a509ee143c40c877b0f42211c891825f01fa271c2e980ed16e1032e016803f036a06c409a88bf091a1c04445856910b6069430f86231372029c08480cb122a17a41a189a9137a03b4275804e819713dc06541098362222c2a0853d138a05dc4dd40cb836a06c445f848d04fe1c042d481a50b5a20643bd8591108e1fec5ba80fd08e2032c2e785d1076a00ac20489b6805b06d40d8803f026a22fc445813f10b6031c0d7836d06aa060c0c08351069a078c4ce89a90c3217a44e08915091a138c016871b13261e440ee81d51a021bbc506403f835e06c40848a29007e2d8c099835506a2078c30c8ae4826706c408489bf035e28a445285ad071200fc5b190f102da2b1c196854d036625340998b6509ee0ba409b81b511e6031c0d2818503c615cc3758883110a206439f848104e62d4c30d8ae4830b06d447981af1452069430c861715ca2d4c139857109021d220b7c8af0d2905b61bf85a3008b101436e403f836604244a6813316ca13dc1748137036226fc0da88f3035e28a40d2827f091a01140b6803e808b22940d9894d036a23cc0d78a2903620d540c1818106a20d340f184e315ca2c540c6802b005a2ac453f403f807e123413f816f0e9100fe13f8187030a0dcc01f8044826704dc08488a5036625340d881b511e606bc51480c7038204cc17282db05c229fc58a8b07170217a45b181e3091a15cc0d9894d036226fc0d78a29034a19443278b5b158e151c278896a826f042445281af018e06c438086fb17ce2d8c0f1861521e904ce084827b038204cc063813684f722940d78a2903620d541a681e30bd22c520e0c1b1021226fc0d78a29064a0cb4583864f158d04de0d9894d036226fc0d78a29034a43ac896813701ba2d6a09bc64d158e153436a4133836a23cc13d827f14fe2e045b14109818e06d40d781a50bca0424099832111a604dc2c7858d09e213d427b8a45146a29440e0836b0a8a1cfc13d827f13f219b45274545835e0b843288a1086d706bc43b864d0d210d0e2d4859b070a0de4338856e838306bc44d81b10686)) (q (ReplayFast.packedGroup 6 0x2cc2288c413082e2c32281c2ab097a0cb227fc4ff0bee17cc75444ff9d5a17d475b44f78a3617dc82444f59d4a17cc75044f183f60f6404444eb899e0ad4846901b09cb27240ed44e385560cb2246c69b0d0112261ed81f9011111c61ed814f829e0e7a12bc2570e0911be186851f2081116622c81ac888314d40164421861a147c5be440b885e10cc21a850b0c710fb68248b2107d7142c21a8430878b10d41e98aa4871b0944131823c8717132c1c3c4a30ffe1ff47fe900f074205341df42d780d20b5a1b6c06b107d0dae03488708653152c19442778bea28da03dc27700f50da600c88da8193192406443678722263a028c39100a10d6e1f583ec86ab01a44d9432b805a0caa0f1c48f03c50d4e030870e86a3004427f434d8dda0d8a118c2610cc905de2de8176826f16f409b422f84620e0c117434983661e3219cc5bd06710d0e0d7835a865b190c85843278c861102192c2690e950c8e2e38b18834b00940d242fd867a157217cc5cd118d0ba62df88d085c30d9c2c342db8c92298a149c3910a0509fe17e838a84f70d7436042798ab60f12139c025154509961f1839e84bf07bc0f8820f041a285a095c00f00ae035c17c812a84930cfc2ac86dc83070e4c0c141e389220eba0eec53b0b2614e20e2c26503e1070626883bc834b172c16581f0831b11441d78491085d061e2d483850b5a0e2411988c7081106161bf85a30d7a1b7203dc07b0491060e2e685b8830327ac37b416f899225d2099c5cb0b71046e3778ae6821316ec50d40cb87261d7a05dc3950ebd020e0da81af147e23fc0528af2807f32842d485ad126a100c0e2402d871a02ec0d781b102c600b465c80cb195617d4063803f036a046c64d8771183e01940848cc50d921b3430988390e761fc42128083014e312a084c1af0362058c01681090196031c65581330a3622aa099c1af0362058c01680cb018e32e465585f509121a8408480bb035e06c40b1802d0196031c2cd8379030242dc37b411b836e042405d81af0362058c01680cb018e046c3648cc5026632845bd8ac315921ab455d4133805a06bc0d881630176046c3648cc5021232e40658cab0bea031c099816f0c26060645186a50d4e2d320b7c1af0362058c0168cb9019632ac2fa80c70176046c09986110c5e1b242cd83790dee1df40b741778d2e17aa0b7c5c3037607cc09b8cb3109e07ec5fa8c9d02db09a45b441378d2e17b2099c83910761e1c82c880f037e12a414d865a823706dc08481af0362058c0168cb9019632ac2fa80c7036a06cc3668613107220ec3c39059023632841ce81bb037e0f4c0f9805d17ea00c459f88c282372dec11f41098b46032c2d6845b0362117c00c81b50126090c0d78163005a32e43b88c9b195617d408640bb8c7e190405d41078e42109a05dc59b06f21bdc01681af0362058c66285a306fe1b7465f80cb1956146c08381af0362058c0168cb9019632ac2fa80c701761a9c11f8243091102ee0d781b102c600b465c80cb195617d40da88f32076139464e827304d202ea083c02d035e06c40b18cbf070a0de41208269193a0b3c15b8b38819b13244b740cb8482096c2198463072a06bc0d88163005a188423c8269194a32742dc863f197e01de264872a807f01dc01f816f086500fe0d781b102c600b4063838d007d031e6558cb9036a06c421a8b73087a02643b88b7b194100fe0d781b102c600b401f8cb9195617d43668488807f144401f4077932200fe0d781b102c600b4662803f0b360de435580c7145222544ff86a500ee28c2063c59b035e0de435686a71136280c52a80778dee187c3af403f835e06c40b1802d197233142f985a306fe1b74063803f17ba294c51785430d660c8452f80cb061206bc0da88d704fe06941b9871902e201dc03c8488819706cc0d7892f113e0b6c1748a1d0bd2296a063c02d035e06c40b181b506fe168c06386dd198a03340838a53145e235c3598a5f0c3204240658a06820f0e242d681af0b460dfc06386dd005a06c40b18cc5019a43c42cd8379023628a444a86a5020e28c208dc59b035e0de435686a711362954083c2090ded03365158a4f0d5a295a063c991020e00fc0d781b3018e0424496889d1482295c30e80cc821306bc2d6838921e2185c44c816d1485041e01f802d035e06c40b180c7132206d40d785ad0712041c87886191896042446b80a9140d04260da81af021202a4443816c8213224c2024107836a06bc46a810701962812083c1af14ae22740d9892d0c3e033608d80db1425031e3668510807f06c40da81af117a00b40b1837f0b4600fc4c686dd1322031c30f861d12ee2604065c0a91895031e0d881af111206cc0c1890a807f06bc0d8898712f6058c01686cd0d5a1444662402d835e06c41bf85a3018e00fc01681410276041c06581e313220d2436e86eb131a21f42a0832310f5032e08381b1007e00b40a081b5035e04ec45e80cb131212343808889028606940848133019a2af442381771031033601f802d028204ec0848107036206d40d788bd0196262424687010286031c0d2837f0b46033437786dd131a1504191896a819b173c09981b1035e22242d4859b070a0de437b869f131617444be8137019a05de2a0853d131a05dc4c140cd826604240d881b5035e22f4246827f0e0222240d9890b034a) (q (ReplayFast.packedGroup 6 0x28a61028934944f002430984b588f201cc21943e187c212d41cf4a25993619ca3b5c76b053104ae3c3904b14d9016609580588ecb1d941d04a238a5e10c2468c1fb11a128862ae81ba943f224c7e94a1d80c6377a50bc24304b62efa509c06915c50216224816b010a0e82508c79103b1283e224806120b928364e4805e941712cc4fc4747872e1d1a504c06711ad281e0a58a0581e60a62419c76902951f5e41984bd079e0f441e984630fad1b063f283a10fa21d4c3d586c08ba7174c11e4477886611dc218494d82fe43242524747801211e4309842f0b4616b40d881b50ee211821a6c747129a0d32501c8070fa22b2c1cf49ff9a420ca22a6c54d137527e6033897c8a9b0f4c2a642f988660be421749f3827e129a2ebc5d703750be621585ab0b020be24f1c06b0a3a17d480b49cb8996272a4f0c41b094d277e15a89d58e36262a4e9c3170481272e2d887db2096205c253841b0e39271e76780d71e2504e6074813910c105c61228170938b04c406c49c38832129a2d3c2ff0b4d27064558298937f04c4082419b833a066c17086ca937b03ec0a08298937712cc5d049b98966202a0d5c1a90356038a4dbc3d90e7d26ce30b88c315a61c6a373c0010dcd26c6801873e9073112441c9032935320243bd415184aa054422549a380ca41724d0c5f50e4d267e2fa843d16ad251684687ab15a124560bf89448e7b000448a40858e7a02124cec4491549243648688d4890b118c2424893912607ec3c48999a04224d24cbc2a3123f1c6c48f499380c239824c8c44920bd263e03180008ebb1cfc8308a6e86671124590417582ea0ccc3ae48af915e263615a898b8f221ea4568498980ce21824c2c06312f9260e14690f093030fac887497da0ba000421a8807159a10c24bdc4cb1115214e1ec885292f3018c38d4977855618ca4bad02f052925ae83580b48ed7052c3b587a8921b0f643ed87871219253612d846300bd251626880fa928314bc2194935854606f2497cb77037924b6033871c924b0f640338b25154a1f74081c43502060eea48fc7850f52249248ac3d90fba1f44486c3bb029a2ada485c2b511ff0a8c37548838a5e220a479c68b0bb909ee13d86ef0635237e3bf87831fea40645e889c9052d236e2f9871c91af1c6c46a458b89920adc2c581d891ab07ec3c2879111a306ec2ae8bd09197076c463c25b02b5230e3d48785133d23061758684917f279418d458b8b161e42449c1fb112522f60f882ed03d922be26587db209615bc40b45878f4a161c3d448ab94e21e92452c81701f6228e05881da8b231644300489f8dde189a44ec001100e180244cc1f3166d225628f85f32091224e15a81d8829f0f64259814e91232c94444488b800222263ee88070ae5221e033905c910b3c5406b8ed09107056c18c8b4e90ff132c831873e90fb0474073487ba0b21eac49246ed83da07c417682348bab16c47fc8b050f0e1eb481085d507391846376861090e712cc30c86010a1610c421a8873074104f63ff90410eaa04f407d48778572445a39dc73b1cb921d62f98727a04a1c9c58248738fa2185e82c86168e4f408480c899e867b17f42ed4097812e025419e872690e31f6c40b486f9182039a435c7ab10d521860008ad9100e1292394c51d00d61ca242fc20510bb1c6c2f4485b8bea133a429c4b3073d212626585e48ff710d43fd484787b620fe2598744907714740358b0c907321e41d0482f823e0f8c132882f007517562ea8610902f132c1df47fb87a60eb23e5c13901d11c46265871114dd1e8612b819e8f1b416c132460589960f6439f86050fa610d4553440b8966102a3c0c4350c711db638b8a6e8ecb2bb43e5474b89660f643a2c39f228a1cfa29cc3d903f614e42ae88408e7f132c1de45879ffa161a39dc5f31cbd1cae74585f31d1d1c9e87c80910aaa10c2390c1fb03f235e2229c453035a11cc217471f8bea447238cc433085e15d42a8853488ef11dc229470d801200141fa805a81130f8c10280888e0306c40da80928437086c0f546fd94de0f6c54a46ed8f5a1e02375c29510521e941218ff5156a08f2374d03f09451b9e38e87dd0fa2237a36ac3db15491816218842f0a16118c2539061077111662fa860484cf0b1c13381f088a7114c22c46c9846a07ba363c35903e11b0614a86bd81e2039a35dc6ef0d851ab601081ee8d571f441cf457b960628240778940833b15ec0ce46a98d52283c07689448d5303cc078891c8d4b0aac0f54693837a21bc3c1469183261c3442f467582d2026a339c269069919c63e890590f561872332c7872096193e1d083eb0949193612187628c6b1bbc340461d837a07cc59d82948c331ff440390210c2f1eac4cf46158bea4474430461388f210cc58e842e8c0f09a40d2460580d61c722fdc4cf20b207e453d855d213d17b61ed839e8a9b15341e745eb8992202a2f4c785037917962c988070f89174e17f876c8b2701ac00045918a1610c22c7c47508a610ba2c6c11d0075162e3ed8587a09615ce1df856f88c6287a2b6c3d9073e451457c456b87b215a65af839e8acb07e453d81d70abb090c3b245598d160c9a0abcb2102ae41222a6c4bd10150bc6196825705e20c9a2a5c3d30a85151601183f5079d150e26b8541804e0f3a29dc6df0d7514e61ec8bd10a431eec1cf45198996) (ReplayFast.packedGroup 6 0x1c6c0958aa315ca16fc7f04437896604c409082b513161e1c825871b02562b947bc4193896608445688009000a064c1518437056e2c4c41b88dd0f521eac12187510f0e412c3328aa3144203a41d086010b7e07ec0b4807d086a104c04d8e3a886f0a8c25983b5086e21ec40387d10c02128c57283a1073e143c28b851d09ce120c2698d3d1a8226a221bc2a3096621ec40387d10c02128c57283a1073e139c2b1853f090610dc3bcceff01ae3d120c9c5c5042201bc5688193056e0024551908d0f561396272902683270f140048aa3164a39fa090c2b5099a128c3ff88070eaa3fd442587ab00022a2407c8a7503b219ac5898b27034e0d1c09080ab04e21bec0c982a10ef12886510902705fe08fc120824304b62b0e0dd9093162d28863d287a31fea40845108b1693e713343ac904b13e52a5681d8a95099d29b6033830d145528962fb8ab092ef1ea4589421184221714571421192ee01bc1088f5a942b133415c906d221e1d5c80c80fb02822c9a4bbc5cd00de00242598b5b142a28941868aad100e1eac4bb8298944b17345618e81096600245364a158b9a2b0c0378a1501ae289250ac5cd15a228525adc5cd14c52d4e66a867296670ae42669034903f3b2406b8f0c8e8f3b4c06b8f168cdb3094829406f8e8e01ba2a6cf4d164a3ad2087cc8b01ae32e2037c5c50a9a043c00690f500dd043e2e2854d15a208440068009021e2a8c3d5866d1fca1fb4813830d21ea3f9a3f6cefd01ae3d0a336c81f08c612cc0db8211001a17dc3368e5d01ae39b4035851d0c0220043f68423087e43d4599466d80d2144482e410f84220024551810f1dfa035c7548b251e85043e568854d042200342fb810f21ea3eaa087c4b3001a16e410880090cda035c5a9851d0c021ff4807839f07a6043c1e74b53997219ca5a7d0191542101a5a6c11f01f12d2621f8e1e8a9b17142a647bf9e9a035c784443789a620243df843701ae330465e877a886f323c64984368e1b3c1406b8f4887533c9c06b8ee282030ea42a2822502021c32558c5b120962ac259fc009000a2d22583c21303952ac63e2851d00d62c1a037c21115622cfc7ce806f167f2ac410885f71f5600342dc80eb0cd92cee15a8b3985460a543d58aa2958700245614b339ab23e0c47d8e4a96534054836910f140f1d9c80c8a06963b146c00488458002443c3f9884491e70a6c4798658963320242694ac385462b0c5514b15854612cc2104b07897a423c1e84b0386f2168c1bf84418636110257ec51d1f412bce2e48aed801a430a308c611037521be43781bc91a3423482c88d095cf12cc1f64ae58966193a571c0090cf3185c5514211801208442e28aa28423185c108460f8b8a183a336c0090c6609a43398a150cf219dc0f686270cda0f3a087c009021e28524f9c9f315111f36033817f0f9a41b256cc4a910d926064c08aa4942b00243398a150c652b460068ac98b921d7a562c51f061a20ce033817f106641b2561c7ab20b2002430e4a719a7e23ec71f4a5f99fa23ec71049d580ce2752108c5c5042121e6251904b131521b6345886c8f9b1d5c07d43c59e32035c76a4211878a08422cfcc4f11f637622a5c54b10f209922a5c005158913ce2cf8597092a14d421642118a9629c430a821115860014004828109e6297c2598009072e1f343ebcefb01ae3d02279c009000a12cc04287d705ea084c2798c328faf12cc002800905020e5c56487cd8fae09943e69045094612f453085a90ce52b3667888fa810b00140318084959713343748b26959334d433947d7980e19ca140c6490501084610885f5087a1f5c075800d0012297c38486730c6609a41078379158f0b4421c86770b711f5e2598009000a294c3eb882f80d201946ec4211958601be108800914be01ba108c4b300121c2433981f3042220bc6034ac5823e20bc58580e6958712cc743800514a6283c70d406f896600240028d3515460a0400087350ea6370c08f80e701ca0a6c0e681cf03e6095401a806f1c752aee31f8f5c94ff3b5c06b8f1a907318fc55b481f89662cca042c839103e02122a5ca7f0e8e152a55bc6970cb1183e23c861307a216e438c859b0b52183a55ac25b213d152e53f8ab50a9618542598005156e035c7348a0f14a637fa55bc0051cb2283c5298df08a9712cc3b2813100122a8c06c8b2514c63ab42f98aad061a1ff481d900f1d56152c1cf4ab594fe2ac60048005056a2a8c84687ab15fd2a9e0068208954712cc5014a95a11a1392549c6970cfd29fe1e28a708a9b12cc004854c94e312cc00680090c2a43d47bd85f30a9929b65928a02875308941fa83a90e190f160048479144e0f341e2842e8493196412486568db3196432b86d90975298e00690f4875309fc2f7428191ce2dbc10883a903de0734140835f158a067a52fc2130e11296e24a8a92808f011c0ec42f595ee084c0e682f5039500f6562803c94af33c447d8e1a94ab410c5284a5391f609543804a51856a237458581d8949f0adc4c54a4588920e82087c10f0c6504be14d825b025e0732521c2430471290615a900c947f283c7334139854612cc46186190ea204e43004a378e523db23b2c51d00d617d421e8764946b090c05f4a3189661e322eac449048a1752517c2ff05311c161298704945b0ad44844a2b856a2c224ccc1f31331)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c3d5861702a2048a20ac4cb082a107420f860a882b401420c910e85c725143ee42118242132c4dc4151857219ac334829501f60b8c05686910d29048e7bc8f9f167e3f82090c0eb00ea00345c080d90246048437481508243048c2598b81082a1d744df806f02423f3c7b884170421048e09188c2882b1054259875d00de16c44058787099a0e847e7843d1fb11056259875d00de001426385b120921e1c1d084150d82172c35e46c195da01d235ecf910c2a3e5220ad09d1fea294438e84151ed9131e25982a30d79048e25982a30d821d744df806f0ea21e1c82580e701d20e7c25184a50246120c26380f10e3620dc20a89fe8ebb01d4075840b01b2190444141418eae050407d46e98c821faa2a5c4cb0572285409e8143027e22ac593413d899604f4253444d862e067a095c00d06dd01d622680750a961ba4037875d09660024002898d14fe04ac3f682f5148a0f644dd839f0fa200042b4841708c6102c48246e9998a035c64b427f8dd2128c3ff88071fea1eac0238b12825701bc22680750a961d74259897d0256105c482840b08c615ac13f44178966105a13fc06f089a01d42a5875d131a29fc259800d00120014231856907a60f6c13f80d71e963674112805b039a047414d80e704121d444bb8f5084ff00240028f071b1a089402d827f0b7617ba095c44d00ea152c25983ed0b6204ac482498d889a01d42a5897d131a21cc48247b18f620c3a522cf0701ae3d2a4c6c4b302ae105e20f84170c7125f622680750a9600045af8b5b120b3c0406b8f468fdb3b9406b8f288ebb3cfc06b8ef88a97152c259876d14de201c822875d0c2e0f64331871100ea00240029025071610747bd8fa11fc6351c17a459f8d1617ba2a5c07500de167c7b984b30fda3e642e3854a8fdb34c447d898d1fb638e43c38a448b3f01d42cf46bd960a202c46e874d0d79152e6988009000a0a0417a8dc10a963f5a3a3c2b515fd011e14d8291008d1ba626486e9204d043e78880d71d9901d6087874700ea12cc226890501ae1fb42f98631138e32ac47d83331bfd1fb627b87ec920b01d4259844d120a17cc31889c7190623ec1998df0920b13dc77e47478546043c03a844d10f6133c5ad85f30fd9043e43980750966113457385f3021e035c4be80050e8e294c73680611c05043e573844d16be043c3a3873b11f601846f948e79de6035c79b48799cae035c73346b1800a1ac406b8ca51e2223ec6fe46b19d9a294c6f746759dea035c79d4663896629bc40387ab0ffe3fd43aa8ffd0996002400282b5077a076c0ec80f9052a1c441e983db015e07cc08e829b0546016c0e68d708c63146c318407580ea132c2598a6f208a1ffc42588070f561ac43fe900f073e0f4c3f2874b108e03ac06c8009000a19d430b8879120a2a1c59f88b11a9e372c51d823111ce198a543cf7d168a36a2358c2b9164e19ac3589024920b2dec2248fa890f312cc26587e514de201c30b874b001a04cc006820919ea3d6447d88619f46112470e4675896601d4537904b131901d607580d9170201d433a815101d621820a8c06f02a22a1c7cb4675854621ec259806f100e193c30084a30a3613347e74075970212cc226806f000a048403a8f711fb217cc52a4151886a3d547ca81510892386203ac2b5096601bc00282a3106e1b0414a8243086a1ea43d587510e36199456980e900ea19d471848618b8e00245b7863304d209040f68315120920061e9873e8c6318c440747af8992128a2a6c4c9056e21e2226c44d0a9a200443084b310761eba430c54d131e12cc5ad89911fcd20062a680051002282c6f38a531d0120060318b5e8f5f3dec6a388fb1c81113640087270a9a185c40387d110e612cc251883b074212941cf84c3097e35146a4850f07aa0a8c3c588610f5e018c0a188270c06113244ac7d1100e2b92327c7d1100e193a108c2b5042120062a6806f10023dcc7ed8d310966021447d8e38900315342cfc06f054621ec40387d116b62b947e8454d8a9a04c45b7454d8a9a0c3428f8b150c0220044038767164a414c2cf454d912a147c186905102622dfc2f98601100e15345c0c00d13d52dfe28f8b76832b448c0ca4b7b94be3d722cfc59f1ce52dde259904885eb170417a4b758c7e1a5c32a4b6f801220d413485c704822dbc0f84b3f8b822cfa5b9cef710663a8a099c63f026528f615c8a3c96df0d5c18d4b6786f20c6a5b2c2b9099a1f3244ac89500de2d9c28f860110021d9c0028a5316e62d925b3c51f0c021ff480784b316ce203c5ba48958966147c30087fd201e0e8421a88010ece04c40378431085e15dc29a85a316de23ec44a8b6596ca38d25bacb151ed92dce259851f0c021ff480783a100de203c2248d1f1c622c5447d8a3696df12cc037889516cf2c547b74b65861a414a355c0010d552d8e2598e9d0eca3a825afc4b312f92d762fb8e9c930b25f44c280671bc927ce4f9871a96b712cc40387d1099e180420983a0969f12cc41d4ae3862208fa568c1f315d125b628e896c9513146c30048ff856e23fa534c2430ba7174c11f49a98bee133a01dc20315660f8c3c8878f0e661e1c80c803b14d2099221bc29b03e640b2108c005169e41b20c9c1fb144101be568800900de0844259819301d60ad406c8131024210dc1518893052a1ea43d587872096) (ReplayFast.packedGroup 6 0x10b213ec3db069a2afa0a0c141010a212409e854b1f3e132c20b8f5d04fa297a20bc141010a212409e854b1f3e0ee6265861711110506042813d0c7e21242de87430282019c743414385fe08e20a0c085027f12cc3b6413d89960ad40a0813d028604fc4e04141856a132c836910f028228aa1a6c7ff0ffa3ff480783b9064305341ce427d931e2222042c085099a0ae423787cd04fa0c8401483930b8204c407590f50bca183c7564085810a09f42e0832100520e4c87a834d082e2c9455144179d56289475c434d80520e4c03a800f07ce2b146ae834c87cf3ae428f830d1652018c6f28017162a39fa1e2c3950f2d0e1e2e0821d0d590c8613e8321099a0ae43e6846f070e179474e43878b820e54191d0f51d4909f604283230b7e0e4c87a827d099a0ae423787cd025e3a3a13ec3930b7e43d413e8fad0a3e0c344198e8c84fb0e4c2df90f504fa0e1c1868b4f1fd10e1e515806b00ce3aaa13ec2b5072616fc87a8339097a15141c383c5096609f2171ca2b05c6019c6348e7f11f637921e2c38b05320bfc186823f1d72090c1d4c06716d50e2e0fc87a50f463fd481081d50aba29ea1c3cdd314da35f219cc46f0f9a3ae2191c0850642133415c846f025e0ae407582d309be133445084051f310c8604283211f9e164c3f989e31fb10c861ca840501d63f7428f830d16e509f64fc8e7f18d223ec4c2412f93e61e443d48a7513922c9a042cb4f010a09f4097428f844a004c0e6427d87260272097c08504fa347c2de828f1eda04bc7c890c3057f001c00582f4825f16f415a90c3000e0afc171897905fe1e443d48241025e0a52147c08504fa190c2de90c300160c8474e8067164a1c2c83688070fa2408480c828f09522adc14d861c851f1a5c2de8d1f2186002c19c8e9d0c860e7c2518fcd07a612f450781770bde1a14718828f058e1e82190c08504fa3e4415a8e9d0f9a0bae25e8697064d09f61ca809c810b02144d58fd102430e4c4f540858b7a0b9431f827d0c7e04c40ee830d0a3e16f41758121095202142dc834316ba05fc44d412182423a72175c6970c7e0c342de80eb1f220ad42378299097a1ea4342867f20961bd455682cd09520bac55b42e5872a27aa171c06314550486186851f00ce2532087c3930411021631f8ab716ea0a6c366829710d61ae203ac13909660e2c5c0810f00ea021409087d70ada1de212fc2b705c504e65ad84b302ae105c000410f80de02140908075021e239a091c00d0139043e30a8674820713241c3407580ea040c087800d0012048a087c10f020601d40428121000a04e4529812b075213243f28435144637e42248f24827301d4087814f000a040c259827f010a0484531812b0b761c32087c103036e12cc042812100de19d43588a0f10f1040e0068075021e2a4425980850242040c43983c50ada1e5c442410f821e02140908873103d043e0818075029e12cc0428121001a043c442809d0a9a0f12087c4b300ea021409086a10546193c20584890ea641643d5846301d2039c49a8295052e25bc19082e5056212fc18781250e4a1eca081c085024201bc439810e819b1f6c0814085896604e4066825f064602143b2807500de00340028a910f2e29c415f856d14a638ea191c00d00ea097c3cb8a91019a12cc191883b1fbe15b47f24323819a12cc0378fcd0a3a18043fe900f074210fc002813900de294c71a425f819a04e4259825f064602143b284b300ea00340028a5704fe0dbc538432380ea00341b7825f019a04e4259800514a60c8c264827f0fca2d247ce432390763f9212fc0cd027212cc037800504be02143b282bf94a638c212fc06f1f2a01bc0668075001a0dbc7ec82b713aa2d8a066c005001a01d409c82bf0f2e2a44066840b08c612cc042825f14a60c8c2b683d71bc10c8e259856b1c890afe03a800d06de033412f84b3027202140028a53057e09fc1eb8dd8857f001409c8a5309662612066c25f0966102c23180cd0ad60c8a066c0750816118c12f84b3001a027406682be8647001409c8a5316be018c72142bf800a04e45298b5f00c6392212fc13101b204e41f3844d0966021403a840b00de00240028a53046230bc17a89f10b8e20d419182bf04bd11361f3813900de08c403a8005116234a451d831308990f9e25980750cca1ea4205813900de0014529869507ce02145058ddc87cf00347ca902705fe0f9a34ac005027201d452984b300de003434a808506de38da34ac07500de00341b78fd887cf090431090f482731a5425981390d820f9c26484a3100e2c9473c87651cf91b0634a84b30816118c06683e780ea04e41f3800d0dd201d4006836f1eb91a560378695027228dc7b740e581ca05f4269c11d022d0f9e25983e7107601d42a6800d09a604e41b78f7889a712cc03a83e70a9a00344398a0b089f0dbc73f43e7896620ec34a84b3024201bc6908d1d1eda0a8c43d88070fa2180425183a1073e145c287848309ce1dec3c98809089e134c510819303f20f9a34ac06f10e6282c73b4691801a1012331c7d90fba40648468b0084ff132413f44c78286129a1ebc4c911210e2e006840500e9084612186e082a3132415b89451111048e13485c715ee10e412086bf0b71048609084cb137e03ac1088b81082a12cc3a5883f0e2229bc3b6838b07ae1ffc40386630eaa)) (q (ReplayFast.packedGroup 6 0x3412426c46b189d211e3f68d0b07be2ffa404c0f101e6246a3f1cadf11ca029c4fe468799e2147464e43a78b5216b40c18686840f06d40d883a6810706d40d7820701051e562cd81af0362168c0b0815f063214c20f4c385071207a2343c5c1081109ee1bf83890d0d023e03a808e830b019c410408f90120e541cb85ad0b46279c1218435035e06c41bf8389011e0614016816104f6007c3f180ba84f70bfc13d8011045a0174116838506fe0e241bc8c4d193631d4611817f02d6013213dc397001e21ac3ca405d836a06cc552870b07a64084426805c830b2024215840a811f20241cb85ad0b46279c121818500e6023c4238435104209ea1c5cc4f1056309a13dc38506fe0e241bc8c2310563132047c809030a10ac0398395072e16b42d189e7048610d4047800f04f600a4013838b17f215345f8438b872a003c013802910f2402c4278a7b19ea16fc1c548799992153463a4031836a06bc0d98aa50e16408453d81bb189e31e4018803302fe22ca13dc27b00e6090c43c8b6b0daa333a43cc0730486211e4108bf684f70e5400780730a1609ec6018bf9004a2fc441fc4cb221d09ee039827b0a5e2a9403983db1a52236c698427b80e620fc134827a907f1b54676427b86fe16b41c48379048209ec3324809872e16b42d1845a830b06bc0d8802d02c208dc1cb85ad0b46279c1218435072a10cc2318847011e061423c886b1011061621a81af036205841ca800f086611e40c246bb989e31e464e8b6519f9061601683850b5a0e241bc886b21e208d441f80250b8e189c0f5818510f21aec168487986fe2d9a35dc6430d7521ae1bf8379080a0c6a423c3970b5a168c4f3837f0712096241fc389070a08ac2d683970b52100c0d781b10fda20fc40c894b13ea26545458135193520fe66d893919e920661028203199120266058b5918051fb65678c0b07b634923f0c50b05fe00b2105d04b0fe2002410547c7804e23623dcc289046504a628281288f6715f426e47a185261a7a2d7c3df0bba16bc1de479387b2451a2ccc59907791e2e0f581f1004208d23bcc0210052042a3b7c01f0225148e3c587b90a451d9644b800e8ebb14740a3471f849e087c0e5471181aa2842386c5cd05011bc6502910e8dc3212c7fa8ffd09920adc4f48af884db09b453946cf859600940f746a98b7e16e22bdc6a90af51b060fc8bb903791ae656b84a4825f09ac09746b78d6e147428f8fbc8d6f3cd428d8f2c8d5b171c35646b18d623c6c28d8f128d63147c86646ad8ede189a34ac01b039919fe7ce8f890892386a33ac6750a3e146c790467595fa3ca229ac53503b919a601386128a6b14d42a8842e8ccb18b431585bb21e118ce25884ad10310bde320865b0caa141c17b869e8aeb0f7c2a4454f8a9e13e42ba81ac8c1f019421f84268be3146c2fb86b68baf439c1d784f911c5169e38f87c68b27115c1d742fd85fa057a2b5c8831281153615a898b20961e1c57244f3892213ca2a5c39521850a060108280820316fc08043698b9e0da22a2c5c70c65150e00a87e088ef16fc2a244538b92150a1c5c433085e142c21a838a827f04fc29584768717443c55284bd07a60f2a0eac1f907160a6417f8241047e096c12185f103a90fce1f980fe8873142c0b3413f88ee149c22940bb872a003a042c0bb0e9610e405d808510923a9c033813e887302ec30284390176152c1ca80850a9a019c0998eb08a9b25ec05d44398176181405d813d010a132c4488e88886f073c21b81ca86c309a436742e38c5a098e4f88626825f098c0cf40bb81760b8c090812f0b9a00a404280eb04d218cc0f682ed05a20d8421c43e787262a42097cb4f025d0c8e12d8a40825f04840978067142a0c8c7cf412f9d0e04840978eaa8647019c4ef42e387ce0b8c19180bb1f9e133415c87cd1d390c8e05d808506460f9c2a6851d02fe04c421685cb03ba1d7c1a1889a8a9b02ec1918ac51fa202141f3842d8b9609a421686ef0c4e124c3b790f087cf0c8c0338b25100e02ec1f3851d0c010f9e4ef8f9086470c8c05d8e9d05c7169c171432381763a7417182ff00d6090412d872914823e52171c51d00d6179480a8a0720d9085e55987bb04c902ee17180bb042e0c8c59280290b9a2a8a191c0290b9a0e5403a800f06460f9c87a82b9099a11bc1ca8075001e3a0400b8895131e379a1f3d0f507cd0c8e2e680290646153425982b9099a280c56584a31532416417f87ff047e212c12185d70cd115360428c610ce50c8e6348672842f282c17185c701760e5410b8322889b09543b140bb85c6172c05d42e385ca0b8c2268b5f00ce3a3415c84cd08de3a3c1ca881a889b0b8c1728f97099a0ae43e68e8485c70b94097844d05c60bfc11f89df00ce018c73f82551bc9113609782b5010a277c2e9806704863ac420bc1fb16f10f1623c910a8673386c7ab827d802e294a10bc0eb0a3e0c3451e8b728283140432e4085842e0214424854b0282132c13e8339108e371a19cc38705561f34755427d842e02142a5814109960f1419c82ab070e105c0338eb904fa35f220bd10f1302147c1ed8dd2842f26ac0428141082e211c34b863f109217042658c07089a3724861800b1aee019c3e6876d055612a434081ef0de2085c2ca444d958a35da216c6ef0649105e0a085c102db08740b6434d88c6) (ReplayFast.packedGroup 6 0x11f42cd85a30a3614c404141358862142c217847900ba118c09a405f86f20dfc18d859b0b4600b429b824100e609a412d842f08c605cc02e8c4f00be32720b9c32300b904d63058d0480bb015409a80d900aa017421a8135000a05cc03a8c7d076612a48369045094a142c01684310632320c28d8c96826b0d2402a8187188e0e4409a8c830b3616b42d1879518e614cc28e802d046e020c3b7847c8693015409a8c8300ba10d40da81b10132306c2218c8a830f015409a8c8300ba23ec63e41358692061c0b9906d208a1d0c02e84351276015402e8435070a0dfc40883b3075631d400a82a917e20e9c151813518f10d260c38055072a0e140d781b106f216cc31f82d110f205840af850b05fe01542cd85a909ba05cc02e8435070a06d41c481b30e3641b488787a9208a221446c84a518fe31e42548543151a00a440886c8830f01540c38c1b00ba10d463e890508c60e540b9834918fe27ac44290048693017421a8055030e306c63e84791209061e0b9805d086a01540da81b1116e026463a8243104105ce02e843500aa16a42cd81af0b5a01cc0c3820702e631cc0338c46830f01cc02e843500aa306c03284311905017602a8349183601740308c4680bb01541a48c1b188e061c63e864910562fc402e80550692306c623818718fa19244158bf111c6320c1ca8c750cc2004c83689eb208a246c04785908c93090c02a88e319060e544f5823d0c9a096c63c871b0f2222340ed418780aa0d2460d81870c920914645464980aa238c641839513d6015462383491836238c64181b5036600044158bf10a8631fc4428888830f01544718c83072a16a42cd85ad18ea006c4f5890f0486072c0e7891b0b8e192458385b90c961374873818708f2102248dc05518f2223421b490f80aa238c641839518ea27ac648801b188e06d40d9890f17e2150c63f80010fba201c4428907920e2be2487c055069220ac60d434980aa238c64181b50362010c63e88eb000a311c3f1805500e6019c1a48c7291d706d40d888ea91d3004447487e691c7243c02a8c47123631fc23591130fe61034471800092370154487891b0a16146c0168c9705fe0154320839321ea060c2e48c792076324248dc40d11c61c54487c0550bea322a482c055087e10bc64148fb887a322a475c09511d3023c38048e7836206d43b848e587a60ec21c5c38b17f1238e02a8c4700d2320a46cc055145623a2459c393115716fc87a48a980c22672453c1b5036600541ff80568fbf01942fa87de9143018c3fa4897856a0ae467e488d80aa324415b8c78910b01544d7487b80aa31cc2688cbe90d717cc496485983f2441c0ec484d89662a62423c1f90379206600190e68fdb40040eb47e7836a06c400880948fc712cc82e4765994a05ac61746d98db2206467a46d983f2080c66d469f836a06bc3f1467b8b5216b41da867a8d0f414c3b390148cf7100c4874637897a0f4c3fa44d9909a33c2200c7e70f490dee1518692869306bc0d8816084570a8c6264135870a06c41c481b303a207e4115837a8247443c38d850b0f5228bc0164115897a443a02ac055076a16a42cd81af0366048c06b8135022a002c4f54115824618fc06b81af0366044c08a867d0e861e52095c36f10d5048e091812b059f0e444f5412b82460e4402a83b5059e171c43c412390d601541da85a90b3606bc0d98123025604d631b88ea825721ac095800b06dd04ae0d781b310d6048c08981150cfa152c0d781b310d6048c08981150cf619f416585ad0b5201541da812b080219042cd81b10b4614cc87a86c3000e2ae41a487ed0eca229c44688a9026a031a095c86b024606bc0d9812b02260b2c0d781b310d6048c095811305561a5c2de864100aa0ed42d4859b0b5a168c3a190f50a66001c01682ff0692100c2f781f305321e947fa81d9189e33a46788a1319f10d262cd85a30a6600b417f81b3035e045425e8113055601544238687208104ae2de886b001643d2091c055076a04ac1a48123059f16a42cd8385035e0de40d984d9059e045a1a4c00d0f2d04ae2d480550012001432083b50b360e140da81af0b5a06cc20080570fda04ac26c869f022e1b64155829b052a1e947fe807515f2344a02ac0550692035c0f0476f8b8a21e2351c12d052d07861e3886a80ab0d2406b886b00ea003400480050b520e140da81af0b5a0de40d98ca51a0a21e4351811705560dbc16781e10b8201542048c57164a439c033906d100e12a480c84a50fc20a62351c5a90b360dbc26c43498b52166c0d781b1036621641a486a3022e044c475876f097a000c62b887b110a058243dcc03072a16a42d68ca5164a019c1048807081234942518a310952439c68246a38692216417286378b52166c1c281af06f206cc26c887a869321641c281af06f206cc68f86a3055618dc1a484bd10f70b3c01281148693216468f86a305560d22351c1af036206cc08b84bd18ae01a42f2910f10f632921a4c85901d618dc25e834913d518de68f859b0b461a8c65285330a3a18dc0164859835e06cc01388590226045425e82ab112d226e1518ccc8d4706bc0d886a2912f17341c981af036221e4351c15f0d460582448c3ef21cd2216285888380e6443a43dc50b02c121e687a886b8b362c0a423c1b50366015402b81f307a601223f6c8470fda))) (q (q (ReplayFast.packedGroup 6 0x243ca405f8062117401884bd14ce06cc0da854300aa0e141c48379041602d42e682690a8a1bb416882e30cee017a05ac08f097a00c41c8805d00aa0e140d7838906f206cc166823306920eb400d800f02ba24ac07989488133026405a84b5221d02d604c8031036206d402189a5221d026604780990632220c01640a58f522c9a04cc0b5036600c40da80550b3616a407684db0b4614c404c838503620294887808b00321dc43808aef0456251a052c1b5036622ec0d7892b0cbe01740c58189014e02944ae893f0782254c30d862312ca25a4856888110862af42e889670cde017a05ac59b0b4614c401682ff00ba06bc0d880db016a261a076c59b0b4614c401682ff036206cc4af89db01b7036c06e8b7c8133017402a85a90b360e140d78379036613744af8a4701da0b44596408f8b360dfc2d18379088204ec047809903c2329443d8031036206d4021822d1115026609d8031036206d4021822d028a02642c4805d09a20ae43e64099806206c40da813b008608b40478098828b017401881b1036a04ec021822d011e078462b8c6909a2222a09dc03103d200641918435097604ec62e845918c904ee25d81e1011e2c943f9813b1a7e34b46aa846b0bea444a09dc05d03c212ec033870f0eaa1c6c3d48145164a1fcc3ee859b0b5a11f404785a900aa13840e08d1f1a5217d4213813b164d070602e81b5035e06cc48a84d103821c4c15d88b906d6177c1e984d9005e301c010805689770784047805d197e32946558cb9189613442fa83548133310404c8c6883d3078404780550b3601742d681e9005a12ec2d986bf08fa08b438d87910c5a09a412d88f70d7512ee02e808f0b5201542cd81e109c200c41c88385036a06bc1bc85b905a208b42c884cb200a1c3c25d86471ffa1f0415a85c719e11646116858983c232943b2814518ad12ee047805d18d22854625445d8b8a208a1b4c89700b90d261a4836888b703640074349869201721d6c6d918162fdc0fd8bf886d301740d781b312650d261a480f301e242fa1a4c05d035e06cc49b80ed13ed01e602e81af036601e402e81af036620220dcc5bf1435061654783ac8257093440b40c78a36109a047c031072204aa02fc031072242da018c03100ea017a018c1af036200c40b080730a16227402f403f802606e2018c03f00be00c421a87e2807f08b40c28073018e00c402f808f00da23a43808589007d061603980c70062017c047806300ce08b4474870117da10cc33d8942818f16b42d1845b0061017e063805f18560184629405f830a32840d781b100be142c0b08005005a0bfc0da80930ee2090c666889b104d06160338c52818f168c2d68031018e11741ca805f0a1600b417f805d0e361ea45938a2b1a2604cc67440c780be142c01682ff036a06c438d87a9052e1dc444d405f98a6017c030805d0b4616b4018806d08ba0e5488784cd0996344c5648d0480bf16b42d1803108b630ac02f80c7036206bc4c381b3125616a42d184bb0da5031e0d981b500be16a40d885a30976031c45d88c501ba2402063c05d18a6017c01682ff013e41b480c86f0816b03b48204079940203b449e405f836a06c43b88c531a1e01cc38d805f194214bc4648d1880bf01740398ccd028a05fc41982ff047e090c80485a9035e168c0d984bb01b60384493403180ba017c0188079144632846298431085e142c23180c6813305ac0a240798062341c02f805d013230ac03280790f2a0c64006802d0a16443c26684cb1a26341432185c90b7101e60188c53013230ac02e81af036232840bf818500ba00c46298ca102fe341c04c8c2b00ca166c0da81af0b461c3c835814500f202d4207853311a5051602e906d0ed2051204cc03100ba0e140da81af036206cc10380990646005c008879515de226c5ff8c531942047c0bf891c864706d40d88094806300c41a4843085ab132c80240c7941a20ca018c03105aa0da460f8cab189623ac3f38cb9018e01a4001803f0bea17143fb42d580620c8c16a843f19560da603a8794864701cc032832319550b5602e8001100e16a40d785a3036612ec25984a312aa03bc51c41e98b36168c299403180be017402a8385035e06c41bc81b30062018c80a876703d210fc0b5888f12fe244407780ed21ea27344d688cd05a907a6031805d18ba05ac0a2c17f028a1f84041418582d625fa018c60b00ba06d40d880310ee20612018c60b00ba00c40c2cc3318321474419403180be182c4758007006206141b4879718c10616475800700ba017c02a838506f220cc285802d03d22a441684031836a06c404c87e7048601740d781b30062019c0bf870b204216440c28cd517ee10f408f89228063015462e8c4d18ca2fb4035843d0061182e17f802d0b36168c09885328b23303c66f8a7b19f10b5633e82d48a6f133488743a787b61522041c17f1645017e02f808306460d26039850b11390c8e0d781b100ea05820f4c1b50362026447388e9012a08dc00181e8830f0aac58441358bee146c38a408380be017409a8d07010633a40c3820b05fe28aa105c59b0b4614c40164187835e06c4039806502c2081c615408384d2020a0b9c5f70e59020e09a8d0718a601a468c85f700be166c2d180830b9a0d8c15587950a6200b428d82ff04162ea2041cc53026a341c68c859b0b5a) (ReplayFast.packedGroup 6 0x9a43b181ed117a03bc12045d78be6110c5e245d1846a08bc17683628b5b17142a0457f8afa15fc31645a9892618b22d1c4b30bd5166e15a8df4845b08b426684cb1f2d16563d887408b272c643bd41778a5210ca076cb75102a05da028c0a108a21154076805108650b1e097824085830b1c160808a8b23147c3368aac819b0f645ab80cd0b6116260098a528b0f0e4476c83951dba161c0ab83951dba17d47704587872212cc76c45718b2e15c22c2c0290b9a07b20dac3ef0369099e00585b504cd160600585b506ae1b1a2bdc6fb21ed15c623d86248abf1bec57a454f9cea07e46ba4543813214a4043453180ca1c7227dc451011d12461ec884c87471b442c9905709220e8a27cc1fb125d01e6239807889df006c44844e18b66196226dd0e702ee125c0a244d985761a320dac3cf079a06d40d744bb879e1ecc1e641a78352069c3ae44b58aae023a0d9c5f708d606ca240c5bd15a100b62d981ef039a07b401681ca84570f6411544598b96083c16081ea88830f6457c442b80c202f44b5870e87f7018c34343f7849e2794045428385060e0c1bb80f0835f15f40d7434b802a11dc406834b05d213e42ab857d036a023a1f9c18b21810f961c986a8878b16f454943c38e2e128a1d1c145074614a421843c18b86227a0f3c4a911c9079622487e8815302a40eb402d83ca079c01643ad8b9a23c21c5c2b715650e26097815a870b24a41bfc12f04790de605f8a1702b50da61b483d915f50da64e88f3886cf08fc11e831506220d9a190c7db0f0e0c841dd41658a5e05921b3c26101150d7e21f8714815302a401c435b80c641b21acc01f01ae02ea1aac31b06b208f21a4c3650ded0cc60fc8a2081df0d5c077432f86620c8e18b808a85f30fec87340a789de0f92027c1a70902029c2b8804e85eb0cbc1ac808a85e3006c01485cd03da23c434a81cb005b0d7c01642e39282056c2978970859b08c4045831502450afe2178093812610c215ec45701410aa61268af8850b018c4c9427b90ee2c9a119c1f904060adc7be422d9db61324771422b849a0eea10cc1f90fd908560df87cf073d082e1fa8452840f076c84d80fa83d31e943ff855e83c3132400287a50f523ff482589068383085410c808a836b123c1fb83ae8367146c7fd41b180d211ac0b9403d800e16e2016c02d007904be016812e835f00b42eb41ad805a19a20cfc02d07e504fe016813e831700b415f4189805a0bd20afc02d0ce5057601682f882b300b41784153805a184a0a2c02d163d04ee0168b6c826700b42ca4123805a28ea083c02d09f503fe016858081e700b44fd40f1805a1612077c02d0dc903b6016836680a300b402840d1805a255a05ac02d06b5028601688f8813300b407f4093805a0af2047c02d0359022e016819e80e700b403c807301b501e6228842e80e7153c219405d8bee146c083405589920d52021c0d102a60a12018c5f5084d00b6021805d0062132c02a82ff005a142c8874055876a166c02a85a909b6017426580430e361ea40d781b103661db4091829701c2056202fc391026500c604781af0362017c285816305fe010c018839100ba01cc38d87a900f2347c28d8b27145634c46968a9119d901e6021808f035e06c4285871b0f52058c18c808f035e06c4285816305fe017459380791a7e146c6ae407980620e445644073811e06bc0d8805f0a16058400480430e361ea42198479035e06c4047805f0a16058c17f804300ba0a6451582ab0a8a33b2021c1af0362023c03981610086081c218808a8087026404781af036201cc0b0800502c60bfc0188391036a010c049808b134a10cc11e80b50c4209a414c85b90c7e0da2021c0550b36023c0d781b100e616a404c84db02c60bfc018805d036a06cc11b804308ae269426580b5053223d445c80790142306205ac05d0996161a021c1af0362023c0398163046e010c04c80550b360e142d6838906f211f4045825521e203b454f82cc8087026404781af036201cc0b0800502c600c41c880550b360e140da85ad06f202d4049804308fa095411b80ed04120b42076c1af070a0dfc15480550b3616a404c84db00ba06cc2bd822b119e01e434f40b5806206bc0d8808f00e6058400488a7086a026402e808b134a10cc23180b5047a090c13d8af707160ad4438898a816b01cc04781af0362058c17f805504b609a405a836911da40dc61340b580620e441044099811e06bc0d8807302c2002401880550b52166c04c8a67154e137204cc08f035e06c40398161070a0dfc05a8a27011609541548163046e17141da805f013206cc01881b50a8600241c482350dda0eb44988919116a027c11540b580e6023c0d781b102c200140da8093144e022a04cc05d023e06cc01881b50a8606c404c8c0700862fa40308bec8133142c016808f0a360c6460a405f8132017c018839100ba13344f58d2c80bf12f402e805f01de03c405a80ed0b8a00c402a859b070a06bc2d18379059a28644118530816b12f405a40ed80622a342e68029072201541c2837904d22b1c1b140db8b7e428a02fc4bd00be02d61e2808f006206c40da81b30a8612f402a8385035e16b41c4837900060024014816102be0b3406d823306920eb40e590f1046e17140018031016a0f0c4ad40db8b7e0fbc05ac3cb08560eba02fc08f00be)) (q (ReplayFast.packedGroup 6 0x1eac14a8299007a011a03dcf2d1e263c846cb81f90076197c2608f41045e0f8c0858693042e2acc20b868d071e216414f8791014e1e1c42a839d21a6180c03d410b9b2e3cb42608f4107c618fc0fc865f00ea32a415582b505620ab476185071e6e042c18284a909b212f424f8a8b065a0772182c3e303f21224132834f153221043e484bf04de1e7418285dc8a0f172426b80270f8e298428486848983365c0fc84c10d260a6c41c84a9021e3cdc0ec87bb0bd9130634b85bd0c7e0aac15a86851d8612f426b8f3707b6130454c829b095220e201dcf2d1e8a3c8415b8d970a52141c01d8f408a530cc478986411e8e09f46ff8f430a4b17cc290c4b30665141e28283e51e6d141626483db096625ca278c4f107b23c841cf85cb004219c227ecf451e2623fc79044fb8b8e0a0226cc5af10da186a26ac5b1213a1f6c7fa83bd12a20762260c8670bc2211a25ac5f31e85123e5348416869f09943dd834e88f32cc42fa8f1688170f64454440387c6169a1e5c4630d71054e00a83910a5214940a9813f001d054e1fe8152850b0a141e58f16850b0054873839120ae37dc142800f07a6007c4d88eba87973c4c2fa85b10fb61f0473043af83b20f6429043a9854621ba02bc5050a02015a1d1c48f09690cee4c18626818303040b3430b8d3e3e22182c6ff053e2d1a17ed08b03b10b86737846b1e890b661228836857f0cfc5248430851712dc82b428788ea19b20efc30d052d06b615f83ae834716cc27081a30ca906a613c86dd067620120d1c33b0db906064f28180833f03c411e877506ee09620cec2bb166a1e443ac8b4c82ff09f422f415d976e176a07fc3b301fe439a0a9c3f9011d04fe00290e6818b2cf412040c380320e8a05ac45509f5027e29e852281071eac5934079901627bc1544073835a11e42058079078e155435d84790b8a02ec0af842f086614d438c8023086a142c0ce85970ac215e41e580730c5a077c368825b0c5e0a1c41e85e304fa027c05a80831de221ac77640b59d363a0c74b854f0515020e0338082813f3cd478e8d931e623c3c2f989ec8107027c887827d04b6130426680b505fe08fc3818243025e0b640418f351f1e0ea47b54083818605fc04140c39e3a3cc478781f90be61842041c305061600043878083100e41ac0d48aad0166151c06180c50af61d2437f8a5c816b20cc5158f1c813f364c6df817f013e13346de868305560c343b5409f95ba292c3538a4c80f3155423c85c502ba10cc217850b0a56149c03c809f016a118424a83cb097a129c40390450f5604fc32481a31d0504fe0d18e16822b27ac7c640b5813e11e42198527085e14ac03c846108f210cc293842f0a5601e404f8ded1caa018428585c5092a04541e5409f8b8a0f1c23c843302a614ac293842f00f2142c011815d013e3bc477685f3071a02d40cf83cb097a1c8a05aced9016a2c44314409f8aaa171423c813f16a2163c1e384330a5610bc04f862505fa0b8426a83cb0a0e163c31286f5085e20f41c687610c7e1974460808a813f100c2e28479027e10cc293842f0a5601e4285815300460f1c0cf83cb097a13f42539045013e36fc6dd80f78be6409204fc94f0ffe1d543988807023e000401a809f01ed100e23c84330a4e10bc295807902a6008c0ae83c70b8a3a6c7418d751d2e17cc1c686c7080609f474c854f09b11b1e74a8b11040618a655a862889e707cc59a407388f217142798073085e15c422a8078816b3b646c382031dd501e623c85c500f201cc05a808f0796135417e44f3878e11e42e283cb09e610cc217855108c1100e23c85c50a5604fc0cf840285e70bcc32e41a3856a0a6417f81a28ae315e42b842fd878e11e42e282fd092e09aa35cc34f105a176a1a4c7bb12050bf61e384790b8a18a40ef86b9069109ae31283490dee18a41bb8b10834708fc120826b03460bf22edc2030bb51aee00181528d7311e42bc843280e711e41f78073103229f2039c47900e50836106820f0115195e32086db0cad1ab639f89ef14dd1aa626487c081bb037406f89a68d3f146c7c7468780ce376233ec06b00d2375210ac4b3042919ee25e85408cef18343c8461b8c3617844ec45af840a16ba2c1c46b00d21522044c4b301110f46005854487930f242c183d08ce711ac123466f899222222d0c17f0acb132c07d4207893e108a0e0c7850f221592008c0110175051e19f8b3c819f126406740af83822da2056c0ad040e03ec2d08757015e41b2056c1470fba0efc05880ad2019051e84680010156076a027c063136205ac25684b111421524836870b093e1da439b8687028e0204183804e89cb0adc27241e983d203e2336c47b011d19a679880d71dd9198603489968c9b3bbc06b8f328c9717d44b6464980c241b2323c77d1269188e2fa84430095188646884ce8aab00240a9449b856e2a521c1c6b901d10df628d872286ab0e0c1be825906aa08fa076c43d101e0e7425483d301d9100e26a83ca82ab15540aa43cd8bde126c20141e38052173400a81af95aa0fc40f181af0799078e0f18a808c3708140de4181872a0602041c06701050fde12983f682b30e340ac41a780d6069a1e2c63f0789184e009870c84c3098435642ed80261c7a140c013050103be17680ee8c17171c13645df801200140dac5bf036907b62e380090a8a) (q (ReplayFast.packedGroup 6 0x167a0c5c365014e00ec78d85f703163c541d48d8f075e06bc78843af89921b843ff8b8a87530adc1cec2030d19062e78d803b0a36062c1c7cf110ce639820c5c2b706960fbc6c7818b00d239820c5cb430316443a1c3c4c9221d0d9641180a6835f005401181ae83e31ffc4e140a78076029c1788f351e1e3c740f883639e5e0cce2fb862083e33cd479985f713524094846904503e2364c16282cb1e550c1623b84bd0e2e2e2a178c13900750b6e25484f6859713245c542a985520f3a162c477055312f45c5426589920df210bc5f70bea3d3a089c1fb022507c60fc8b36834317d479840a78076029c09c8f3282af055c288905d083e18e2053c50d0076029c0d08f1c83df267c79241bd9e1e3c5478884c908f1029e01d81bd014e3cac0f1cf31099217d484e90251ffa411438e89e1077d029e0e284c9056e029a0e2c6151e7506f601d8f0f0c2a3c5a0d0c6151e49062e33d8eba82270adc34640a383f21a3201dc03b0b8e00ec0d0818b014600ec0de81a103160b2c76181c51e6e044c32183f30e963d020e2c03b03420f9c0c540a381463cb20dec03b037a0f443af41bd8342062e0c588231e5906860d081bc83173d140c58f410a1a0b120c5c1130076062c87a4113837a044c0d0c4b51e8d060e13485c70052078c1e4858504c21742089c03b022604662e3882282273c4c796811303063cdc01d811905560b2c76184cb014d0466089803b0b9604640b6c00b0ebd04667898f2d022605b47a081831e6e00ec2e5807503de07cc0e284bd09963b0c0d08118838b124479b416d8c7e060c79b803b0b961a5c10483870d0a3fc40058d97097a07bc0f881c507b60d9454c84a90265044e7a281131e5a099479b84c90556085c01d85c1055205b46cb42a9899206f46548cad07b608bc54c87d30fb212ac257900f208a0f741ce84a70cd61abc2b38523088a3d0a089cf2d05523d0408982c59e6e084e264849082273c4c796821303e600ec2e6802906c6044c76182b91671044e03a81130343047425983a88227044c0d08118855300ec1c38d97060a141479b421380760eb479b84c90426085e2488f40842700ec1d68f37037a17041c381ef1b2e002c01283db045e43d4761887f0fb23d1c35a8b2a837b084c1678f45042e06f479b428187be0aa20dec1bd0426006c03c4217842e00ec0de82130052006c1c8845a842f00ec10981bd05e20c14162820d054e094c40242139e5a06f416d82171e6e084c7a0803b0b960a046cb83db00ea146459884cf1d8612f439a86cf004a0b2c08c81f30b19084e01d85cb0502365c1ed821309661b3c3a28ec285b73d140de82171e6e132416d8b311e810b6e01d82db0a0a365a10bc1bd0076184c6cb82171e820f8c4dd4217807606f40148189002e37fc25983331e8506f601d821700be06f2182d143007509fe00a8079899201e210bcf45042e3cdc26481bd0e3a01e400c8dff00c239a210bc1bd1e26085c7a08f13037a00ec0f18d97043b08143234217807600a40da80191bfe3d0c122827f055620da0decf131e5a085c79681831e6e18fc18281f3043a3d041ec84cf160a2e8482c8799095223cc0de421d83063cdc18281f3007608746cb83db099e2e8482c84a9037a0a6c41c41838c7e060c01d43058076172c3678ec3060a3cdc28c8f410076172c3678ec309961a5c2f783d314c90c1601d85cb00520eb41558b38842f3c4c7a282170c8d09fe2a2803a842f00ec0f9821703e600ec1028f410b820c14014827f1e6d0c16384803a84ff16c43ed822e84cb057c01d422f8992219a10bcd9700420d82023c8df126900ee01d82cf008d079e360878304b64064351404780763c847a2804709fa039c79b8a850952079c7618b4116661ffc14d8ff509e61a520f3c047007613f47908f4501ce3cdc1f881e7097a16b20f3c047007613f47908f4501ce3cdc54284a9056e40d4251829b0ffe1a547fa8898833b0f4c57c4137854640d2023cf45026e011a073c01b0cc6039a09bc03b1e42365c09b8f410716080c3c887db01ce3cdc79082b70d1a12d41e38f46826f00ec00d8f21026e07cc59b87910fb6412c0738f3709de01ec2548b411d8504de01d8f210d2a0a6c58987a51ffa039c79b83ef09de16fc32885ee81cf006c13f81e715f101ee01381b4808f3c846cb8f4506623c4a01fc4cd033900ee7908f2d007601ec10b80471e6e12cc0098075007e3d043a583d90f260e7c76184bd0f921f4400f800f0f3a1d4c3d585b501ce0aac55083ae81cf18fc08c8685023a1a2c0738b0b0bb900fe31f8013007e0a3c11285bd0d2e2b8419b81370bde0a341e9808b0e8a25cc76184bd05921a1210bcf2d1e26085c79b863f054612cc37584f105563d042de86970d0a12f44b984a307a61ff44cc85ee842f3cb403a85c900460a8c2598b3b16722a8c76182ab0ea621f43e3407b9e8a3c84796803b00f6011c79b8013096609fa023c013008d042e15b89090e360a6c3c88899039901ee789807b1e5a3d1479082b71e6e1324053c2a3096640d203dcf2d1e263d1479082b7007601ec2478f4080f7008c15b85bf1671011e03a8393172900ee03d803b1e5a365c79080471e82048479b84b304060f8c13285690f921cc47fa80a91cd1011e31f85bd0d2e12cc0878f3707b625cc25e868505560e7c3e487d11fea) (ReplayFast.packedGroup 6 0xdce2d8835da0961f6c264857286130f6c36a814d0a910c0e1b78eb083c70dcc06181e3072a0f3c439835d06063a6474a82a30c2e0c2427c4303974e0c0a1aec35d07a32e9c46141858a92201c1e98184879f0f3c0bc404783f6011a1e7c66f09920adc52787ab0532412c26343c982fa045a1d7c2a306fb0adc48441038966040a1b9c1e306e60b2c1be8de103f6162c1c78de4874b15642ee438f872a0dba1bec067072a235c0de836f1c890dce031899686cb138c4c543638fb6412c19a435d84123a62181c8d5037a3f04033830286af0354461434b83f61a2219ac7af13de2be2198c3db06420702184c50311110c0e00082d085fb018c0338de085c3000438d82d19112140c4c542cb872a1012142c1fb0e21099e2e182a883c701cc0f1423591ae1c6c0e08d7882b305644e7832c83c70e540f190f481270e9400c845701261b420f1c5bb03c628240fd85c314423a8a0f1c5c31faa3a7c0dec06702f1067603181798e36293a008c01f002103c6017803b01e205e40de819d03c608d42fa85c71e4908d603a8267000a170c2e380791e4d067603a8f0f0b86171c78c8f0d09921b8415b87a50ffe409c3d782ff09520b2c09f87d9033906f609b81bd03f617142e18a211e7907762e28f2a837b171478840f1805e00ec07881370b86171c79384c906d6398a078c179007600bc07881bd03ba078e31085c303f6078c73781f180d2235a0f1c4c90dc20adc0f882fc83bb05e401d802f01e206f40fd82350b863cf415b868d0bea3cea0dec5c30b8e171478c8f0d1e2206f426486e1056e1e943ff90270f5e0bfc25482cb050a1f640ee417981e200bc78a817903c50b2e2d9904514d5099e2e38f1c846b171401740cfa04a033c4564217863e16520f1c5c71e4505e62e188ff1e9104de2e385c51e3d03c62dd802e819f4064274405580ca37ea017c0cf00aa017c01740cf826e00bc01d80cf02f2078c13480f116d200842a281f305560dea0bcc02f00aa04dc067818281e309a43ba824106360dd41bb8357046a07aa067c13700aa00bc01d80cf02f203c413482170596000c3ba824105fe0c6c1ab835d03d6189c2f390e70952099c5658ec082f300ec0bc8f3c859709a42a288bd0d1e0b420c1c02903061512133d09d1ffa1aa44e58e4e83c73c6c1c78f18834b1f6c3f882d6831f0ae446e413790460152065c2b92035028e2668b8a80ab028c02a802f0076032c79586071d7e132c16540a380aa00bc01d8137031e09a40d280a300d220d41208e6d0636267c13382091cd5028e836904500823d3c0518ec6838b132c0d8418f826e0ed402a802f0c861bbc134832504c20f04249847d0afa15dc19686c302360cd416041378076071409b803b038a00bc0c782170605071601d850d1cce01a40208f3a831f01540908f1080ab071402a818f1e66078c01d42cb86d639920c7c03b031e0b2c0bccf510a3617dc01d8e6f05c205e2165c4c906d6168c2fb8e70831f00bc01d818f1e9a07bc737418f89920c2426485b10fb6412c35485eb094e12a4285818f059639aa0c7c3d916ae103c0c742cb8c8243d40058a9d05960a6c32c865b0d3a1b6c195858101150c262fa836b1cd901560e2803b1e1e3c6478b85f5087a015473040af862602ba0e2c0cf038a3caa09bc1371e7d07160e2803a860700a416e42f1848620aa16ec2a305950b6e1ec86e685974094267901920b218720f7c5f5031503c6012827304d2182c0788708831718342d840cf82be00be067803b005e3c3479480a78bee1c9a017c823019e029c0178f1d007604840f78f1e814f033c791802f031600ec0538f248317062c78e42a99fea3ff437781d903ae0aac12d832d090a18b2067c0cf07221d7c017424785fe14ea0eec9d91b1d06ce121900883170e44861412987220272067c0cf025200ec1788f0f06c63cd209bc51b0bee2dda094c0cf005e00ec1788f350bee16c47fc904b214a13dc5c584a9097a2dd41e286cd0dbe17c2076c0690365033e017803b019e0bc479885f501da188479740ed8bea190c37780ec8227091480440ed8d2e0f941e286811e5612f415584d4819f00ec78780cf1e2a3c5c21e85f50a1a2d5c78840cf80763c5c053c5f51ff216c43d687870bea03b2017c03b014e00bc06783651e523c9c2fb9025208a044c1658f1e82273c3479185f7204a41144d49059079228a46c840cf805e3c9c053803b10463ca42fb80cf04ca3c7a067c3ef0bee409427b904509520aa40018890805f029c01d8365005e3d4478c85f7019e18847a440cf9ea200ec2fb851b019e366c16e880c819f3d440fc85f70c8d028e2658b8a805f0d94053818b03ba00ec01780a3019e288428d81fb03ee07d46588cb51e720adc82882a3048e13241818309206a1194234863306e5033e79f8f4b056e132437081fb05fa1ffc4e1909c814700ec0d780a31b32044c6ce40a380760adc10b80a2805f00bc0678137099204a209bc5f706f904a619883af1b29033e79f82b709920cc46ce880d095204da017c34b07de0f3c01782a316261ea48258b8b097a13342a08d80805f146c0fc802f00320b6c448402f805e000c53384bd094e1ffc7fa8b36805f0fbc1a5889100f62abc09482b705a6033c4778949005e2c6a1e7c3311b390f261f8802305510ebe16d880c822717dc08943a983e6))))) (q (q (q (ReplayFast.packedGroup 6 0xe440ad80bf06f2096c1218efb0c12051c6e141bd809a00c407881b3040e06462e7839703ee02b41c3806908d6160c306836b0e1e1e4425f84c320d6231c05cc21903b602e405b82b10322122c0de4387872202741c88eff070e051c6e34387817e090c0ad825b0c1107de35084c906d607dc3ed904b01aa2be483c83350f5e129c23f846d003213b429e8c351862148a0fbc79103ed081e330820685c70b840d942078366013401880f1040e01841c3836506d20d2c15b815b017e0de412d82431c76076c17187891552370a1c3c04d006203c41c381b287130adc4ba81f6870f0e44026838305a20b221c1c1f70f1e406410bc2a31625081e1038365042e0d2c1b4c5c910450d961bc8fca86970de47f042178cbe09ba103c71b0f220e4404e81f711563f3a0fbc2b7119506ce0fb81b30272268474b41f78366013401886a118b6317c0fb8e928367013401880f10366081c33080bf06f2095c1218fb7106e0aac15b8fbb0c8616f41c486ef0919081e10b804d0062081c0784217809a00c407882a3017e090c0df877f0f0a1e0c7fa8751203206ac27282a3017e090c0df878520960c6435081f70c023504285811a83ef0a8c25983310f0a1ea449a81bf03ee07d410b43318f0e412c1984217852a0a5c15882168367013401880f10366081e3068206866f05f421c41b3809a00c407882a303661a847138c351862185c25988070fa20cc630084a307420e7c2b1853f09ce120c29141b380c206cc05f42078f0a0a8c51a81be82af11ac03481570002160c1b587f30732081a175c61f0d9509361c88146846b0934354403185d600c40268331046a01ac006833711ae17942648302866f11ac035871b00021fcc3ee800d0c961aa41b78336846b013401882eb06620d2c035807511ae3a7c74a806b107612a454282348697013401882eb0cc20cc219ec5c514c50cc619881591d4d0cc6006806706de09ba0f0c1e116250bae3488030859302747e742ad8dde170c2d483c0855342343d584e485230a8c516426f91ae0ebc7f041a7825e274c04541a5886a2a5a0cac5c500462ac20a5c1a50b6104f62de8ae8806300c402683d1027a01ac38782a902961c742fa83311d5d052e035906d0ed2069c38d87910f0a0004403851d070e3ac463581fb207a2f4442e81bb055a0ac4137829f052221243e287410296130c0ca42a9827a01ac000880705520bac3e242a9827a01ac28e838700823ad209ec2c91d4e07ec0c98eab0c8604f472c88d70466095c46882511062133c75485c30dde0aa4340877f0d1606ec2ff85d8859323fc75586430b7a04f472c8697132e08cc12b863504a30aac16182c90ba60944045433791aa3faa198c1fb04cd00c6018804d07a20cc419b833d05c601ac11a433d80d6235c74f43379d3a3aa475381fb05c635dc0e088d10f0e17ec41885c5066e208c749433787c60cf4481433187a2013419888b31d42190439481091d210cc64598e9c85c70e4c5d8403180620134171833105a208cc19b8ddf0082378a19bc71b0f221e1419b86231d5e07ec59b82cf1d690cde754834b1d4d0cc674e8ddd0c463a82171c03108ba00c4026823305c20b8c71a80411c610b8e38d87910f0a0b8c28e86231fa6443c0fd84bd0e222cdc155832d1fb10b8e7e6834b1f950b861c8840485a30e4445542cb84b6290a018c04d059608cc0188e27008238aa018c0311d26188c74b403180021fcc01882d10c4622cc46b8fbe85a30e4c06a87851f721a240fd88ab1f6d00c67d78fb10a3a110c01842cb809a08cc83690450e161d3438d87a909660a8c1c1423380d6019c50e41e3887e12cc4d14175817a0f7c101816595061c2a026c153009902b626582b50159054e29789410632266c0ad40e59446059404880be809b013407280731e2205441c78f1881cb0394061804d01ca054c0ba8151071e3cca0bac3950a9a078c03a83b5002205d41b483211185078e48684051d8905d603a8011066226ac0ba415380e6054a0dec3e90f7a1dda0c2c4cb056a22244c5875b211a1f6c45240e581ba01340728df71cc201840c281510e3600041688f18830b037402680e500e63c420bac1511b350566151804682a721cc79540e581ba054c072804d02b205441678e0482b301340a988731bf5054e06e80e5009a05440a9899700c239bc32184a11cd6234444484bd1cda0914271841682a7265c03088731cc9039602680dd01c9051e06b88fc81cb01cc6fe8e6700c20e540bc88d71e7a082479c40dd82b602fc0a382e2818b01845af40a99ec20214766404d86ca06f40f1804d0032115c368843108c6142c8339065097a02a40ac8e7e8153019c5928184809b06f41b281e307ca000438d8179009a0b4473f404d83c60f9417081e302f21c2c3a6871b0f22000409e81311c263b544c5888905560b2c7be80a91b52007c0ba816b009a0bfc148823f01c603a406284a9093e0cdc0a980dc809b05ac25e870b0e9a0fec026849f01c902a6385872f046615d41ef80a886cb06f41f381e3072a0f3c227813d03c6019c38d8b25111212f422283651ed1111603a83651daa00441848da8887b0aac4c543e783c60f940de80010e360f3c4c58889055612f4165832d1ed21cf47be41bd83c60fcc0f181bd07cd0fce0398e7687cf0e54039836f1ee10f9603180671bad) (ReplayFast.packedGroup 6 0x126402c405582720f1c02a805d01f6004c187802304fa06ec1c99133014e17241c9800f163a04a2053c393032a44cc05384eb026a3bb20cad133034104a62758ef081f70f1c02a805d01f60654100830f0cbe0ed40ff81b300ca38a4717812908ee146c15182b5097a40a425341b3836611dc17484bd09ae118c0b982911de106ce7e181b30a360e02100c02307260b9c1008aa71ec908061c98351040201a410b8477097a3a6c30c8b8a842f3bac15182b5052a1eac42d8fbe8403008c1c982e706a22a9c0d94195878e06542fb8f6b1186183474d4195832a07720ffcf6b068e0c147b241dd8e3a06ee03480651bb506867e482191de1065602a80fb078e01741c98351204a40640ca8f65042e3f020cad025208a16fc23b83f5058a12f47e482bb1de103ee090805d00aa0f1c2e78393032a16c407d871d0c420d1a07dc3510c423b2c6658f69099a183407d41958bee0f9a053ce2b06ca37b202ac05d02020ed4053827d1bf601540ca8f351e6204d62218134832b0e4c1da81dd0026430c79982b703420d2a053c1dd005d0176053815f00460e4c03782e7078e003c00985c5105e065402e86791ebd065633c8e06814f04842e2815f02023c747c680230726029c7a98013001e3e2c06b85f51db2409426690451716105a053c50d014e3e3a02ec5f70a3610fc1d78a7700b904060d7812106f209c40ca839304de07fc15b81bb0b7e11dc08084bd21ea11bc7bd41bb84e20de40ca826f03fe06ec011839300de0b9c119820104660e3c7bd41ff80460e4c03782e7010a06541da8d3d1a8210e471f8eab164a201c3e884b30c020f8444384a30a2e143c2238592837709c4350819506f206ec1378023072601bc173823303fe0806009810a83ff008c1c9806f05ce08cc15b8cd319ae38347ba8e790e2241c420f85f9040207fc183830121d509be011839300de0b9c018826f0b7e2ce415b8fe908b638fa137c023072601bc17382851c7e018c137428580460e4c03782e7056e08cc1c780311d5a39041428fe2837706541388379037610544968eaa882b0adc20a892d1cf11056009834a8377008c1c9806f05ce00c40dd85bf08ee12f420a87a71fd110560118414837700c481284cf0ed206ec7f48e3f061a147c82941bb806240ec17f830d03763f8a1bcc393159206541bc83c707070e0c7de4379832a09c47dd82b70b8a0e4c87a90cb1f7909c60ca827106f217141c990f508433e842f98f9c84e30654227844502be17140ca850d1f4212cc0db82710841116e259830d0b210de62228379032a008c1c9806f05ce113c70d85211f39113e3098b5286f30e4c4f5844f032a0de4098815f0cea3e8418684c4889f11140ca8023072601bc17390f5116617347cd8e1b0baa3e72222c19502be3e2221ccf7902023f8221bcf890c263d8a20fc02307260b9c7068e790966283a20ec5f31fc509b6136808a832b06540d7c5c5035d105e87a8f8e832b04e40ca4415856e2ce20cac3c7061e06521c0d08f070102be18b8269015d0fa67dd8f891f6e064c7b143e79f923f0c0c98f6a87cb2c3c5a443cf8e361e14427405580d601521d4c9631dc90d26032804085970d2455942bb899e423415d8b35075220720ddd08d20b207ec58b82cb03750d1e70480651ec509c61518f5683ef0ae446e886d022103ee15a903b103a1a342d888dd213a1bfc3ac8ff501f6076c1a3827103ed0ebe21f88250c1d0e6603088da871f0c3483843899e0217cc77e43879c8217cc71e43838be63ee21bcc15f1f3d0db674380311cf10da676780311db90d962fa8a5486971a3458588dc863b0adc21b41cd839a1ee40e7430f8bea17dc7e342df880e07cc0e6829b145907de18e82df03ed0c0e2fa85f71f050b8e0328dd685c317d42fb8f0a85a317d42fb8fee82030404164c393090d0afe39b870a82eb01840ba42b184f20afa0d4c55b03510a7e03a866884bb019433e4031836e00c20f4c7d91ffa1d5c0f44219899a0ad4516895901be0f0a108c06b132d079e0fc82a303ce24d2044c2a30111012e0258a591075082e2648722840f0c6407841f7902609720fac2b70b35064620a89ca825338946f6820b1c5902762df809c81730bfc1218920813b0fbc1b64031809a00c407880b9013a0b8c06b82a302520ad414a87a3042202fa094c3791cb50276026803101e202e404e899700d20e0c1a5837915e61f5c0568364813b013401880f101720034004800500ea04a4034809d036a06441c182c8813b0a8c04e83891f7504a601880b905c204a20d9c2911dd504a638d87a90f2201d40068129013a1394056864c828f01a40308e268253003404e871b0f221ea427288ab1f65027e233846d09da027a05cc04d006203c40d980b902520b8c0fa814707220de418141478d42051c0de82b7099e423446541bd883e10748334129825202e4026803101e206f40fb8379017206cc1b48eb083ef0de474f41f586f23a9a0dec129017206cc1c8804d006203c40ad80bf04b6090c0de881b1d3d06f60fd8ac2825301340d980b9006203c41c182d102523a8a0a3c2b70e360df43c887a9053e2cdc0ed902703ea0d14187825d0f3e1ed205cc20703660e5c026803101e202b40a3806908d6160c306836b09ce1e44261870f20d6056c1bc825b0171051e026803101e206cc10381bd015a)) (q (ReplayFast.packedGroup 6 0x3ddc76785f3019509662f980a681ef0464096826d00c2385412c901901ee3842136c71b0f5209662e38269106a1d8c120825905fe0a0c352829884c30f7417f81fe82270a8c089425f9ad617cc6b6421b8b8e09a441a838d04820c5410d41018fba0402125c5f50469091e17c80b484370b0410d808a84773a6c2f98e96843b35fc2f98d7a842b0a8c10a40b9817209020b1c25b02c5044e030811284330e543f5414d8daa0fac41f40fd87b61b540a680fc82d311ac59287f31076147425484230ff6160a092c66f1f9102566e683db1f8500760c1812d02be007473b80951eda08147b94095825a057c6d1801d02d23c440778003001200940928f611cee0d0c1348763096609040628e0b0b1e0e3404880d30a1605543c08094824b3b3473b81250276142c70580610a6e017c7b841699cee3dcc0778025158a3b320b1c50b0e161cdc387906b017a05cc059840f02fa02040b48162842f22fc12042058a3617dc034860d1ff621a42318269064a091c12041c1868602443b14183804203ba096c2a302590586033891e8123024421840ef84d21d8c2a2836101de0902096c2690ec6090c0968826812302440b0407187c61ccc3c3803900e2240a0b2c0d51ad102be03080ae81bb018412283ce815f02f40b240a9886a20aa00ec1ed040a057c08c801d1eda09a40ad81c11e21007606e8f110152009405d85c7015e20d40c1801c840b057c08c820501ba21cc74883d11e5508161028e910cc23eba102c6a1054626cc68e8d211d3a12cc4c48331118502be2e38269015e09020c1c025071a09a40c186ec840319ac425909c83e3132c2d8880b0fb607c20ffc4c90f6d07c62548801027d047e2e3802e81eb047c07a906c83bf16645a641d587b20f6c6e141c1969e3d820dfc1791ee10386033830d0a3e2c9438d906d100e1ea43b48aad029203840ef4125886210cc21a845708c6382c030882b0aba04920dcc4b31ea506ce2598f68835f01a417141ab80c21c720d0c0010cdd065612f86a8830709cc2e0826c82e7018409240e58552214206ec0e501b905c673980611c0d057621a834c824b02f4555870e81c70c340714101900e0cd204ec3df0139038e28f83fa814f16c482584cb0ade04aa04ec3cb077501be0ae8ab280bb0f6c19085b080b30f7c3fa40558a362112014c40d00aa00a4018805d00b217dc6e981c10c1a3ae202cc05d00b200a40188101013a07e40378069014e000c4488eb90952411c4b040a780ca177c5338773097a39345c582a3209617a2037c001100e1fcc0538003155e224421a84a900dd029e1f78a6714fa12f42318170813b103402a809d00d235f204ec031081a01546e983ef0b7e0a8c38b8a2d171619ec6c5405d805200c42068055056e01742fb85f503aa374202ec029056e0754014818b020201641f785bf081a015438e806500ba009c6b784cd057501762ef87731ac10166014803100b217dc02e8fed03e23ae202ec5f7056e0754018840d00aa37340fd8d7f0cee2cda02cc0590052103402a85fb0c42372a02cc02903160adc20680550e421a32014c10100b200a40af805d0bee06e43208fac80bb01640af8029020201740018aaf11223a3421a84a9024901be2518425097a038a02ec059081a01540af8db7020200a42ef83b514fa06d404e8463003201741518e211d1a1834053806e805301641c98183005217dc40d8fac805300a402c8183043a3e92014c0590202103402a8db70b9a00a40b985f70356374a0b9c059081a01546db80290b9a0b72092c06900020f0c3f984bd2226038e23180da80b30494013802901c606bc0d0819500b1049608081bf036a00645338a7d08c612f40d7815f036604944178172836719840d9412594ce12f453e846307de049474741bf830606bc07182a3037e06cc32382051d1106fe034885f1f4e17dc28d85c5108906ce2fb8e8e830706bc0c18100824b01a409241af88ba0402092c80b024a26d20d5c1af143505c62518425024b12a421a83aa81c7103402a83c701c617dc0af8db881c70f1c20680550b6240945828751209640641b890210546191c0d588dd052e06fc0f982ab05720abc1598275063e0eb45fd8db921d6092c27b8b8b03be44b48558725096212b433381250be2038c0b886d6835f09a41b086ed0512098435f823a820304e40808031035e3f242fb840d00aa17ec6de41af82020adc0ea8101081a01540188dbf0bee062c6ba41a19d1e01a477282b9099a0ea20cad04b0c1a3a3c74680a31ca504d6034884482530ae45a141018272057c1c985c51d0601a400089a9082d03ee17f8b08814f1ea4046406f80ca10ac19b8ffa80b317dc2d840238202008c1c980550076029c009806f07e20ec45aa855700b101be053810100aa00ec07d8013059201bc06b8ee914aa3ee42f9833d1f7903ee05381b700aa0b240378436814f06bc07d8055014e3d8c09481211ef104a601185c505522a8a053c023014e0154080803b01f604d47dd81951f6e11dc1fa84d702523ba20cac023072607ec449837b1dd20aac22980d722561f1a09ac055054603ec0188fbd03a2197c15b8b1307d21e943d484771096412c25e866b094e1acc357903a82530ad4240837a81f70154011815f1f123d5c053c5c50cf1016613e805880bb04dc0174055835e015202cc45f0b4a) (q (ReplayFast.packedGroup 6 0x30e3c887a90e8d02ce295831502cd02ae09783850123090412783150115020e1cb83e4805306dc0144037806e39f400e80371ce6020c026836d0122185473a4091803a00dc7398083009a0db42fa80911cee190441182cf013e082c73f4091806e39f401b80911cea020c4598e7b003a39cc026836d0046100c6b8409188ba020e00e80371ce6020c0488e79072a05444f58e7e812300dc04881391ce9024601b8e81010617dc16782651cfd020e01b8e8107e639e40418e75096618c473e4083806e3a041f98e790bee39dc2e2801d1ce60b3c73f807700d606bc0558e6100321f0c7284037806e00740418f55072601cc7ab8069012202cc7a981b9080a3d643c680231b3d02ce22e8f548123007404180371eaa01cc7ab80691ebe146c048889d1ea502467af807301223d5c03485c500ed020e01b8083016601347b68069009a3db40208f6e81673dcc0598f6d01863d8425982e51ee20aa432740c3859e3dc452780d50276382a059c0690a36000440386011ec20b3c0df4083878e020c0398393023e27ac7bc40ab8552201c051408380d20e4c0c585f713d602aa03bc51b0002211440387f300060694213405d886a0bc201bc01d006e017403b80831ea601a423582771eb5020e235864110460b3c7ae809f20cd01de02e8037003a3d5c1ca84051eb201dc7a982e51eba06e42b64077803a3d5c16780c300ee3d7202ec037003a3d7c02e846b00d2146c2fb84290fde411404186011ea5020e7af86731eba170c55d8a1a80bb007401b805d1eba3d5c00e83730be63d6a03bc171034101761728f56806f00dc02e808300d211ac059807720ce055c7b440b3831617d4320846b1046027c8338f80813f1034285851d01e20c64175815a80ef103428e80f102b6096c03b8f6904ee3e02041c03700ba103401c846b013d017602e8195025901760ab82cf081a053201bc01d00ba013432080371ef2132415b80831ec602cc7ba85bb13160aa42e987db2096214483c81ff0cd6118c11b886481670adc37084410f4a1ffc3ec8261204d020e15b804d0c8204247ba86e10f4a1ffc81382ff01ca07fa01bc04d19a6335c16786ef1ec600dc70680610e1e099c0de81f31eea04f431b83c4806f1bbc2e1804d0c821a841c68257006e069c1b4869905861a0202ec0b301fa01747bd8f7909920adc154880710a2129c33586af0d66406a02ec18502a23b547c28f6900ea03140088da91ed2020c02e40c582a23da40628e1281fb07042e1863f0d2e02cc17281331ec603dc2d884cf0eb242340958ecf0966202c0b684bd01fa094434241c181660b947b18f7507b203dc4dd41339ec6170c31f8e0d00c2035400087dd100e06f47ba86970412262c15586850d0212f437a87f50946219c1e984a91b4a04f41138132837b383403081b380021f4442940fd86221c0a059c2cf01663de415b82a91316040400c80fc816705447c2813b02a2061476a8e1300c206cc23184330a160354071898b0166443a0d9c1511c2601840c28ed501aa038c4c5900501673c6401a824d1b51027e83284bd065a0aac306898a8073142c28e8207023500de15a898b09961f6c3ac904b102e1cfc2d084a3013e129a01ac4bd05561c2c3979015216a02f401a83b7007200dc0e9811d079202ca01ac2ab00c21c2c39780bd02e610ac0e9817d09a600d205dc01f017504ae09582b5114615920c1d04b0d5905b63589048829b3dac0768f62825b03b47c2411f81ee126a07ec0d51c1902ae0bc8f8481233d7c2fb8f56810717cc7c0405f85c20e2202cc9cb037a14dc20c82d4804310cc217857108a209aa00ec059025a03bc0128e51004235c4096805f00b239e400e8849023e132c134870704823a0417f851b171620fc51e87ff035e39fc7fe821b13b239ea02fc0ef003a04b4134824105fe016473e80251ca2020c73f805f04b23a0202fc5c70a9501662e3805902da03ba02cc01d025a09a402f8059030603bc01280210482071417f83db0b063de407e8ece80bf02ac00e812d00b2017c04840fd89a21004593409181de00840128763068607b41ca80fd1b0602441048ed481230f6c1eb84c9045e1fd475d87d900c241146f484a70a16024207ec26904820bfc0778021072a020c1048da903661bf2055c01d025a01640c1805f0b8e03bc1a18269106a009401087790482070418d80ab01fa3b5c76880cd0be63b4a07ec5c704d2070407780210ec620d41a181ed01fa01843028da71c1e1bf41c6809109520b040458a4903d61a6417940fd800205343ee89b71b4d02ae12082ff076a137c1028ed11daa360c26483d9015603f2102c3b501063df46d487f9029a0f64055ca3301562baa0e0c37506ee273c3c54059825a060c02f801d1ed603b47b180ef00b200947b28ecb072a09a412082ff010608247b44083810619ba02ccf6b01de002401280211d9636842658ac507be0164787887f00c2142c0e08e088307060c202800b01dd060e383818300be0074096811f04da2c943ee842d040909b60338f6300823d9a102c1571eea11047bc4183872a1ba208cd0f1153d017e0c1805e81ef0c0c7bd85f31eed017e07b81190276007409680ef04d2009412082ff04da071402f801900d211ac0b482050aea047c7c2821b1efd017e02f8f78838b36ac6d281c51b0509b6264836b1ef6) (ReplayFast.packedGroup 6 0x1c61fb807080f711440a2824680e316ec099847b050e051417c406f802608e40c182ed04a6069a024c0d104a60284228801b03060fdc0628045828a081201fc5f7018d00f613e803d008a012401f85bf072643d40bc82a9099e0e1c03084fe807f00f41e38049007e09f415b8045007a008c4c581790936047c1c1812d00e20e1a01fc01b009200fc12a831c807f006c01f803d004e01241c9806f02f100fe01e8023008a0124085831d04a60adc0cb898b0156047c56d81f3007e37c43888e58809309f401e83c7008a012471f80fd0b620354755406fa266065a02ac2a504460722027c9eb1b79011613e804f00d2019402286151bc50116027803d008a01bc0dd404f827200f4022806f009e1c6c3d48791000221443f985bf072643d4187807b0006001402a88450d6e144c28d80c11c5e3bc468b87df021e118c7e49103056e409c1be8b37097a076c335829d054207f41a2855e80f701bc2df839321ea0c3c16f810b037e009c08788450a363f22037c01b09de0fbc03d8aaf096e021c26d84dd0746036a022c27d007a008c022806900ca35840ca806500d204846f185f5073a0adc0e04045809e011401e806f02420232037c71b0f2200f401380eb072601041c581211c9228c47e2801b00de038c1e38fee80df1efc0074045807a008c024806f00ca07d40228195040602542fa839c812b37cc01f8e48808b35ac6b185f5008901be024806f011b1c6c2d885f502f23faa037c049009e080c0208b71080e0adc784404f807a008c1e3871d0bea17dc6e84049824200f2022c61514aa006c6b3403d84fa013c01e80451f5e38c47e684b3141e3a72022c03d008a078c30a8e34808b013c01e8e2500ca01047d8403d807a01143208b2f000e2b840618705034d011601e8143013a0114024806300c200ec0ad80bf04b6094c2598ea701220d3c15289131aed0126000871b100e1f443c887a909ca052c02482ed030602341978857065501260ea8170808b38f471d81ff008a35a400982ed0306069c0d28196808b0f6410180491c7e0adc24d806f0bfa0b2a01ec143009e02740738095007a00ec0318e41070e2dfa01ec5bb015a00f40038013027a0adc2e982530386071c048869d008902560cb803d034a02441528913027a126c04a84fe827b3f9471f80fd03a6371a01ec63f0b8600f40d28091027a0e12073c0010e361f443c887a909ca051c0a580ad01ce38fc07e821a8297001c00989eb1b8e3f940f28e3e828f1c740d9812c8287013c04e8143028e1c6c38787910f5213947dd89eb04ce001c0f980c311c22b6c0d34143837a051c38e4045840e17bc2ce8501008a1972073c9eb087a053204ec139009e050c715806500021c6c38787dd10621e443d480e709ca001c7e2898b055605347df814b061e027413380c31b7607cc0c188e1034d05362db80070b6a1a5c570843b0d020fdc1c2414b8a6238aa0a1c5f503b904f615286990491039e4f584e51f8902b657081a50121013e02780ad1f9a02b4027839101ce27ac7f240ad809e02b471a806500360e444f5810b1fb102b6027813d00ca00043f987dd003602b4073839113d63c240a182d1080a3fac0a5814d02d205920a5c24d1b9e05d40b2414380360b5c0b2413d81ce0e444f58e48809f04f40278e3100360e4474e8061021627ac7e7413d809e0d240f78ddc809f052c110804f01ce0e444f58405027a03f40d5404f8296013c11040c3849e0a0c0e540ad8036030a046c1cb039e07cc14d87ed011a1be2027c0e700360e444f58d411d56018405681430e3a405477f82ed030603f439c824d0076013c254816d161a0a6c2858805065e0caa110c39101ce27ac71f414b86920e444f5814a8307088456d414b8bea006c0a581828177004c05d423985da004c11e823f122e0bd40e742379e5628fc79d412781a2093c12981a70036007c0938221093908ce2f9849a845f018c15f900682fb373c0ba8eb481eb3ae40ba8dd281830ad45158a4101ea0bfc12d817d0472094c0604227865614cc2cb85770cc9073600d88050d2a073417d82488437133c38e898f00ca00ea105c5f300f105b60b6835a840f16ec1e68af0809f05ac1d990e705ee10d41e9863d0682401c02785ff13ad08161d990e707fa02d20a6c39106de05320ffc1b31c7507a67f182e51fd901567e380551f71060e0738de481870ad426581e90306030a038c20300e10576285815c83a744740f2415d80021f441ed83a702ba0e6a0b8c4b30d5505b63a79032812b03940de80950b0605b41c3817502e107162178665092e18aa0e0c06900ca37920dfceed1dd23bc42eb8dec837b0c3c1c141b99c5e17cc7154091825e024207ec2d101f906be7ee85f31fb106961298ae2832f08cc12e803a8123024411e409583aa0f642fb8094832b01a40328de0828f051c74940498c8601220c2ceef02a23ba20b8cd69081637120b6cfdf1c7622a4753404987b2170c377804905560cb434084bd0d161f544ee404983b201243c484bd0f320e920b3c5f500f105960738eb4829b039c7a641439b8e3f840ba8e3e827b039c75540af83e602ba099c12f0c59039607285f50bee3f6a096c41d1fbd02ce0cb80b2825704bc19d823c823f05946bb410984b6050a07ecfe90be63f92072cfcd0be63f4204ec5c30139031623d812f0c55)))) (q (q (ReplayFast.packedGroup 6 0x15ac71140519f4a3a3471080dd1b6d011604c804b010a010402880150126171c0d0804f031a014c02240518126170c2e38e8d02263882025c0850082024c2e385c31f52387c0d0804980c23a2a020c0410b8e17142e185b3013e01247ce8fa91d161324076806900b23eaa024c5c70b76170c2e2809f00923e947cd824b1d1101262e385c30b8a021404c809f0b6601447cf8049002a012a028c5c70b861714042809f0bea03d42fa823504fe014204fcf951f2207bc7424099808200da02cc09f221d01461408d728097185c0804049899236c44ec87d914f21362020c0850b86171c020804b009201447cf8fa11f3a006c105405388f614ac2194051810a170c2e3802100930124028804b0082021400d85c30b76171c7cf80530f5e12a487383b305ee0fe42ad817e80a7170c2e380411f3e16cc0428051100e1eac02c829b052e0a5417f82ab05723b740298803049e0a9c00d818301160cac37986c50ca6439c1d983fd04fa150a029c2a70036060c10f808b06561bcc362865321ce0ecc07f83fd0132014c0cc811680b302142dd85c3003601440c187a10d2a138432b821f0972022c379812f01220c5c113405180960104042801b0b8a170c2dd85c700923e7c7cd8db1099227643ec90450f5e12a487383b3092a10242ce84c913b21f64822801b0f5e12a41d990e7092a2b3422f404980920212025c041010a17142e38f91057a38640258daf01a2028412180a91d09012e2e385c5010a01047c885c30042171c2e285b3010a01047c8804b1e3e0af42e18f97024e014476d822d05a6066c0bd8e84809717142e385c300823e44042801b0b660d647ca804b0ad63e62025c5f301c5010602085c70b861714042801b0b6601647ca85f5009604dc12680e38b62412c7cb8edb045a0ae40888b4115b2237202cc0410b8e170c042801b0206038c02c81671dc1038e26480e3049a3c943e287ff1ffa1aa474540e3803617d411a804b049a398a020c5c70b861714042801b0b760104071810301ce059c6da41039f5217d407ac18b1d19039e1ef840d003605bc57c87d9208a1ebc25490e7092a10242ce817e81c7006c7d281671f4501062e385c504fa386403280411f29031e06880a1048610d4117408581c6170c0428035018e3da40188fc90e4e17cc7e240e3810a00d401b808501c6031c2e185bb10e6039c259853881cf04e47f040e3818e021401a85c50b8616ec7b88fd5006223440d784ce81b70ccc7ee40cd806200da063c085006a00dc47f8084818700d401b40858b8a171c0618e850b8a171c0618f870d7a17142e385bb018e019c7c38f93010a025403a84b30c9e1e3430b8daf01763d52063c1370b8a171c2d9856b1f323e1c25983ed018b17cc7ca40c38b86171c2d980c3018a031c7c68f1d0ad63a0c7c7866f0002018470b827d1f1621d47a940c78206170c2dd85c7029e3e92062c0c3018a170c2dd85c7018e3e944928e8c818f13241eb84911d11031606185c30b8e3e341eb8e828187170c2dd85c7018a030c2e185c7018a16ec06384c91f4a267c7d440c7818a12cc25187fd201e1e6c2dd85c706d63a22062c5c71f12170c2e38f8d09920dac74140c39f3e084c7cd40c18be63e3a055c23d0c560a340e2409d803601e477140959db602540398edc812b02547648edb013a0b3c01440959db602ac0118d851dba027477080951dca09f46f584431ca620ac3118243017e3af2055c0731db5027676d80731db23b7430a8ee0812b3b6c0398edb0be6161c76e808d1d92171413e882f00ed02364f58028810f3b8477285f3010e37ac15e87271d91021e1cc8e5280df3e3c1c882091f4d018e74680611c41015670b80611d05013e0278e6300c237e2027c0630d0d00d613e8034807b39140308eb0806b00f4039803d012a013c01a808d02a6015403784b3046e018c4c881791fb101be71b82a9112901567d98e25033a3caa01ac03d009e054c01a808d00aa05444578075096601bc7a68f0900c602ec586815d1b9d01be2598991141e39ba02ac08d006a00f40278153072a43d40a78086806b00f40a8803d012a013c0a9840d011a027479988af030a018c4bc80011316222474c803500de36f2027c0ab00aa293c06a804f09ea126a02ac04f015601540468fd90a4a3f72055c04f011a38dc71a82331c71015602780951f623ed42f9808d09363eca027c08d007a02ac027805502a203047a6845b1fdd030622485210be63d4403187e280ab00f40a8804f01560254046803d00aa069404882a5122603040be8fea818300f420680c103d2372c2f981d2818303342f980f4809f02ac0468095007a013c0a88f3301c63f22027c0ab011a00f404a8055034a0244152891302a200f41ca8fc11d3205d402740ab807a0254046809d01562b9c2f981511c9902ae0a88e48813b054471640878b76021c0bc8e44812b00f40e8808d00e30084024c64101a2094c12780a108aa114400d81a7054a2b6c17d8659096e051414381768043034412980a108aa114400d802115c201c2010c0a103520344129845508a201242d9802108f60a1c0a2818105261974152812a809303440508451130601241298455072a16e40e682a50f420fdc062814503450236172803c810f0bf470040558b7602b40d2809100260a9434e822300aa081c2f782b10281) (ReplayFast.packedGroup 6 0x7400f803d0022011c00f801d002201147c8804d000e22cc0448f9a808b007400f803d009a0044003804501e202fc1218823011a0f6c10a404790463e22022c01f003a01340288f9c803f011c008c011003e001c01a80f7008a096c15186c0808b004400f803501ee02e411e4011803a09a40af80e501de1d8c0098241004a0fdc36f82ff00be083c22c801104f603f200fc4210bee17d47d5401184d2171c00e823103d61b8c3ba82c100be134407e4007813e001c00f80110bea01147d54011800e004400f809f1b923e846a48d45006a00dc27f82a30126230c38d8ba7013200bc1268382803f17dc008809f0be63e7401a8037000e02a40de84ff003e34e4151899700ce185c46184b3100e1f443a8860109460e7c1d080e90a2a1ad425f83d50652209a054c007002217dc04f85f31f3a00d427f80371b8a265c033890b005e093402f401f8022001c0728023003e37242f98dc4803f011400f402f807a00ba00fc01f013f007407787630006004c45883f6802700743b18269048203cc2e3826306490046009801100af113400e40118022004c00f8589000e004403980590e56007c0098395006e033c033804906a20ee477285f31dc1012679485f31e49004e02b8011013e387c0248012813f001c00880570e5617cc71180610027033c0088057003e004c003807300b2027c06880a1048610d405485f31d1e388c030822f12f63ca41ac8ee48153387c024822f12f63c941ac8ee0813f001c0088057003e02a423a8463002601cc02c803d013e0f4c0c18743047202ac14782250c8a17ba055c25307ee04aa04fc0130a92027c02740a9802610bc219855108c2165c29a809f834a060c0484059818a3e6202bc0070087007400ac2310ec609a400a82410b2e11ec0798118803f001c6da85f31b71005600e85c70ec609a412080f300b227941fb84590ded004601a809f006a00dc00a890b000e00d411d80a90be602ac01b8eed132e018403381b9053e004200ac0d5006a02ac0038015027606b440683ff08a21154254804301b6037400f824d1536015c1aa81f3033e0a1c12d843303ae142c3c8904b0949037601a80a90be600dc0038df306ae1cea06dc035121600da06ac03500e602a42f980ab006e036c07180dd01aa04ec1268e0301c2378a071c8af143d03760ac8f0281b702a42f98035006e03341ab8eae819b00d406640d5806a02a42f9803702b23efa067c997006d02ae0558007043902ae01a8037132e018405580a90be6001c12f813b1b7503360ac8036815300d40038037015202ac4cb81591d663f0c030813b1c8d02ae01a809e815300d401b8873006a00dc30b803500e6001c1ca80a9041202ac09d8e390cde3932055c1251f6902a601b83570152001c01b821d1216230c39d8979049a39c2054c007006e265c030823b013f21cc01b4099a0961d4430084b30f960cc2049c0071216017a005c2310125001e005800680b3098c05540319f2a091470c400b872a002a003c059000e00c4042c013030500c60428007006a00c202cc00700b2218c163403b9e4a17d401d4059800e0c4c02c824f06fd02160038231010a024e02c8122810b001c10785c70ec609a438381eb04aa0904155819701f501661898322800f033400340418722002e01e90f4800f002c003801d009a008c02080f100a208447ce40518bea0a8c0b08e86808302fc121803d009601042fa8f911f36208c04683d9042901063308f9c801700746d880071b6635cc1e3800b1b5a0104411400b80d20b6c6d74007803a001c00580319b6217d46da400b800e00c40228da4800f16ec41185bb003a014432186ef006e00c40258059000e0bfc1898319025e03c434d8067030e1a02003c6ef0c8616ec08d86c5010a14b42a980bf067e43d434b83c5025e001c005868104520bbc083408d9f1617d47c440858dde190c08d86c50aa62b041e2405984820f0431d86ef0b7618b41568313062e022c011869b08fa15fc1934051803a22cc01b8031009601442fa8f8b02ae3e52028c0310b7622cc7cf8f891f2213240288257071a069c114869d0bde0f4c42640519f1219fc3f2404d9eb617d47ab404b9d1617d47434045808a011e01880c2808b17d42fb840d008a011c07281571d6d011e206804700d213fa023c40d02f206f420682cf01f901161c9808d018500f62dd85c3010a0104022804b0062013401e804700a207ec46b864700d217dc75c4051809a011c15180311fda17dc067403d8096265c2e18085012616ec0208045009601340ac803c808f0a8c0238fe0809b0a8c2648a2103260df458981f90f4a1ea47fe904b06ba0d8c1df84a7002a106c6e14045808217142e185bb008a012c018804d1f9e036c7ea404d8b8a16ec151819316263f2c3d4860d1d3d01160208035006e021402085c5006a024c02685bb008a3f5c7198e9f07323f4a022c5c50082021404985c30089012e0618040808b235402281931c6d011606a81931d45010604285c50b76171c04c8041012601147c98f951c32012c6d780dd1d09012e04285c50b8e011404c8f950082024c70c8245021a021400a85c50b8e011404c8f950082024c70c82450b6617cc7cc81ad0ad610d41178f1e808b012c0428041012602642e385bb0b8616cc02280510342013c1b985f300b215ac747405980c2)) (q (ReplayFast.packedGroup 6 0x133415c802900fe003400c808100fa1a2c17f8641053612a432e823f04f20eca014c1ed001200d403a802d1ea600d40f680070572133403a800500fe00340528019010201e403e868b0c820a6c82284a90cba073c25382790d660ecc7c74021805200ba00cc007099a01f42548096801b024c003400983da00cc015803d006a0064006800921ea3e62004c6a1003200d413e8e1900ea3e1c004803d001a1d7c010809c806700d400c81b7003a010c1518040806300f4531402b806a006400e8f54801300d400c800901de3e5200cc0190062013c0194019809e007427d8007099600ac03e87db0eb201d4028801913b236f415c804101be03e200cc007099600ac82584a700f240643ac801900ea3f0402282b91379011600c80751e5e007400288b1059a0c44091403181120174035800680331a4400c8037000a001c07580ad01b1006601a80870b9e01d4029801900de3eb200cc053006a021c02280070062186453784a9101a36e409f83d30031014e0188035000e011404380eb000a015402e81ad00f6014c06c4055800e00d4265808703620092018c009000a01140da8035010e3e640438009000a01140da8035000e0a8c461904b00860ae40518b331052017425490570061013602a8010808b013400280ad010e00d403a80451ea5013608280068067001c15a804d03b6076401581f3000e132c15a8075001200143ed8759077a205c2b280f907a602c408e803300b635d2026cff5009902260c88006810f002400281890039013e04f8006808700344f58f968083029c003403581b6001a017c07300b900b603a800900e600e402e400783da001c00f8088800f001c00fc035008d001e0f6800701ae01d478e801f103e09f4021401f83da001c06b81b7003e04ec0128f25022637e200fc00701ae00ba003c0d90262007c003800901de3b7401a8045138d007e00f8009000a03bc0238035015a3b7a00fc00900b203bc0668e52800f007c003804f00e60b947848ef5011a3b4c15181e0803f001c027813b00e6002400280351dc23bd46f9818904320324781802d1cba007c6c4400783da013c1728041006a001c04a4041809e026c020808681370b9404d80451da9026e027813b00e60adc04d8def05b23b3204dc02b009e00141b1408d803a3b82027c075009e3b6401a80451d95013e4e280751d7e00340048005003a013c21888b1173a048a027c04f00a3172c006875e809f01d44e2801d001200140c48ebf116202342e68613009e0144239859d13ce0d9a046c0751dde019c7734089811a009201cc0290b9210340db8e83013200e4185406180c2005c044843504aa10c42258155013501860308e18813b175c02e408989660222003c007013901de0038076814f001c0c740a5800e080204fc00703e102660038134812f001c0fb4093800e032a047c00704550236003892c8113001c5904081800e237203fc007022101f6003880a80f3001c812406d800e0d7a035c007014d019e003837280bb0174036804506710186003852080bf0184008405d800e1c7470d80610049011e003804680b3001c0c5405194c22d2c25d404f94b616aa026c007213900960268e83004a3a1c30a8e8a809b009474380411d1e3a2c02585d71bb1012e022804984fa00da022c0070e4d00960128007008a006c023c727006d011602282e51d190116003807300f23a12021c04f002100960128e828057001c2d840258966001c1f6401989a20ae40ef4011800e1c72005c5a50b2e02d4050400780220074003800b0032000c458401981de004600c8007004a00440a9802b00e601047c3402b804a006401e802b1d063c7400c8007004a00441eb854b1f1900ae01e8823000d006600884b30c9e0044003802502a621cc01b827d009e0002003c0110086001c01584b3008d001e01280110086006402480530e56001c050842f086200dc23a8527132e023c030828b0089001e01280110086001c395843508ae0114030882b132e090c0688036808b004402180250089011e0038025002201cc021847100b1011670f85f31c450066098803b00320094008800700e601643958067061200ae01280c11f1500660088131007600642f980250e5601cc02c83d7059e3ea200cc131004a0044003802b00763eac74780670032388c3858045017a05ac39b8037048a01fa022c0250022001c74782bd0142034402e8e22807709a441a8217002500662c7838d08ae00640698096804b001c0f380c2803f0f7c05740118022011400f87070b8e09a4226819704821dd417f8317041a014200fc045008e007c52b801f008e0044003802500da012c01d80bf048600f441588230cfd012e0038025017a018400f80471f3a1c2c39b804b0c0601f2025c0610099009600f804b00220114023870704d211340cb824101de004c17f80250dde1c6c72c80a51d55011e0088045008e08c438385c704d2113412e88350482069c17f820f00a3061c0f54047803e012c022827d000e007c023803b00d617d470f80bd0e161cdc028805f00fb05ac040405f848601ac003906d0ed20d4c83580bd0822104c03e80b702120522028c06b000e17d470f804d8e161cdc05e816b00fd011e00f85f5008a004400380bf02b6090c12a825b1c3e012c415841102e5011600f801d009a0114330804a808b) (q (ReplayFast.packedGroup 4 0x6039804700020034004800b000e0014068824f04a6006c050827d1c322b8403d808b0166031c78f400b808e0034004800e800300340048047000201cc068824304fa002c70c803d0156009441580851b5d00060068009008e06dc0008007001f01847ca400d808e06dc21a842f0142118c0008007001e012c430808f0019003e023827d086a028400381b7000210c4285842f08c600348338395001e0824710400f872a11241048fa8801b38642248f948013011c0048007072a27ac03840098012011c13e8005008e02ec012805f16c237aa004c2e5008e09f403380630daa36da003c047036e00047c3839500ce0452000c007006e000412a8025048601cc02e8023010600244158a131c3d00260f18d6480030094024807300ba01a400088070fe62d3c00480bf001a10fc01f8a131f5500365448e22801301740348df900da0f1c33a400780e6171402e80091db2003470b8065004636b4003851d06163c740ad831902c63a0a003c027000d003600280091db2009c02e8393001e005c01c803680130174011802500d236b41c981290ebe3e32002c005006a01d40f68009005a3d4c13e804c800f02640124005800a07b40048035000e00c45c08fad007a01cc13e805d038201da003c00503da002401a8b8100423d72002c007000a) (ReplayFast.packedGroup 1 0x1f0022001400080ef00ae20d400e8003032e22c40484005804a000402c805c8003000400e800502a60052002c2690482004c01d86bf0431)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35227 : (runProg 6 (evenMask 217) (s35227,get4 s35227 0) p35227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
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
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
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
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h41 h50 h51 h57 h69 h71 h74 h85 h89 h105 h114 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s35227 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3701,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z998,Z5229,Z998,Z998⟩,⟨Z1865,Z5992,Z1865,Z1865⟩,⟨Z2743,Z6940,Z2743,Z2743⟩⟩,⟨⟨(R Z269 u2 2),Z3884,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1229 96),Z5369,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z6260,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3047,(R Z7094 u71 71),Z3047,Z3047⟩⟩,⟨⟨Z542,Z4884,Z542,Z542⟩,⟨(R u25 Z1472 25),Z5586,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2279 112),Z6446,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7376,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z736,Z5065,Z736,Z736⟩,⟨(R u96 Z1651 96),Z5778,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z6764,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3491,(R Z7559 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z5258,Z1029,Z1029⟩,⟨(R Z1892 u33 33),Z6044,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u119 Z2832 119),Z6969,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z303,Z4492,Z303,Z303⟩,⟨(R u25 (R u10 Z1313 10) 25),Z5404,(R u25 (R u10 Z1313 10) 25),(R u25 (R u10 Z1313 10) 25)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),Z6310,(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3105,(R (R Z7140 u71 71) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u10 Z568 10),Z4927,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1522 32),Z5671,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,Z6571,Z2315,Z2315⟩,⟨Z3328,Z7415,Z3328,Z3328⟩⟩,⟨⟨(R Z774 u71 71),Z5110,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5813,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z6796,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3542,Z7611,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z177,Z3828,Z177,Z177⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5288,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1932,Z6094,Z1932,Z1932⟩,⟨(R u122 (R u113 Z2924 113) 122),Z7015,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z357,Z4758,Z357,Z357⟩,⟨Z1395,Z5472,Z1395,Z1395⟩,⟨(R u41 Z2193 41),Z6343,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3147,Z7298,Z3147,Z3147⟩⟩,⟨⟨Z634,Z4979,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5705,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),Z6623,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3385,Z7462,Z3385,Z3385⟩⟩,⟨⟨Z920,Z5144,Z920,Z920⟩,⟨Z1796,Z5860,Z1796,Z1796⟩,⟨(R u113 Z2605 113),Z6855,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,Z7757,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1175 85),Z5318,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1976 u118 118),(R Z6146 u71 71),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3005,(R Z7068 u71 71),Z3005,Z3005⟩⟩,⟨⟨(R u10 Z478 10),Z4804,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1425 32),Z5526,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,(R Z6384 u118 118),Z2240,Z2240⟩,⟨Z3223,(R Z7327 u118 118),Z3223,Z3223⟩⟩,⟨⟨(R Z666 u69 69),Z5044,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1605 96),Z5742,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R Z6713 u71 71),Z2401,Z2401⟩,⟨Z3436,Z7522,Z3436,Z3436⟩⟩,⟨⟨Z971,Z5184,Z971,Z971⟩,⟨Z1832,Z5922,Z1832,Z1832⟩,⟨Z2664,(R Z6895 u71 71),Z2664,Z2664⟩,⟨Z3654,Z7806,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1014,Z5235,Z1014,Z1014⟩,⟨Z1869,Z6000,Z1869,Z1869⟩,⟨Z2750,Z6949,Z2750,Z2750⟩⟩,⟨⟨Z285,Z4124,Z285,Z285⟩,⟨(R u96 Z1238 96),Z5376,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z6272,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3051,(R Z7101 u71 71),Z3051,Z3051⟩⟩,⟨⟨Z548,Z4903,Z548,Z548⟩,⟨(R u25 Z1479 25),Z5610,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2287 112),Z6540,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7390 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z741,Z5069,Z741,Z741⟩,⟨(R u96 Z1655 96),Z5784,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z6774 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3498,Z7589,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,Z5263,Z1035,Z1035⟩,⟨(R Z1897 u33 33),Z6052,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6995,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z310,Z4572,Z310,Z310⟩,⟨(R (R Z1354 u74 74) u89 89),Z5409,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2136,Z6317,Z2136,Z2136⟩,⟨Z3113,(R (R Z7147 u71 71) u118 118),Z3113,Z3113⟩⟩,⟨⟨(R Z613 u74 74),Z4931,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1533 32),Z5681,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,(R Z6582 u118 118),Z2335,Z2335⟩,⟨Z3337,Z7422,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5127,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1756,Z5832,Z1756,Z1756⟩,⟨(R u112 Z2483 112),Z6804,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3560,(R Z7625 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z182,Z3832,Z182,Z182⟩,⟨(R Z1119 u21 21),Z5300,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1943,(R Z6108 u71 71),Z1943,Z1943⟩,⟨(R u122 Z2979 122),(R Z7029 u118 118),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z377,Z4772,Z377,Z377⟩,⟨Z1405,Z5479,Z1405,Z1405⟩,⟨(R u41 Z2203 41),Z6350,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨(R Z3156 u117 117),Z7307,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z643 u9 9),Z4997,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1576 32),Z5713,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z6627,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3397,Z7477,Z3397,Z3397⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5148,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1809,Z5864,Z1809,Z1809⟩,⟨(R u113 Z2615 113),Z6862,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,Z7768,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3871,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5338,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1988,(R Z6162 u71 71),Z1988,Z1988⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7074 u71 71),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4828,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1432 32),Z5541,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z6410,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,Z7354,Z3234,Z3234⟩⟩,⟨⟨Z671,Z5050,Z671,Z671⟩,⟨(R u32 Z1627 32),Z5746,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z6723,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3446,Z7529,Z3446,Z3446⟩⟩,⟨⟨(R Z983 u81 81),Z5189,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1844,Z5954,Z1844,Z1844⟩,⟨Z2674,Z6918,Z2674,Z2674⟩,⟨Z3661,Z7817,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z5242,Z1018,Z1018⟩,⟨Z1874,(R Z6012 u118 118),Z1874,Z1874⟩,⟨(R Z2757 u50 50),(R Z6954 u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z293,Z4172,Z293,Z293⟩,⟨(R u25 Z1255 25),Z5386,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2061 112),Z6286,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3075 u58 58),(R Z7128 u71 71),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z557,Z4912,Z557,Z557⟩,⟨(R u85 Z1500 85),Z5652,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2305,(R Z6552 u118 118),Z2305,Z2305⟩,⟨Z3320,Z7402,Z3320,Z3320⟩⟩,⟨⟨Z747,Z5075,Z747,Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5788,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2471 48),Z6780,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3505,Z7597,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3800,Z160,Z160⟩,⟨Z1039,Z5267,Z1039,Z1039⟩,⟨(R (R Z1922 u69 69) u117 117),Z6069,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2856,Z7001,Z2856,Z2856⟩⟩,⟨⟨Z320,Z4732,Z320,Z320⟩,⟨(R u25 Z1371 25),Z5415,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u41 (R u10 Z2143 10) 41),Z6325,(R u41 (R u10 Z2143 10) 41),(R u41 (R u10 Z2143 10) 41)⟩,⟨Z3120,(R Z7161 u71 71),Z3120,Z3120⟩⟩,⟨⟨Z618,Z4939,Z618,Z618⟩,⟨(R u96 Z1547 96),Z5695,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2342 u105 105),Z6598,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3352,(R Z7448 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5133,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1762 u114 114),Z5849,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6810,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3589,(R Z7736 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z186,Z3857,Z186,Z186⟩,⟨(R u85 Z1124 85),Z5304,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1951,(R Z6120 u71 71),Z1951,Z1951⟩,⟨(R u122 Z2988 122),(R Z7054 u71 71),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z403 u71 71),Z4778,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R Z1409 u89 89),Z5499,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2209,Z6368,Z2209,Z2209⟩,⟨Z3167,Z7314,Z3167,Z3167⟩⟩,⟨⟨Z650,Z5015,Z650,Z650⟩,⟨(R u32 Z1580 32),Z5724,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z6668,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3418,Z7488,Z3418,Z3418⟩⟩,⟨⟨Z936,Z5164,Z936,Z936⟩,⟨Z1817,Z5868,Z1817,Z1817⟩,⟨Z2645,(R Z6877 u118 118),Z2645,Z2645⟩,⟨Z3641,Z7775,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z251,Z3875,Z251,Z251⟩,⟨(R u32 Z1206 32),Z5353,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2002 u55 55),(R Z6168 u71 71),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3031,(R Z7081 u71 71),Z3031,Z3031⟩⟩,⟨⟨Z522,Z4848,Z522,Z522⟩,⟨(R u96 Z1446 96),Z5558,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z6418,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3250,Z7361,Z3250,Z3250⟩⟩,⟨⟨Z695,Z5054,Z695,Z695⟩,⟨(R u32 Z1636 32),Z5752,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R Z6734 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,Z7537,Z3456,Z3456⟩⟩,⟨⟨(R Z988 u81 81),Z5196,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1848,Z5966,Z1848,Z1848⟩,⟨(R Z2680 u114 114),Z6924,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5253,Z1023,Z1023⟩,⟨Z1885,(R Z6030 u71 71),Z1885,Z1885⟩,⟨(R u119 Z2822 119),Z6962,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z297 u69 69),Z4224,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5391,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2071 112),Z6292,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z3082 122),(R Z7135 u71 71),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z562,Z4921,Z562,Z562⟩,⟨(R u85 Z1512 85),Z5661,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2311,Z6566,Z2311,Z2311⟩,⟨Z3324,Z7409,Z3324,Z3324⟩⟩,⟨⟨Z769,Z5097,Z769,Z769⟩,⟨Z1723,Z5808,Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z6787,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,Z7604,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3816,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5278,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1927,Z6078,Z1927,Z1927⟩,⟨Z2866,Z7008,Z2866,Z2866⟩⟩,⟨⟨(R Z326 u3 3),Z4745,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u25 Z1376 25),Z5453,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u122 Z2179 122),(R Z6330 u118 118),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3130 u57 57),(R Z7172 u71 71),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z627,Z4957,Z627,Z627⟩,⟨(R u96 Z1557 96),Z5701,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2346 u105 105),(R Z6611 u118 118),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3375,Z7455,Z3375,Z3375⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5140,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5856,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z6817,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,⟨Z3614,(R Z7743 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z190,Z3861,Z190,Z190⟩,⟨(R Z1147 u118 118),Z5309,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1959,(R Z6136 u71 71),Z1959,Z1959⟩,⟨(R u122 (R Z2996 u114 114) 122),(R Z7060 u71 71),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4783,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1413,Z5507,Z1413,Z1413⟩,⟨(R Z2236 u105 105),Z6372,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u122 Z3190 122),Z7322,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z657,Z5028,Z657,Z657⟩,⟨(R u96 Z1600 96),Z5731,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z6686 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3428,Z7495,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5177,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z5872,Z1821,Z1821⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6888 u71 71),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3647,(R Z7789 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z262,Z3880,Z262,Z262⟩,⟨(R u32 Z1216 32),Z5362,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2015 119),Z6242,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3041,(R Z7087 u71 71),Z3041,Z3041⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4865,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5576,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),(R Z6430 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3264,Z7369,Z3264,Z3264⟩⟩,⟨⟨Z721,Z5060,Z721,Z721⟩,⟨(R u96 Z1646 96),Z5765,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R Z6742 u71 71),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3465,Z7544,Z3465,Z3465⟩⟩,⟨⟨Z992,Z5203,Z992,Z992⟩,⟨Z1857,Z5978,Z1857,Z1857⟩,⟨(R (R Z2705 u21 21) u55 55),Z6933,(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,Z5230,Z999,Z999⟩,⟨Z1866,Z5994,Z1866,Z1866⟩,⟨Z2744,(R Z6941 u118 118),Z2744,Z2744⟩⟩,⟨⟨(R Z270 u2 2),Z3885,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1232 96),Z5370,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z6262,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3048,(R Z7097 u71 71),Z3048,Z3048⟩⟩,⟨⟨Z544,Z4893,Z544,Z544⟩,⟨(R u25 Z1473 25),Z5592,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u112 Z2280 112),Z6448,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7383 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z738,Z5066,Z738,Z738⟩,⟨(R u96 Z1652 96),Z5779,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),Z6765,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3493,(R Z7560 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1030,Z5260,Z1030,Z1030⟩,⟨(R Z1893 u33 33),Z6046,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u119 Z2833 119),Z6970,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z304,Z4512,Z304,Z304⟩,⟨(R u25 (R u10 Z1315 10) 25),Z5405,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z6312,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3107,(R Z7143 u71 71),Z3107,Z3107⟩⟩,⟨⟨(R u10 Z569 10),Z4928,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u32 Z1523 32),Z5674,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,Z6572,Z2319,Z2319⟩,⟨Z3331,Z7417,Z3331,Z3331⟩⟩,⟨⟨(R Z775 u71 71),Z5116,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1749,Z5814,Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z6797,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3553,(R Z7618 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,⟨Z1095,Z5290,Z1095,Z1095⟩,⟨Z1934,Z6098,Z1934,Z1934⟩,⟨(R u113 Z2930 113),(R Z7022 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z359,Z4759,Z359,Z359⟩,⟨Z1396,Z5476,Z1396,Z1396⟩,⟨(R u41 Z2200 41),Z6344,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨(R Z3152 u117 117),Z7299,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z638,Z4981,Z638,Z638⟩,⟨(R u32 Z1573 32),Z5706,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z6624,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R Z7463 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z921,Z5145,Z921,Z921⟩,⟨Z1798,Z5861,Z1798,Z1798⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6857,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3619,Z7758,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3868,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5323,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1977,(R Z6148 u71 71),Z1977,Z1977⟩,⟨Z3006,(R Z7069 u71 71),Z3006,Z3006⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4812,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1426 32),Z5529,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2241 u105 105),Z6396,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3224,Z7330,Z3224,Z3224⟩⟩,⟨⟨(R Z668 u69 69),Z5046,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1606 96),Z5743,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6715,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,Z7523,Z3437,Z3437⟩⟩,⟨⟨Z972,Z5185,Z972,Z972⟩,⟨Z1834,Z5946,Z1834,Z1834⟩,⟨Z2671,(R (R Z6896 u71 71) u118 118),Z2671,Z2671⟩,⟨Z3656,Z7807,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1015,Z5236,Z1015,Z1015⟩,⟨Z1870,Z6006,Z1870,Z1870⟩,⟨Z2754,Z6950,Z2754,Z2754⟩⟩,⟨⟨Z288,Z4148,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5377,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R Z6274 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,(R (R Z7102 u71 71) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z550,Z4904,Z550,Z550⟩,⟨Z1482,Z5624,Z1482,Z1482⟩,⟨Z2295,Z6546,Z2295,Z2295⟩,⟨Z3317,(R Z7391 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z742,Z5070,Z742,Z742⟩,⟨(R u96 Z1656 96),Z5785,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),Z6777,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,(R Z7592 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z1036,Z5264,Z1036,Z1036⟩,⟨Z1899,Z6062,Z1899,Z1899⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6996 u118 118),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z314,Z4604,Z314,Z314⟩,⟨Z1360,Z5411,Z1360,Z1360⟩,⟨(R u41 Z2138 41),Z6318,(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨Z3114,(R Z7150 u71 71),Z3114,Z3114⟩⟩,⟨⟨(R Z614 u74 74),Z4932,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),Z5692,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2336,(R Z6584 u118 118),Z2336,Z2336⟩,⟨Z3339,Z7444,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5128,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1759 u114 114),Z5834,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2484 112),Z6805,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3561,(R Z7626 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z183,Z3852,Z183,Z183⟩,⟨(R Z1120 u21 21),Z5301,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1946,(R Z6110 u71 71),Z1946,Z1946⟩,⟨(R u122 Z2982 122),(R Z7030 u118 118),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z378,Z4773,Z378,Z378⟩,⟨Z1406,Z5480,Z1406,Z1406⟩,⟨(R u41 Z2204 41),Z6361,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨(R Z3157 u117 117),Z7310,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z644 u9 9),Z5001,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1577 32),Z5714,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z6628,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3399,Z7478,Z3399,Z3399⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5152,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1812,Z5865,Z1812,Z1812⟩,⟨(R u113 Z2616 113),Z6872,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,Z7770,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3872,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5339,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1990,(R Z6163 u71 71),Z1990,Z1990⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7076 u71 71),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z4841,Z512,Z512⟩,⟨(R u96 Z1440 96),Z5545,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6412,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3235 u55 55),Z7356,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u10 Z676 10),Z5051,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1628 32),Z5747,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),(R Z6726 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,Z7530,Z3447,Z3447⟩⟩,⟨⟨(R Z984 u81 81),Z5191,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1845,Z5956,Z1845,Z1845⟩,⟨(R Z2675 u114 114),Z6919,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3663,(R Z7835 u118 118),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z5243,Z1019,Z1019⟩,⟨Z1879,Z6024,Z1879,Z1879⟩,⟨(R Z2759 u50 50),Z6957,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z294 u69 69),Z4200,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5387,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2064 112),Z6287,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3077,(R Z7129 u71 71),Z3077,Z3077⟩⟩,⟨⟨Z559,Z4915,Z559,Z559⟩,⟨(R u85 Z1501 85),Z5657,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u41 Z2306 41),Z6562,(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨Z3321,Z7403,Z3321,Z3321⟩⟩,⟨⟨Z748,Z5077,Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5801,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2472 112),Z6783,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3506,Z7599,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3803,Z161,Z161⟩,⟨Z1040,Z5271,Z1040,Z1040⟩,⟨(R (R Z1923 u69 69) u117 117),Z6070,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z2862 u55 55),Z7003,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R Z321 u3 3),Z4734,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u25 Z1373 25),Z5416,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u41 (R u10 Z2145 10) 41),Z6326,(R u41 (R u10 Z2145 10) 41),(R u41 (R u10 Z2145 10) 41)⟩,⟨Z3121,(R Z7162 u71 71),Z3121,Z3121⟩⟩,⟨⟨Z621,Z4940,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5696,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2343 u105 105),Z6600,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3357,Z7451,Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5135,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1763 u114 114),Z5852,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u113 Z2512 113),Z6812,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3593,Z7739,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z187,Z3858,Z187,Z187⟩,⟨(R u85 Z1126 85),Z5305,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1954,(R Z6130 u71 71),Z1954,Z1954⟩,⟨(R u122 Z2991 122),(R Z7055 u71 71),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z404 u71 71),Z4779,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R Z1410 u89 89),Z5500,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2214,Z6369,Z2214,Z2214⟩,⟨(R Z3180 u58 58),(R Z7315 u118 118),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z651,Z5016,Z651,Z651⟩,⟨(R u32 Z1581 32),Z5727,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),Z6672,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3420,Z7491,Z3420,Z3420⟩⟩,⟨⟨Z941,Z5167,Z941,Z941⟩,⟨Z1818,Z5869,Z1818,Z1818⟩,⟨Z2646,Z6883,Z2646,Z2646⟩,⟨Z3642,(R Z7782 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z256,Z3877,Z256,Z256⟩,⟨(R u32 Z1209 32),Z5357,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z6234,Z2004,Z2004⟩,⟨Z3032,(R Z7082 u71 71),Z3032,Z3032⟩⟩,⟨⟨Z531,Z4854,Z531,Z531⟩,⟨(R u96 Z1450 96),Z5561,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z6420,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3252 119),Z7362,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z706,Z5055,Z706,Z706⟩,⟨(R u32 Z1642 32),Z5758,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z6735 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,Z7538,Z3460,Z3460⟩⟩,⟨⟨Z989,Z5197,Z989,Z989⟩,⟨Z1852,Z5968,Z1852,Z1852⟩,⟨(R u49 Z2686 49),(R Z6927 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,Z5255,Z1024,Z1024⟩,⟨Z1886,Z6038,Z1886,Z1886⟩,⟨(R u119 Z2823 119),Z6963,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z298 u69 69),Z4236,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1307,Z5393,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z6294,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3087,(R Z7136 u71 71),Z3087,Z3087⟩⟩,⟨⟨Z563,Z4923,Z563,Z563⟩,⟨(R Z1515 u89 89),Z5667,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u41 Z2312 41),Z6568,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3325,Z7410,Z3325,Z3325⟩⟩,⟨⟨(R Z771 u71 71),Z5101,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5809,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2476 112),Z6791,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3533,Z7606,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3817,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5280,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1929,Z6080,Z1929,Z1929⟩,⟨(R u119 Z2873 119),Z7010,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z353,Z4746,Z353,Z353⟩,⟨Z1380,Z5455,Z1380,Z1380⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6332 u118 118),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R Z3131 u57 57),Z7293,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z628,Z4965,Z628,Z628⟩,⟨(R u96 Z1558 96),Z5702,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2347 u105 105),(R Z6612 u118 118),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3378,(R Z7456 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5141,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5857,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6843 u118 118),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3615,Z7746,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z191,Z3862,Z191,Z191⟩,⟨Z1148,Z5310,Z1148,Z1148⟩,⟨(R Z1971 u118 118),(R Z6137 u71 71),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u122 (R Z2997 u114 114) 122),(R Z7062 u71 71),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨(R u10 Z471 10),Z4793,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1419 32),Z5508,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2237 u105 105),Z6378,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u122 Z3191 122),Z7323,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z660,Z5030,Z660,Z660⟩,⟨(R u96 Z1601 96),Z5733,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),(R Z6688 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3430,(R Z7496 u118 118),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5178,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1822,(R Z5883 u71 71),Z1822,Z1822⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6891 u71 71),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3649,(R Z7790 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z263,Z3881,Z263,Z263⟩,⟨(R u32 Z1218 32),Z5363,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2017 119),Z6244,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3044,(R Z7089 u71 71),Z3044,Z3044⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4873,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5581,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),(R Z6432 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7371,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z723 u74 74),Z5062,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1647 96),Z5766,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R (R Z6743 u71 71) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3467,Z7545,Z3467,Z3467⟩⟩,⟨⟨Z993,Z5221,Z993,Z993⟩,⟨Z1858,Z5979,Z1858,Z1858⟩,⟨Z2736,Z6936,Z2736,Z2736⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z5231,Z1005,Z1005⟩,⟨Z1867,Z5996,Z1867,Z1867⟩,⟨Z2748,Z6944,Z2748,Z2748⟩⟩,⟨⟨(R Z272 u2 2),Z3886,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1235 96),Z5374,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z6264,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3049,(R Z7098 u71 71),Z3049,Z3049⟩⟩,⟨⟨Z545,Z4900,Z545,Z545⟩,⟨Z1476,Z5597,Z1476,Z1476⟩,⟨(R u112 Z2281 112),Z6534,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7386,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z739,Z5067,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5780,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z6766,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3495,Z7566,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,Z5261,Z1031,Z1031⟩,⟨(R Z1894 u33 33),Z6048,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6992,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z308,Z4536,Z308,Z308⟩,⟨(R u122 Z1348 122),Z5407,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z6314,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3108,(R Z7144 u71 71),Z3108,Z3108⟩⟩,⟨⟨Z590,Z4929,Z590,Z590⟩,⟨(R u32 Z1531 32),Z5677,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z6578,Z2329,Z2329⟩,⟨Z3333,(R Z7418 u118 118),Z3333,Z3333⟩⟩,⟨⟨Z777,Z5117,Z777,Z777⟩,⟨Z1751,Z5815,Z1751,Z1751⟩,⟨(R u112 Z2481 112),Z6798,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3555,Z7621,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z180,Z3830,Z180,Z180⟩,⟨Z1114,Z5293,Z1114,Z1114⟩,⟨Z1936,Z6100,Z1936,Z1936⟩,⟨(R u122 Z2976 122),Z7025,(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨Z360,Z4763,Z360,Z360⟩,⟨Z1403,Z5477,Z1403,Z1403⟩,⟨(R u41 Z2201 41),Z6346,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨(R Z3153 u117 117),Z7301,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z639 u9 9),Z4985,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1574 32),Z5707,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z6625,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3394,Z7466,Z3394,Z3394⟩⟩,⟨⟨Z923,Z5146,Z923,Z923⟩,⟨Z1800,Z5862,Z1800,Z1800⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6858 u118 118),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3620,(R Z7761 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3869,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u119 Z1181 119),Z5335,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1978,(R (R Z6150 u71 71) u118 118),Z1978,Z1978⟩,⟨Z3009,(R Z7072 u71 71),Z3009,Z3009⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4814,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1430 32),Z5537,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z6398,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3232 u55 55),Z7331,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z669 u69 69),Z5047,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1607 96),Z5744,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z6718,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3443,Z7525,Z3443,Z3443⟩⟩,⟨⟨Z979,Z5186,Z979,Z979⟩,⟨Z1837,Z5950,Z1837,Z1837⟩,⟨Z2672,(R Z6899 u71 71),Z2672,Z2672⟩,⟨Z3658,(R Z7810 u118 118),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,Z5237,Z1016,Z1016⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,⟨(R Z2755 u50 50),Z6951,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z289,Z4152,Z289,Z289⟩,⟨(R u96 Z1242 96),Z5380,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R Z6276 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3073 u58 58),(R Z7105 u71 71),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z551,Z4910,Z551,Z551⟩,⟨(R u25 Z1485 25),Z5643,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u41 Z2301 41),Z6548,(R u41 Z2301 41),(R u41 Z2301 41)⟩,⟨Z3318,Z7398,Z3318,Z3318⟩⟩,⟨⟨Z743,Z5071,Z743,Z743⟩,⟨(R u96 Z1657 96),Z5786,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z6778,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3501,Z7595,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3794,Z158,Z158⟩,⟨Z1037,Z5265,Z1037,Z1037⟩,⟨(R Z1919 u69 69),Z6064,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6999,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z315,Z4620,Z315,Z315⟩,⟨(R u25 Z1362 25),Z5413,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u41 (R u10 Z2140 10) 41),Z6319,(R u41 (R u10 Z2140 10) 41),(R u41 (R u10 Z2140 10) 41)⟩,⟨Z3115,(R Z7151 u71 71),Z3115,Z3115⟩⟩,⟨⟨Z616,Z4933,Z616,Z616⟩,⟨(R u32 Z1535 32),Z5693,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2337,Z6594,Z2337,Z2337⟩,⟨Z3341,Z7445,Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5129,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1760,Z5837,Z1760,Z1760⟩,⟨(R u112 Z2485 112),Z6808,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3572,Z7632,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z184,Z3854,Z184,Z184⟩,⟨Z1121,Z5302,Z1121,Z1121⟩,⟨Z1948,(R Z6114 u71 71),Z1948,Z1948⟩,⟨(R u122 Z2984 122),Z7036,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z379,Z4774,Z379,Z379⟩,⟨(R Z1407 u89 89),Z5493,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u41 Z2205 41),Z6362,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3158,Z7311,Z3158,Z3158⟩⟩,⟨⟨Z645,Z5007,Z645,Z645⟩,⟨(R u32 Z1578 32),Z5720,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z6656 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3412,(R Z7481 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5159,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1814,Z5866,Z1814,Z1814⟩,⟨(R u113 Z2617 113),Z6873,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3637,(R Z7771 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u119 Z1192 119),Z5342,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1995,(R Z6164 u71 71),Z1995,Z1995⟩,⟨Z3026,(R (R Z7077 u71 71) u118 118),Z3026,Z3026⟩⟩,⟨⟨Z518,Z4843,Z518,Z518⟩,⟨(R u96 Z1444 96),Z5547,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6414,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u55 55),(R Z7357 u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u10 Z677 10),Z5052,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1629 32),Z5748,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z6730,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3452,Z7531,Z3452,Z3452⟩⟩,⟨⟨(R Z985 u81 81),Z5192,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1846,(R Z5958 u71 71),Z1846,Z1846⟩,⟨(R Z2676 u114 114),Z6922,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3665,Z7842,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1021,Z5250,Z1021,Z1021⟩,⟨Z1880,Z6026,Z1880,Z1880⟩,⟨(R u119 Z2818 119),Z6958,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R Z295 u69 69),Z4212,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5388,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2067 112),Z6288,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3078 u58 58),(R Z7131 u71 71),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z560,Z4916,Z560,Z560⟩,⟨(R u85 Z1506 85),Z5658,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u41 Z2307 41),Z6564,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3322,Z7405,Z3322,Z3322⟩⟩,⟨⟨Z749,Z5078,Z749,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5806,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2473 112),Z6784,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3510,(R Z7600 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3810,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1041,Z5272,Z1041,Z1041⟩,⟨Z1924,Z6071,Z1924,Z1924⟩,⟨(R Z2864 u55 55),(R Z7004 u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z322 u3 3),Z4735,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u25 Z1374 25),Z5417,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u10 Z2151 10),Z6327,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3125,(R (R Z7165 u71 71) u118 118),Z3125,Z3125⟩⟩,⟨⟨Z622,Z4942,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5697,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2344 u105 105),Z6606,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3359,Z7452,Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5137,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R Z6813 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3594,Z7740,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z188,Z3859,Z188,Z188⟩,⟨(R u85 Z1127 85),Z5306,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1955,(R Z6132 u71 71),Z1955,Z1955⟩,⟨(R u122 (R Z2993 u114 114) 122),(R Z7058 u71 71),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z405,Z4780,Z405,Z405⟩,⟨Z1411,Z5505,Z1411,Z1411⟩,⟨Z2223,Z6370,Z2223,Z2223⟩,⟨(R Z3181 u58 58),Z7318,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z654,Z5022,Z654,Z654⟩,⟨(R u32 Z1582 32),Z5729,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z6682 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3424,Z7492,Z3424,Z3424⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5173,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1819,Z5870,Z1819,Z1819⟩,⟨Z2647,(R Z6886 u71 71),Z2647,Z2647⟩,⟨Z3644,Z7785,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z257,Z3878,Z257,Z257⟩,⟨(R u32 Z1212 32),Z5359,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2006 119),Z6238,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3035,(R Z7085 u71 71),Z3035,Z3035⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4859,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5573,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6426,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3255 119),(R Z7365 u118 118),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z718 u74 74),Z5056,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1644 96),Z5760,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R Z6738 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,Z7540,Z3462,Z3462⟩⟩,⟨⟨Z990,Z5198,Z990,Z990⟩,⟨Z1854,Z5970,Z1854,Z1854⟩,⟨(R u49 Z2687 49),Z6930,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3764,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1025,Z5256,Z1025,Z1025⟩,⟨Z1887,Z6040,Z1887,Z1887⟩,⟨(R u119 Z2830 119),Z6965,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z299,Z4240,Z299,Z299⟩,⟨(R u25 (R u10 Z1310 10) 25),Z5394,(R u25 (R u10 Z1310 10) 25),(R u25 (R u10 Z1310 10) 25)⟩,⟨(R u112 Z2074 112),Z6298,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z3093 122),(R Z7137 u71 71),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z565,Z4924,Z565,Z565⟩,⟨(R u32 Z1520 32),Z5668,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u41 Z2313 41),Z6569,(R u41 Z2313 41),(R u41 Z2313 41)⟩,⟨Z3326,Z7413,Z3326,Z3326⟩⟩,⟨⟨(R Z772 u71 71),Z5104,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5810,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6792,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3536,(R Z7607 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z173,Z3823,Z173,Z173⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5286,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1930,(R Z6082 u118 118),Z1930,Z1930⟩,⟨(R Z2892 u118 118),(R Z7011 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z354,Z4751,Z354,Z354⟩,⟨Z1385,Z5464,Z1385,Z1385⟩,⟨Z2189,Z6341,Z2189,Z2189⟩,⟨Z3135,Z7294,Z3135,Z3135⟩⟩,⟨⟨Z632,Z4973,Z632,Z632⟩,⟨(R u96 Z1559 96),Z5703,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z6621,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3380,Z7459,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5142,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5858,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2603 113),Z6846,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,Z7747,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z192,Z3863,Z192,Z192⟩,⟨(R (R Z1172 u21 21) u55 55),Z5311,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1972,(R Z6138 u71 71),Z1972,Z1972⟩,⟨(R u122 (R Z2998 u114 114) 122),(R (R Z7063 u71 71) u118 118),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R u10 Z472 10),Z4795,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1420 32),Z5511,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2238 u105 105),Z6380,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3208 u118 118),Z7324,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z663,Z5031,Z663,Z663⟩,⟨(R u96 Z1602 96),Z5738,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z6710,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3433,Z7499,Z3433,Z3433⟩⟩,⟨⟨Z967,Z5182,Z967,Z967⟩,⟨Z1824,Z5895,Z1824,Z1824⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6892 u71 71),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3651,Z7796,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z267,Z3882,Z267,Z267⟩,⟨(R u32 Z1219 32),Z5365,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2025 u71 71),Z6254,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨Z3045,(R (R Z7090 u71 71) u118 118),Z3045,Z3045⟩⟩,⟨⟨Z539,Z4875,Z539,Z539⟩,⟨(R u96 Z1458 96),Z5583,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6442,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7372 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5775,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z6746 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3488,Z7555,Z3488,Z3488⟩⟩,⟨⟨Z995,Z5223,Z995,Z995⟩,⟨Z1859,Z5980,Z1859,Z1859⟩,⟨Z2737,Z6937,Z2737,Z2737⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,Z5233,Z1008,Z1008⟩,⟨Z1868,Z5998,Z1868,Z1868⟩,⟨Z2749,Z6946,Z2749,Z2749⟩⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,⟨(R u96 Z1236 96),Z5375,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z6270,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3050,(R Z7099 u71 71),Z3050,Z3050⟩⟩,⟨⟨Z547,Z4902,Z547,Z547⟩,⟨(R u25 Z1478 25),Z5603,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R u112 Z2285 112),Z6538,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7387,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z740,Z5068,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5783,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),Z6769,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3496,Z7588,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1034,Z5262,Z1034,Z1034⟩,⟨(R Z1896 u33 33),Z6050,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6993,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z309,Z4556,Z309,Z309⟩,⟨(R u122 Z1351 122),Z5408,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z6316,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3109,(R Z7146 u71 71),Z3109,Z3109⟩⟩,⟨⟨Z599,Z4930,Z599,Z599⟩,⟨(R u32 Z1532 32),Z5679,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z6580,Z2330,Z2330⟩,⟨Z3335,Z7421,Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5122,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1753,Z5816,Z1753,Z1753⟩,⟨(R u112 Z2482 112),Z6800,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3559,Z7622,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z181,Z3831,Z181,Z181⟩,⟨(R Z1116 u21 21),Z5298,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1937,(R Z6106 u71 71),Z1937,Z1937⟩,⟨(R u122 Z2978 122),Z7026,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z375,Z4767,Z375,Z375⟩,⟨Z1404,Z5478,Z1404,Z1404⟩,⟨(R u41 Z2202 41),Z6348,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨(R Z3155 u117 117),(R Z7302 u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z640 u9 9),Z4986,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1575 32),Z5712,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z6626,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3395,Z7467,Z3395,Z3395⟩⟩,⟨⟨Z926,Z5147,Z926,Z926⟩,⟨Z1808,Z5863,Z1808,Z1808⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6861,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3632,(R Z7762 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3870,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1185 85),Z5336,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1984,(R (R Z6152 u71 71) u118 118),Z1984,Z1984⟩,⟨Z3018,(R Z7073 u71 71),Z3018,Z3018⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4821,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1431 32),Z5540,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z6400,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3233 u55 55),Z7353,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z670 u69 69),Z5048,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1608 96),Z5745,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z6721,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3445,(R Z7526 u118 118),Z3445,Z3445⟩⟩,⟨⟨Z980,Z5188,Z980,Z980⟩,⟨Z1843,Z5951,Z1843,Z1843⟩,⟨Z2673,(R Z6900 u71 71),Z2673,Z2673⟩,⟨Z3660,(R Z7811 u118 118),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3756,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1017,Z5241,Z1017,Z1017⟩,⟨Z1873,(R Z6010 u118 118),Z1873,Z1873⟩,⟨(R Z2756 u50 50),Z6953,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z292,Z4156,Z292,Z292⟩,⟨(R u96 Z1245 96),Z5381,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),Z6285,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3074 u58 58),(R Z7106 u71 71),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z554,Z4911,Z554,Z554⟩,⟨(R Z1490 u21 21),Z5649,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u41 Z2302 41),(R Z6550 u118 118),(R u41 Z2302 41),(R u41 Z2302 41)⟩,⟨Z3319,Z7401,Z3319,Z3319⟩⟩,⟨⟨Z746,Z5072,Z746,Z746⟩,⟨(R u96 Z1658 96),Z5787,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),Z6779,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3503,Z7596,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z159,Z3799,Z159,Z159⟩,⟨Z1038,Z5266,Z1038,Z1038⟩,⟨(R (R Z1920 u69 69) u117 117),Z6066,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2840,Z7000,Z2840,Z2840⟩⟩,⟨⟨Z316,Z4720,Z316,Z316⟩,⟨(R u25 Z1364 25),Z5414,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨(R u41 Z2141 41),Z6320,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3119,(R (R Z7158 u71 71) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R Z617 u74 74),Z4935,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),Z5694,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2341,Z6596,Z2341,Z2341⟩,⟨Z3351,Z7447,Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5132,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1761 u114 114),Z5842,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2487 112),Z6809,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3579,Z7733,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z185,Z3855,Z185,Z185⟩,⟨(R u85 Z1122 85),Z5303,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1950,(R Z6118 u71 71),Z1950,Z1950⟩,⟨(R u122 Z2985 122),(R Z7053 u71 71),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z401 u71 71),Z4776,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R Z1408 u89 89),Z5498,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2208,Z6366,Z2208,Z2208⟩,⟨Z3166,Z7312,Z3166,Z3166⟩⟩,⟨⟨Z647,Z5014,Z647,Z647⟩,⟨(R u32 Z1579 32),Z5723,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z6666,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3417,(R Z7482 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5160,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1815,Z5867,Z1815,Z1815⟩,⟨Z2628,(R Z6876 u118 118),Z2628,Z2628⟩,⟨Z3639,Z7774,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z249,Z3874,Z249,Z249⟩,⟨(R u32 Z1203 32),Z5345,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1998 u55 55),(R Z6166 u71 71),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z3028,(R Z7080 u71 71),Z3028,Z3028⟩⟩,⟨⟨Z519,Z4844,Z519,Z519⟩,⟨(R u96 Z1445 96),Z5548,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6416,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u119 Z3248 119),Z7360,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u10 Z678 10),Z5053,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1633 32),Z5749,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),(R Z6732 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,(R Z7534 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R Z986 u81 81),Z5194,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1847,(R Z5960 u71 71),Z1847,Z1847⟩,⟨(R Z2678 u114 114),Z6923,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3666,(R Z7848 u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,Z5252,Z1022,Z1022⟩,⟨Z1881,Z6028,Z1881,Z1881⟩,⟨(R u119 Z2821 119),Z6961,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z296 u69 69),Z4216,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5389,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2070 112),Z6290,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z3080 122),(R (R Z7132 u71 71) u118 118),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z561,Z4920,Z561,Z561⟩,⟨(R u85 Z1507 85),Z5660,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u41 Z2308 41),Z6565,(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨Z3323,(R Z7406 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z766,Z5083,Z766,Z766⟩,⟨Z1712,Z5807,Z1712,Z1712⟩,⟨(R u112 Z2474 112),Z6785,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3512,Z7603,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3813,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1070 85),Z5274,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1925,Z6072,Z1925,Z1925⟩,⟨(R Z2865 u55 55),Z7007,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z323 u3 3),Z4741,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u25 Z1375 25),Z5448,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u122 Z2176 122),Z6328,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3126 u57 57),(R (R Z7166 u71 71) u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z626,Z4946,Z626,Z626⟩,⟨(R u96 Z1556 96),Z5700,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2345,Z6608,Z2345,Z2345⟩,⟨Z3372,Z7453,Z3372,Z3372⟩⟩,⟨⟨Z883,Z5138,Z883,Z883⟩,⟨Z1770,Z5855,Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z6816,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,Z7742,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z189,Z3860,Z189,Z189⟩,⟨(R u85 Z1129 85),Z5308,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1957,(R Z6134 u71 71),Z1957,Z1957⟩,⟨(R u122 (R Z2994 u114 114) 122),(R Z7059 u71 71),(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨(R u65 Z443 65),Z4782,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1412 u89 89),Z5506,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2235,Z6371,Z2235,Z2235⟩,⟨(R Z3184 u58 58),Z7319,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z656,Z5026,Z656,Z656⟩,⟨(R u96 Z1599 96),Z5730,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z6684 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3427,Z7493,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5174,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z5871,Z1820,Z1820⟩,⟨Z2648,(R Z6887 u71 71),Z2648,Z2648⟩,⟨Z3645,Z7786,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z261,Z3879,Z261,Z261⟩,⟨(R u32 Z1215 32),Z5360,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z6240,Z2014,Z2014⟩,⟨Z3038,(R Z7086 u71 71),Z3038,Z3038⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4861,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5574,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6428,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3260,Z7368,Z3260,Z3260⟩⟩,⟨⟨(R Z720 u74 74),Z5059,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1645 96),Z5764,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R Z6740 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,(R Z7541 u118 118),Z3463,Z3463⟩⟩,⟨⟨Z991,Z5202,Z991,Z991⟩,⟨Z1856,Z5974,Z1856,Z1856⟩,⟨(R u49 Z2698 49),Z6932,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,Z5257,Z1027,Z1027⟩,⟨Z1891,Z6042,Z1891,Z1891⟩,⟨(R u119 Z2831 119),(R Z6966 u118 118),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z302,Z4248,Z302,Z302⟩,⟨(R u25 Z1312 25),Z5395,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u41 Z2084 41),Z6300,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3103,(R Z7139 u71 71),Z3103,Z3103⟩⟩,⟨⟨(R u10 Z567 10),Z4926,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1521 32),Z5669,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u41 Z2314 41),Z6570,(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨Z3327,Z7414,Z3327,Z3327⟩⟩,⟨⟨Z773,Z5105,Z773,Z773⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5811,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z6793,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3540,Z7610,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z174,Z3827,Z174,Z174⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5287,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1931,(R Z6084 u118 118),Z1931,Z1931⟩,⟨(R u122 (R u113 Z2921 113) 122),Z7014,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z356,Z4757,Z356,Z356⟩,⟨Z1394,Z5470,Z1394,Z1394⟩,⟨(R u41 Z2191 41),Z6342,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3144,Z7297,Z3144,Z3144⟩⟩,⟨⟨Z633,Z4974,Z633,Z633⟩,⟨(R u96 Z1560 96),Z5704,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z6622,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3384,Z7460,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5143,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5859,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2604 113),Z6847,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3617,(R Z7754 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z193,Z3864,Z193,Z193⟩,⟨(R Z1173 u55 55),Z5312,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1974 u118 118),(R Z6139 u71 71),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2999,(R Z7067 u71 71),Z2999,Z2999⟩⟩,⟨⟨(R u10 Z475 10),Z4797,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1424 32),Z5524,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2239 u105 105),(R Z6382 u118 118),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3211,Z7326,Z3211,Z3211⟩⟩,⟨⟨(R Z665 u69 69),Z5042,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1603 96),Z5741,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),Z6712,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,Z7500,Z3434,Z3434⟩⟩,⟨⟨Z968,Z5183,Z968,Z968⟩,⟨Z1828,Z5914,Z1828,Z1828⟩,⟨Z2660,(R Z6893 u71 71),Z2660,Z2660⟩,⟨Z3652,(R Z7803 u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3883,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1221 32),Z5368,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z6258,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3046,(R Z7093 u71 71),Z3046,Z3046⟩⟩,⟨⟨Z541,Z4878,Z541,Z541⟩,⟨Z1466,Z5585,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6444,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7375,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨(R u96 Z1650 96),Z5776,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R Z6747 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3489,Z7556,Z3489,Z3489⟩⟩,⟨⟨Z996,Z5224,Z996,Z996⟩,⟨Z1860,Z5990,Z1860,Z1860⟩,⟨Z2738,Z6938,Z2738,Z2738⟩,Z3699⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35227 ok35227)
