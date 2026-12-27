import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s19461 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 9371756733043346669614) (lf 286731) (lf 286731)) (node (lf 4094074925) (lf 738667307118788620) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 9076743951245441122378) (lf 17114587295) (lf 17114587295)) (lf 3195205)) (node (node (lf 47832447000599) (lf 127554154201096) (lf 47832447000599) (lf 47832447000599)) (node (lf 15503843529) (lf 137447140917262) (lf 15503843529) (lf 15503843529)) (lf 138554572898476) (lf 3391869)) (node (node (lf 125356406571173) (lf 909815645750247450) (lf 125356406571173) (lf 125356406571173)) (node (lf 14027448525) (lf 107756703236116) (lf 14027448525) (lf 14027448525)) (lf 136905775554793) (lf 1080956277062393896)) (node (node (lf 11879653521) (lf 909804095508938760) (lf 11879653521) (lf 11879653521)) (node (lf 14564384969) (lf 8560172040397571784730) (lf 14564384969) (lf 14564384969)) (lf 3211529) (lf 7822230214356251344912))) (node (node (node (lf 1155085) (lf 9371900848231422787630) (lf 1155085) (lf 1155085)) (node (lf 4228341807) (lf 7748326142271943819276) (lf 4228341807) (lf 4228341807)) (lf 1712289) (lf 3342675)) (node (node (lf 50029859659787) (lf 1157540562351046668) (lf 50029859659787) (lf 50029859659787)) (node (lf 14027399365) (lf 882795691481792526) (lf 14027399365) (lf 14027399365)) (lf 1153054011328954544) (lf 954842291477176336)) (node (node (lf 127555698237604) (lf 1157559255659610148) (lf 127555698237604) (lf 127555698237604)) (node (lf 133605361361107) (lf 1126034055449444372) (lf 133605361361107) (lf 133605361361107)) (lf 139105067229403) (lf 1116988373153112110)) (node (node (lf 16443187381) (lf 137447140868104) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139091) (lf 9076897047244492931098) (lf 138003542139091) (lf 138003542139091)) (lf 3277079) (lf 9371765728147973521432))) (node (node (node (lf 112161729937549) (lf 9372026953419035902006) (lf 112161729937549) (lf 112161729937549)) (node (lf 1564861) (lf 1107962482066243596) (lf 1564861) (lf 1564861)) (lf 16443547813) (lf 3260771)) (node (node (lf 846764701413228684) (lf 17247289358) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 119860593524939) (lf 1044942872669356046) (lf 119860593524939) (lf 119860593524939)) (lf 1675407239156768852) (lf 1143997876691820568)) (node (node (lf 11611185293) (lf 945863684692525124) (lf 11611185293) (lf 11611185293)) (node (lf 134704738771155) (lf 135247849373718) (lf 134704738771155) (lf 134704738771155)) (lf 8523833463) (lf 1117002666804314179)) (node (node (lf 8120639543) (lf 1098962979258581000) (lf 8120639543) (lf 8120639543)) (node (lf 9224362949183415074970) (lf 9224317882944665042980) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309861) (lf 6715371534432717832222))) (node (node (node (lf 82209907429036952849072140) (lf 9372026971011221946454) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 565315) (lf 9224317869750525509644) (lf 565315) (lf 565315)) (lf 9150666052579048063176) (lf 3162487)) (node (node (lf 1319071) (lf 111061479538708) (lf 1319071) (lf 1319071)) (node (lf 14832738501) (lf 1126034055449444366) (lf 14832738501) (lf 14832738501)) (lf 1684415537923153974) (lf 927828389891956766)) (node (node (lf 3288719401) (lf 1157552661676752978) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151126) (lf 7231862351899992031258) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162371) (lf 1117012562409111587)) (node (node (lf 1531963) (lf 1126015363751493640) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 1108019656671526950) (lf 14832738461) (lf 14832738461)) (lf 3506479) (lf 9371729708147047514152)))) (node (node (node (node (lf 40133852274697) (lf 9371783754641110941742) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107757) (lf 1098955282677137420) (lf 8389107757) (lf 8389107757)) (node (lf 1827033) (lf 9224416983027188301898) (lf 1827033) (lf 1827033)) (lf 3457353)) (node (node (lf 1252047979033116695) (lf 141296639524876) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1892553) (lf 134148203397134) (lf 1892553) (lf 1892553)) (lf 7584178223) (lf 3383707)) (node (node (lf 1324087980348203042) (lf 1157552657918656538) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14027432137) (lf 137447141064724) (lf 14027432137) (lf 14027432137)) (lf 9445854497302006923448) (lf 927836086473351212)) (node (node (lf 16308953269) (lf 1125976880843948040) (lf 16308953269) (lf 16308953269)) (node (lf 16711885013) (lf 7748542322750639390746) (lf 16711885013) (lf 16711885013)) (lf 3178765) (lf 9372080975723843518480))) (node (node (node (lf 42333143965709) (lf 9371927869829187059758) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341855) (lf 9224065668171392303116) (lf 8523341855) (lf 8523341855)) (lf 1892581) (lf 3539287)) (node (node (lf 10404369013426501148682) (lf 1157562552583929868) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 15638143177) (lf 1098968476816801806) (lf 15638143177) (lf 15638143177)) (lf 2007283) (lf 1116971880478695440)) (node (node (lf 12483674284) (lf 141300398063654) (lf 12483674284) (lf 12483674284)) (node (lf 133055269994707) (lf 909811792090447894) (lf 133055269994707) (lf 133055269994707)) (lf 1144052860663513306) (lf 954862082686738484)) (node (node (lf 1098981675520925860) (lf 115454224007176) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122610245066955) (lf 909817289648685092) (lf 122610245066955) (lf 122610245066955)) (lf 3195163) (lf 9372026936926361485336))) (node (node (node (lf 25840603766799) (lf 9371927884122838220872) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105535) (lf 8560172032700990390284) (lf 2105535) (lf 2105535)) (lf 2023655) (lf 3211625)) (node (node (lf 17044242358287) (lf 141300800765966) (lf 17044242358287) (lf 17044242358287)) (node (lf 1679437) (lf 945866977925742606) (lf 1679437) (lf 1679437)) (lf 136905641074869) (lf 927827290380328988)) (node (node (lf 1417357) (lf 1157559257807093828) (lf 1417357) (lf 1417357)) (node (lf 134705007206597) (lf 1044942872669356054) (lf 134705007206597) (lf 134705007206597)) (lf 9445881521099733975230) (lf 954876376337989667)) (node (node (lf 8120639529) (lf 1125990074983677960) (lf 8120639529) (lf 8120639529)) (node (lf 8389369941) (lf 945863679390810150) (lf 8389369941) (lf 8389369941)) (lf 3227943) (lf 9371702681051725103134))) (node (node (node (lf 936845490254913676) (lf 88520081375240) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 46734412161093) (lf 9224470992137856385036) (lf 46734412161093) (lf 46734412161093)) (lf 9150666052579047833768) (lf 3277175)) (node (node (lf 303139) (lf 90170758299670) (lf 303139) (lf 303139)) (node (lf 5436465227) (lf 738675003700232212) (lf 5436465227) (lf 5436465227)) (lf 140204310323383) (lf 981871586225446942)) (node (node (lf 3288702993) (lf 1157562557281550418) (lf 3288702993) (lf 3288702993)) (node (lf 14967038163) (lf 9002749782979330211866) (lf 14967038163) (lf 14967038163)) (lf 3227907) (lf 1144046255204073507)) (node (node (lf 12685107355) (lf 693631310173945868) (lf 12685107355) (lf 12685107355)) (node (lf 6376054815) (lf 9002920942854914785348) (lf 6376054815) (lf 6376054815)) (lf 3408183) (lf 8855256902879259574312)))) (node (node (node (node (lf 1188989886728896521) (lf 7822347324439237607470) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12685107357) (lf 76968364261388) (lf 12685107357) (lf 12685107357)) (node (lf 1810649) (lf 9224416987425234813010) (lf 1810649) (lf 1810649)) (lf 3342667)) (node (node (lf 84628054252200188107210760) (lf 1157509776025010188) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1892567) (lf 84664945688590) (lf 1892567) (lf 1892567)) (lf 8523702351) (lf 711647910458277904)) (node (node (lf 31338833174537) (lf 1125988427864424474) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399313) (lf 945866977925742612) (lf 14027399313) (lf 14027399313)) (lf 69827377979483) (lf 900815587818102830)) (node (node (lf 133053390700724) (lf 90162369511432) (lf 133053390700724) (lf 133053390700724)) (node (lf 16711884953) (lf 9224281848650087874586) (lf 16711884953) (lf 16711884953)) (lf 3244303) (lf 9371657641756916432920))) (node (node (node (lf 9887797121270329483274) (lf 9371765743541136310324) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 17114325179) (lf 8560027917512914272268) (lf 17114325179) (lf 17114325179)) (lf 1908965) (lf 3408225)) (node (node (lf 102265185861787) (lf 88521021014030) (lf 102265185861787) (lf 102265185861787)) (node (lf 50032947060747) (lf 111055640772622) (lf 50032947060747) (lf 50032947060747)) (lf 16846315731) (lf 711652308504789016)) (node (node (lf 1523886) (lf 127554154201126) (lf 1523886) (lf 1523886)) (node (lf 48933972369477) (lf 90162503909398) (lf 48933972369477) (lf 48933972369477)) (lf 1144052310303523002) (lf 1144014369366392867)) (node (node (lf 11437512784544570728486) (lf 90162369576968) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 138003407855819) (lf 1125990074983694372) (lf 138003407855819) (lf 138003407855819)) (lf 3522845) (lf 9150395794262824747036))) (node (node (node (lf 43433863667727) (lf 8043708269816829296716) (lf 43433863667727) (lf 43433863667727)) (node (lf 2105533) (lf 7748542315054057996300) (lf 2105533) (lf 2105533)) (lf 62129453998121) (lf 3285391)) (node (node (lf 104464343359642) (lf 141302814277646) (lf 104464343359642) (lf 104464343359642)) (node (lf 14027432139) (lf 1126010965704917006) (lf 14027432139) (lf 14027432139)) (lf 9150688575524852891828) (lf 756691603313459230)) (node (node (lf 11611185293) (lf 1157562556342026308) (lf 11611185293) (lf 11611185293)) (node (lf 1098997070630109380) (lf 1098989367538040854) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1056895) (lf 1117005965339246659)) (node (node (lf 12416639129) (lf 945863679390810120) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 945866977925742630) (lf 14832853205) (lf 14832853205)) (lf 3424553) (lf 8043708244528061857822))) (node (node (node (lf 46732801155093) (lf 10804690952) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747322053) (lf 90162369560590) (lf 117111747322053) (lf 117111747322053)) (lf 8255266891) (lf 3424633)) (node (node (lf 1315075283132653602) (lf 115459526115350) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14027448523) (lf 945840589646282772) (lf 14027448523) (lf 14027448523)) (lf 9372063017957968232630) (lf 1134993975837745182)) (node (node (lf 7583703057) (lf 1157562559563251828) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568621101266) (lf 909811792090546202) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3293443) (lf 7822104113566684741648)) (node (node (lf 1532059) (lf 909804095508955148) (lf 1532059) (lf 1532059)) (node (lf 14967070927) (lf 9002956971651933814852) (lf 14967070927) (lf 14967070927)) (lf 3375425) (lf 8855392010868080934952)))) (node (node (node (node (lf 5033271307) (lf 8043735274921919152174) (lf 5033271307) (lf 5033271307)) (node (lf 12684992669) (lf 1098955282677153804) (lf 12684992669) (lf 12684992669)) (lf 1777873) (lf 3195219)) (node (node (lf 118759605141657) (lf 882794047046451212) (lf 118759605141657) (lf 118759605141657)) (node (lf 44535120437257) (lf 1098962979258581006) (lf 44535120437257) (lf 44535120437257)) (lf 1648386739964330030) (lf 819734301515366416)) (node (node (lf 128104984289445) (lf 1157532867380150308) (lf 128104984289445) (lf 128104984289445)) (node (lf 1522263958689046594) (lf 1126010965704917012) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 13946306041455445885018) (lf 963865983540813870)) (node (node (lf 1482805) (lf 115454223958024) (lf 1482805) (lf 1482805)) (node (lf 67626072694811) (lf 9224317877447106904090) (lf 67626072694811) (lf 67626072694811)) (lf 3277077) (lf 7895963151853741735960))) (node (node (node (lf 112711552868493) (lf 9298113875234985246772) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226783) (lf 882782497342275596) (lf 12819226783) (lf 12819226783)) (lf 2007269) (lf 3539297)) (node (node (lf 119859250970779) (lf 90168610816014) (lf 119859250970779) (lf 119859250970779)) (node (lf 99740291179273090748661770) (lf 135247849373710) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68727597867093) (lf 954846689523687448)) (node (node (lf 11879686309) (lf 137449758998566) (lf 11879686309) (lf 11879686309)) (node (lf 64327135158293) (lf 1107975676205760534) (lf 64327135158293) (lf 64327135158293)) (lf 16980599029) (lf 927851479636181059)) (node (node (lf 1515577) (lf 882790193923571720) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 7748542328248197529636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178789) (lf 9150539909450900865052))) (node (node (node (lf 9961593105864873598986) (lf 9372026966613175435342) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1450145) (lf 9224281840953506480140) (lf 1450145) (lf 1450145)) (lf 1621361843598065704) (lf 3178869)) (node (node (lf 270367) (lf 141304022384654) (lf 270367) (lf 270367)) (node (lf 14832738507) (lf 1099005860212703246) (lf 14832738507) (lf 14832738507)) (lf 69827109511223) (lf 819741998096760862)) (node (node (lf 11142112670088899641358) (lf 1157559258209747018) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 65426915254295) (lf 1108013059601661974) (lf 65426915254295) (lf 65426915254295)) (lf 2105599) (lf 1144030862041055299)) (node (node (lf 16711622837) (lf 1044946171204288520) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 1126010965704917030) (lf 14832804045) (lf 14832804045)) (lf 3457325) (lf 7600842277067709333544))) (node (node (node (lf 1243039680132481045) (lf 10804838408) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 125358017413317) (lf 115454224007182) (lf 125358017413317) (lf 125358017413317)) (lf 16980222125) (lf 3219847)) (node (node (lf 98967590600869) (lf 137449758998550) (lf 98967590600869) (lf 98967590600869)) (node (lf 5436465225) (lf 1125984577425457172) (lf 5436465225) (lf 5436465225)) (lf 2039929) (lf 783718698635870248)) (node (node (lf 16174686383) (lf 76967290437640) (lf 16174686383) (lf 16174686383)) (node (lf 8120901717) (lf 1107970178647638042) (lf 8120901717) (lf 8120901717)) (lf 3416479) (lf 8855193839290336739344)) (node (node (lf 1548349) (lf 1107962482066046988) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 9076843027138708570180) (lf 17114587351) (lf 17114587351)) (lf 3506497) (lf 9371927866530652176424))))) (node (node (node (node (node (lf 548875) (lf 7896026214343152943150) (lf 548875) (lf 548875)) (node (lf 4094074909) (lf 76968364245004) (lf 4094074909) (lf 4094074909)) (node (lf 761937) (lf 9224317903835385970762) (lf 761937) (lf 761937)) (lf 3260741)) (node (node (lf 47832447049751) (lf 141302814277640) (lf 47832447049751) (lf 47832447049751)) (node (lf 1695945) (lf 2550317070) (lf 1695945) (lf 1695945)) (lf 138553767592108) (lf 3416479)) (node (node (lf 10846928735012546469922) (lf 1157536165243994138) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14027448521) (lf 111055640772628) (lf 14027448521) (lf 14027448521)) (lf 136905775456441) (lf 1116985074618228776)) (node (node (lf 16174686377) (lf 945832893064773640) (lf 16174686377) (lf 16174686377)) (node (lf 16711885015) (lf 9002893898167406329882) (lf 16711885015) (lf 16711885015)) (lf 3260681) (lf 9371765723749927010320))) (node (node (node (lf 24740152582155) (lf 9150548926545760272430) (lf 24740152582155) (lf 24740152582155)) (node (lf 4228309023) (lf 8559982881516640485388) (lf 4228309023) (lf 4228309023)) (lf 9445732885817342951584) (lf 3539285)) (node (node (lf 10404224882845128286218) (lf 1157559254048997388) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 14564270277) (lf 909817289648668686) (lf 14564270277) (lf 14564270277)) (lf 16577896691) (lf 963849490866397200)) (node (node (lf 127555698294953) (lf 1157560355171254308) (lf 127555698294953) (lf 127555698294953)) (node (lf 133605361377491) (lf 1126035154961088532) (lf 133605361377491) (lf 133605361377491)) (lf 139105067229371) (lf 1135002771931029550)) (node (node (lf 12685058213) (lf 1476558856) (lf 12685058213) (lf 12685058213)) (node (lf 121510733439131) (lf 9224470999834437779482) (lf 121510733439131) (lf 121510733439131)) (lf 3293463) (lf 7822338305145354944536))) (node (node (node (lf 918828892453732493) (lf 9372062982216054931510) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564857) (lf 1125976880844161036) (lf 1564857) (lf 1564857)) (lf 15369543845) (lf 3309923)) (node (node (lf 990895282853224602) (lf 107762944606222) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13826097355) (lf 1098986069003108366) (lf 13826097355) (lf 13826097355)) (lf 1675405039931916340) (lf 1143997876692082712)) (node (node (lf 1417381) (lf 945863682545041476) (lf 1417381) (lf 1417381)) (node (lf 121510330785989) (lf 137447141064726) (lf 121510330785989) (lf 121510330785989)) (lf 115457138711704186634616894) (lf 1144024264971190339)) (node (node (lf 3825639465) (lf 1107970178647539720) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956382669815962) (lf 9003056033251550101540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326245) (lf 7600815249972386922526))) (node (node (node (lf 82209907429036952849055752) (lf 9372063002007264231514) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 614467) (lf 9076842996352382992396) (lf 614467) (lf 614467)) (lf 9150666052579048063144) (lf 3211639)) (node (node (lf 1319069) (lf 141301337702420) (lf 1319069) (lf 1319069)) (node (lf 13758931085) (lf 1126035154961088526) (lf 13758931085) (lf 13758931085)) (lf 1684412239320891446) (lf 954849988058570782)) (node (node (lf 3288719377) (lf 1157559258746617938) (lf 3288719377) (lf 3288719377)) (node (lf 14564384979) (lf 7453223280784909303834) (lf 14564384979) (lf 14564384979)) (lf 3187075) (lf 1135026961187029027)) (node (node (lf 1414164371881811994) (lf 1099005860212703240) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16980353181) (lf 1126034055449444390) (lf 16980353181) (lf 16980353181)) (lf 3375413) (lf 7822230227550390878248)))) (node (node (node (node (lf 40134926016521) (lf 7822320302841473335342) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107741) (lf 1107962482066096140) (lf 8389107741) (lf 8389107741)) (node (lf 1827025) (lf 9224471026222716846154) (lf 1827025) (lf 1827025)) (lf 3162443)) (node (node (lf 13745439023113) (lf 88520081440780) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503909071) (lf 135247849242638) (lf 15503909071) (lf 15503909071)) (lf 8523751503) (lf 684626312694005776)) (node (node (lf 1384489) (lf 1157559254988521498) (lf 1384489) (lf 1384489)) (node (lf 16174948557) (lf 909834881834975252) (lf 16174948557) (lf 16174948557)) (lf 9445854496202495295672) (lf 954857684640038947)) (node (node (lf 16308986037) (lf 1342291976) (lf 16308986037) (lf 16308986037)) (node (lf 14564368537) (lf 8560199061995336056858) (lf 14564368537) (lf 14564368537)) (lf 3195149) (lf 6198808653873847435288))) (node (node (node (lf 42334217707533) (lf 9150666020136072118318) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819325111) (lf 738667307253137420) (lf 12819325111) (lf 12819325111)) (lf 1990885) (lf 3359067)) (node (node (lf 120407194837147) (lf 10804690958) (lf 120407194837147) (lf 120407194837147)) (node (lf 1044953874766045380) (lf 1107975676205760526) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 16846348531) (lf 1143993478645309456)) (node (node (lf 12483674284) (lf 141300800765990) (lf 12483674284) (lf 12483674284)) (node (lf 133055538430163) (lf 945840589646282774) (lf 133055538430163) (lf 133055538430163)) (lf 1144052860663513274) (lf 981883680853491747)) (node (node (lf 1499191) (lf 135247849226248) (lf 1499191) (lf 1499191)) (node (lf 138003676356819) (lf 945846087204519972) (lf 138003676356819) (lf 138003676356819)) (lf 3244315) (lf 9372080980121890029592))) (node (node (node (lf 43432789811215) (lf 9372026963314640552008) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548473) (lf 9002893890470824935436) (lf 1548473) (lf 1548473)) (lf 1908841) (lf 3309929)) (node (node (lf 52228882882575) (lf 115459526115342) (lf 52228882882575) (lf 52228882882575)) (node (lf 42336231399437) (lf 1044946171204288526) (lf 42336231399437) (lf 42336231399437)) (lf 139104664330421) (lf 954848888546943004)) (node (node (lf 97318390243469) (lf 1107993271278157892) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 1126007667169984534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153061709118423230) (lf 963883575726948419)) (node (node (lf 8120639513) (lf 111055640772616) (lf 8120639513) (lf 8120639513)) (node (lf 6241820701) (lf 1098986069003108390) (lf 6241820701) (lf 6241820701)) (lf 3260711) (lf 8043564129339985739806))) (node (node (node (lf 114361021759633) (lf 76974471086088) (lf 114361021759633) (lf 114361021759633)) (node (lf 1459208065542299714) (lf 9224479999337111142412) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 9150666052578913616040) (lf 3309943)) (node (node (lf 319523) (lf 10804838422) (lf 319523) (lf 319523)) (node (lf 6375989323) (lf 84664945688596) (lf 6375989323) (lf 6375989323)) (lf 140204310192311) (lf 1080950779503992862)) (node (node (lf 7583703085) (lf 1157559260223012968) (lf 7583703085) (lf 7583703085)) (node (lf 135804653068499) (lf 9076536759274302636058) (lf 135804653068499) (lf 135804653068499)) (lf 3252619) (lf 1144046255204073539)) (node (node (lf 1564859) (lf 738667307118739468) (lf 1564859) (lf 1564859)) (node (lf 6375989279) (lf 9076707919149887209540) (lf 6375989279) (lf 6375989279)) (lf 3424567) (lf 9371765736944066543656)))) (node (node (node (node (lf 1188989886728962057) (lf 8043708253324154880046) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16980091067) (lf 882782497342144524) (lf 16980091067) (lf 16980091067)) (node (lf 1810641) (lf 9224471030620763357266) (lf 1810641) (lf 1810641)) (lf 3457357)) (node (node (lf 14496825497) (lf 738678858970333196) (lf 14496825497) (lf 14496825497)) (node (lf 126458200178888) (lf 882790193923571726) (lf 126458200178888) (lf 126458200178888)) (lf 8523702319) (lf 756683906732064784)) (node (node (lf 57727112241161) (lf 90170758316068) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948497) (lf 1044946171204288532) (lf 16174948497) (lf 16174948497)) (lf 69827377979451) (lf 918829986596020270)) (node (node (lf 16241836212) (lf 2550251528) (lf 16241836212) (lf 16241836212)) (node (lf 1794139) (lf 8560235090792355086362) (lf 1794139) (lf 1794139)) (lf 3293455) (lf 6641584554839210524696))) (node (node (node (lf 9887797121271134789642) (lf 7822320306140008218676) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12819292335) (lf 9002749775282748817420) (lf 12819292335) (lf 12819292335)) (lf 16443580645) (lf 3440993)) (node (node (lf 119857371906203) (lf 141297579147278) (lf 119857371906203) (lf 119857371906203)) (node (lf 58829040082955) (lf 115454224154638) (lf 58829040082955) (lf 58829040082955)) (lf 2056435) (lf 756688304778575896)) (node (node (lf 1417261) (lf 141302814277670) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 882795691481792534) (lf 51132995625029) (lf 51132995625029)) (lf 2072701) (lf 1144014369366499382)) (node (node (lf 16577405111) (lf 111055640641544) (lf 16577405111) (lf 16577405111)) (node (lf 120410684874907) (lf 7453367401470543560740) (lf 120410684874907) (lf 120410684874907)) (lf 3359007) (lf 9297969746852769595420))) (node (node (node (lf 9961448981879765196810) (lf 9371927887421373104206) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1515697) (lf 8560199054298754662412) (lf 1515697) (lf 1515697)) (lf 66527500509225) (lf 3309935)) (node (node (lf 122056529404058) (lf 141303619682318) (lf 122056529404058) (lf 122056529404058)) (node (lf 114912724082829) (lf 1044950569250865166) (lf 114912724082829) (lf 114912724082829)) (lf 9298262528114529304756) (lf 774706001822973982)) (node (node (lf 1433647) (lf 945866983227408458) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 1107996566926999574) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1056893) (lf 1144027563506122787)) (node (node (lf 16711622839) (lf 1044942872669356040) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 1044946171204288550) (lf 14832853197) (lf 14832853197)) (lf 3457321) (lf 9372026940224896368670))) (node (node (node (lf 46732801187861) (lf 10804707336) (lf 46732801187861) (lf 46732801187861)) (node (lf 125908377215173) (lf 2550300686) (lf 125908377215173) (lf 125908377215173)) (lf 16175112365) (lf 3449251)) (node (node (lf 1315079681179164706) (lf 127554154201110) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14966972619) (lf 1044919782924828692) (lf 14966972619) (lf 14966972619)) (lf 9150697582724241866934) (lf 1134993975838007326)) (node (node (lf 11879702701) (lf 1157562559697469558) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 945840589646381082) (lf 1777753) (lf 1777753)) (lf 3318163) (lf 7822122127965194256400)) (node (node (lf 2056379) (lf 945832893064790028) (lf 2056379) (lf 2056379)) (node (lf 17114587355) (lf 9076743947946906239044) (lf 17114587355) (lf 17114587355)) (lf 3408193) (lf 8043744278822639026216)))) (node (node (node (node (lf 1812062219) (lf 8855392014166615818286) (lf 1812062219) (lf 1812062219)) (node (lf 16980091053) (lf 1107962482066112524) (lf 16980091053) (lf 16980091053)) (lf 2105561) (lf 3227987)) (node (node (lf 1269787) (lf 1157532865769537548) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 1107970178647539726) (lf 48933166948361) (lf 48933166948361)) (lf 1974385) (lf 900799095143686160)) (node (node (lf 101166882300068) (lf 1157536165915082788) (lf 101166882300068) (lf 101166882300068)) (node (lf 1522266157712302146) (lf 1126015363751493652) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 13946297033705294348346) (lf 981880382318559267)) (node (node (lf 64324987297813) (lf 127550328258568) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626072629275) (lf 9003056027753991962650) (lf 67626072629275) (lf 67626072629275)) (lf 3293461) (lf 7822230218754297856024))) (node (node (node (lf 112711552966797) (lf 9371900851529957670964) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114325167) (lf 909804095509151756) (lf 17114325167) (lf 17114325167)) (lf 1876165) (lf 3162467)) (node (node (lf 15944730714125) (lf 141298250317838) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233316286277107722) (lf 137447141064718) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 68727597867061) (lf 981868287690563608)) (node (node (lf 11879686285) (lf 141304022384678) (lf 11879686285) (lf 11879686285)) (node (lf 64327135043605) (lf 1125990074983677974) (lf 64327135043605) (lf 64327135043605)) (lf 16980549853) (lf 963880277192015939)) (node (node (lf 3825655861) (lf 909811792090447880) (lf 3825655861) (lf 3825655861)) (node (lf 8191345281055680184474) (lf 8560199067492894195748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195173) (lf 9298113862040845713436))) (node (node (node (lf 1187857) (lf 9372062995410194464846) (lf 1187857) (lf 1187857)) (node (lf 2105521) (lf 8560235083095773691916) (lf 2105521) (lf 2105521)) (lf 128108608430249) (lf 3277173)) (node (node (lf 270365) (lf 10804707348) (lf 270365) (lf 270365)) (node (lf 13758980237) (lf 1108013059601661966) (lf 13758980237) (lf 13758980237)) (lf 66528440148023) (lf 837756396002107422)) (node (node (lf 12752126127) (lf 1157560357721391178) (lf 12752126127) (lf 12752126127)) (node (lf 65426781003799) (lf 1126027458379579414) (lf 65426781003799) (lf 65426781003799)) (lf 2105597) (lf 981902372551442467)) (node (node (lf 12416524441) (lf 1098989367538040840) (lf 12416524441) (lf 12416524441)) (node (lf 16980353237) (lf 1098993765584617510) (lf 16980353237) (lf 16980353237)) (lf 3506477) (lf 7822203205952626606120))) (node (node (node (lf 1243039680132513813) (lf 17247289352) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 125358554284229) (lf 127550328307726) (lf 125358554284229) (lf 125358554284229)) (lf 138554573095116) (lf 3244411)) (node (node (lf 1026919682631073957) (lf 88521021112346) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436448841) (lf 90162503909396) (lf 5436448841) (lf 5436448841)) (lf 66528440393833) (lf 900812289283219496)) (node (node (lf 11879686313) (lf 738667307118723080) (lf 11879686313) (lf 11879686313)) (node (lf 8120901705) (lf 1125984577425555482) (lf 8120901705) (lf 8120901705)) (lf 3449251) (lf 9371702673355143708688)) (node (node (lf 4094124077) (lf 1125976880843964428) (lf 4094124077) (lf 4094124077)) (node (lf 14967038111) (lf 9224416979728653418564) (lf 14967038111) (lf 14967038111)) (lf 3522881) (lf 9150666016837537234984))))) (node (node (node (node (node (lf 141841429446666) (lf 9150404811357684154414) (lf 141841429446666) (lf 141841429446666)) (node (lf 8389107765) (lf 882782497342128140) (lf 8389107765) (lf 8389107765)) (node (lf 106390194915959185433296928) (lf 9003056054142271029322) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293509)) (node (node (lf 1252030385236410391) (lf 141303619682312) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 15503909065) (lf 111055640641550) (lf 15503909065) (lf 15503909065)) (lf 8523751531) (lf 3473789)) (node (node (lf 1324083581899038754) (lf 945844442769276954) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 16174948559) (lf 115454224154644) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812360920) (lf 1144006672785104936)) (node (node (lf 16174686353) (lf 1098955282677071880) (lf 16174686353) (lf 16174686353)) (node (lf 14564384921) (lf 9076680874462378754074) (lf 14564384921) (lf 14564384921)) (lf 3293449) (lf 8043708236831480463376))) (node (node (node (lf 42334217674763) (lf 9371909855430677545006) (lf 42334217674763) (lf 42334217674763)) (node (lf 4228243487) (lf 9002704739286475030540) (lf 4228243487) (lf 4228243487)) (lf 876579) (lf 3424599)) (node (node (lf 10404368998033204142090) (lf 1157560353560641548) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15638012101) (lf 945846087204503566) (lf 15638012101) (lf 15638012101)) (lf 16846332147) (lf 981863889644052496)) (node (node (lf 1044936280432255140) (lf 1125990077601628196) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1089990970954121427) (lf 738675003700232214) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 139105067032763) (lf 1144009971319816227)) (node (node (lf 16443220149) (lf 84664140333064) (lf 16443220149) (lf 16443220149)) (node (lf 138003542139083) (lf 9224480007033692536858) (lf 138003542139083) (lf 138003542139083)) (lf 3326231) (lf 9150539907251877609496))) (node (node (node (lf 112161730035853) (lf 9372080996614564446262) (lf 112161730035853) (lf 112161730035853)) (node (lf 1564849) (lf 7453367388276404027404) (lf 1564849) (lf 1564849)) (lf 16577798375) (lf 3342691)) (node (node (lf 8117414157133615939724) (lf 141300398063630) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14631403723) (lf 1107993268392067086) (lf 14631403723) (lf 14631403723)) (lf 1675407238955171892) (lf 711654507528044572)) (node (node (lf 12684992653) (lf 1157552660737228868) (lf 12684992653) (lf 12684992653)) (node (lf 134704470319301) (lf 909834881834975254) (lf 134704470319301) (lf 134704470319301)) (lf 1153061709118619870) (lf 981896874993221667)) (node (node (lf 8120639541) (lf 1125984577425457160) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 9224416962136467374116) (lf 6241869901) (lf 6241869901)) (lf 3162407) (lf 7895963155152276619294))) (node (node (node (lf 96767761850508) (lf 9372063014101892137072) (lf 96767761850508) (lf 96767761850508)) (node (lf 680003) (lf 9224416948942327840780) (lf 680003) (lf 680003)) (lf 8855486620552901755048) (lf 3228023)) (node (node (lf 1319065) (lf 141303619682324) (lf 1319065) (lf 1319065)) (node (lf 8117504253868195217548) (lf 127550328324116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1684415537855774774) (lf 954849988058832926)) (node (node (lf 7583703087) (lf 1157560358258262098) (lf 7583703087) (lf 7583703087)) (node (lf 135804250415315) (lf 7748371185964799000602) (lf 135804250415315) (lf 135804250415315)) (lf 3195139) (lf 1144034160575987747)) (node (node (lf 1548475) (lf 1126027458379579400) (lf 1548475) (lf 1548475)) (node (lf 1826911) (lf 7748542345840383574084) (lf 1826911) (lf 1826911)) (lf 3391797) (lf 7822239234749645635624)))) (node (node (node (node (lf 40134926082057) (lf 8855337970971087274030) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107381) (lf 1125976880844013580) (lf 12685107381) (lf 12685107381)) (node (lf 2105567) (lf 9224480033421971603530) (lf 2105567) (lf 2105567)) (lf 3244363)) (node (node (lf 31337759301641) (lf 88520081457164) (lf 31337759301641) (lf 31337759301641)) (node (lf 1761487) (lf 137447140933646) (lf 1761487) (lf 1761487)) (lf 8523751471) (lf 702640711203520528)) (node (node (lf 22542605918217) (lf 1107974029354909722) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432081) (lf 1107993268392067092) (lf 14027432081) (lf 14027432081)) (lf 2056315) (lf 981879282806915107)) (node (node (lf 16308986039) (lf 1476509704) (lf 16308986039) (lf 16308986039)) (node (lf 16711885001) (lf 9002920919765170602010) (lf 16711885001) (lf 16711885001)) (lf 3244301) (lf 6198817661073102192664))) (node (node (node (lf 9887652997286160605194) (lf 9372062977818008420398) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819325103) (lf 7231862344203410636812) (lf 12819325103) (lf 12819325103)) (lf 1990887) (lf 3318163)) (node (node (lf 120409073885339) (lf 10804707342) (lf 120409073885339) (lf 120409073885339)) (node (lf 1663051) (lf 1125990074983677966) (lf 1663051) (lf 1663051)) (lf 16577880275) (lf 1143993478645571600)) (node (node (lf 1425580) (lf 115459526115366) (lf 1425580) (lf 1425580)) (node (lf 133055538446547) (lf 1044919782924828694) (lf 133055538446547) (lf 133055538446547)) (lf 1144052860663316666) (lf 954863182198259747)) (node (node (lf 65424633159703) (lf 137447140917256) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066907) (lf 1098968476816818212) (lf 122610245066907) (lf 122610245066907)) (lf 3277083) (lf 6641584557038233780252))) (node (node (node (lf 43433863553039) (lf 9372062992111659581512) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548465) (lf 9076680866765797359628) (lf 1548465) (lf 1548465)) (lf 66528037642313) (lf 3342697)) (node (node (lf 86441664369572614550798358) (lf 141301337702414) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12249052440094493458500) (lf 1098989367538040846) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 9298276040563618513108) (lf 981870486713819164)) (node (node (lf 11879686309) (lf 1157560357318737988) (lf 11879686309) (lf 11879686309)) (node (lf 990910679573217476) (lf 945866977925742614) (lf 990910679573217476) (lf 990910679573217476)) (lf 1153061708849987774) (lf 981897974504865827)) (node (node (lf 12416639157) (lf 137447141064712) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 1107993268392067110) (lf 8389369933) (lf 8389369933)) (lf 3309863) (lf 8855220868584682405918))) (node (node (node (lf 29139004497941) (lf 10804641800) (lf 29139004497941) (lf 29139004497941)) (node (lf 1459212463588810818) (lf 1476558862) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1007723) (lf 3342711)) (node (node (lf 1351717) (lf 107762944606230) (lf 1351717) (lf 1351717)) (node (lf 5302214671) (lf 882790193923571732) (lf 5302214671) (lf 5302214671)) (lf 9372063017957968363734) (lf 1080950779504255006)) (node (node (lf 3288670225) (lf 1157560359734657128) (lf 3288670225) (lf 3288670225)) (node (lf 16577650899) (lf 9224110711864247484442) (lf 16577650899) (lf 16577650899)) (lf 3260675) (lf 1144050653250650147)) (node (node (lf 12819325083) (lf 76968364195852) (lf 12819325083) (lf 12819325083)) (node (lf 8523603999) (lf 9224281871739832057924) (lf 8523603999) (lf 8523603999)) (lf 3391803) (lf 9371846801737359360040)))) (node (node (node (node (lf 1006739467) (lf 8855364992568851546158) (lf 1006739467) (lf 1006739467)) (node (lf 12685058221) (lf 945832893064855564) (lf 12685058221) (lf 12685058221)) (node (lf 2105565) (lf 9224480056511715786868) (lf 2105565) (lf 2105565)) (lf 3359055)) (node (node (lf 118759605141657) (lf 1157515273583230988) (lf 118759605141657) (lf 118759605141657)) (node (lf 1646665) (lf 909811792090447886) (lf 1646665) (lf 1646665)) (lf 8523472943) (lf 783705503086960656)) (node (node (lf 57727112224777) (lf 141298250334244) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 1098989367538040852) (lf 1728595) (lf 1728595)) (lf 68727731871803) (lf 927837185984806947)) (node (node (lf 16241868980) (lf 107756703039496) (lf 16241868980) (lf 16241868980)) (node (lf 67626072694859) (lf 9002956948562189631514) (lf 67626072694859) (lf 67626072694859)) (lf 3490065) (lf 6715371531134182948888))) (node (node (node (lf 95118293082253) (lf 7822338320538517733428) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819292319) (lf 9076536751577721241612) (lf 12819292319) (lf 12819292319)) (lf 15638241477) (lf 3473761)) (node (node (lf 981886983952629915) (lf 90162369667086) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 58829979607051) (lf 127550328455182) (lf 58829979607051) (lf 58829979607051)) (lf 1990867) (lf 783709902542848024)) (node (node (lf 11068316686594672459788) (lf 141303619682342) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 64327135158341) (lf 909817289648668694) (lf 64327135158341) (lf 64327135158341)) (lf 14020102025499227422780) (lf 981886979388424227)) (node (node (lf 16577454263) (lf 738675003700232200) (lf 16577454263) (lf 16577454263)) (node (lf 138003407855771) (lf 7748515306650433257508) (lf 138003407855771) (lf 138003407855771)) (lf 3440927) (lf 9371765730346996776988))) (node (node (node (lf 9961593097067841052682) (lf 9150666037728258162766) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1515681) (lf 9002920912068589207564) (lf 1515681) (lf 1515681)) (lf 1621361844068098088) (lf 3441009)) (node (node (lf 999903581619609754) (lf 141303753916430) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 13758980293) (lf 1098993765584617486) (lf 13758980293) (lf 13758980293)) (lf 2023543) (lf 783713199668355102)) (node (node (lf 3288719399) (lf 1157540566511796298) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269854716100) (lf 1126010965704917014) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1056889) (lf 1144027563506122819)) (node (node (lf 12416622761) (lf 1126007667169984520) (lf 12416622761) (lf 12416622761)) (node (lf 16980353243) (lf 1098989367538040870) (lf 16980353243) (lf 16980353243)) (lf 3375405) (lf 9372080983420424912926))) (node (node (node (lf 1243022086335823893) (lf 88521021014024) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1026937276964864197) (lf 107756703088654) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16174915757) (lf 3187075)) (node (node (lf 1315079681447600162) (lf 141302814277654) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 122059751022794) (lf 1098962979258581012) (lf 122059751022794) (lf 122059751022794)) (lf 9372063017957162926262) (lf 1144001175226703902)) (node (node (lf 11879702697) (lf 76966753566728) (lf 11879702697) (lf 11879702697)) (node (lf 5973401685) (lf 1044919782924927002) (lf 5973401685) (lf 5973401685)) (lf 3326211) (lf 8043492064049366286352)) (node (node (lf 16845856923) (lf 1044912086343335948) (lf 16845856923) (lf 16845856923)) (node (lf 14967070879) (lf 9224317900536851087428) (lf 14967070879) (lf 14967070879)) (lf 3440961) (lf 9150548923247225389096)))) (node (node (node (node (lf 5033287691) (lf 9150539919346505515054) (lf 5033287691) (lf 5033287691)) (node (lf 16980091037) (lf 6051225687487578062860) (lf 16980091037) (lf 16980091037)) (lf 1777825) (lf 3277139)) (node (node (lf 32437673631771) (lf 909815644810723340) (lf 32437673631771) (lf 32437673631771)) (node (lf 57729259970569) (lf 1125984577425457166) (lf 57729259970569) (lf 57729259970569)) (lf 13577380161131920359472) (lf 927820693310300176)) (node (node (lf 1044936280432255140) (lf 1044925284308811812) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1522266157846519874) (lf 1099005860212703252) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 13946306040904549089338) (lf 1080959575597105187)) (node (node (lf 11363716799950966136852) (lf 134148203331592) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 104576584825608357357895706) (lf 9076843004048964386842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326229) (lf 9150395792063801491480))) (node (node (node (lf 94568470151309) (lf 9371846809433940754486) (lf 94568470151309) (lf 94568470151309)) (node (lf 17114325151) (lf 945832893064986636) (lf 17114325151) (lf 17114325151)) (lf 1876133) (lf 3195235)) (node (node (lf 85837127663781805736280084) (lf 10804838414) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385788735498) (lf 909834881834975246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 66528305913909) (lf 1080947480969371672)) (node (node (lf 1450157) (lf 909834887673495620) (lf 1450157) (lf 1450157)) (node (lf 102762089264516544363790356) (lf 111055640772630) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445872513900345000124) (lf 981894675969933347)) (node (node (lf 3825655849) (lf 945840589646282760) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675162) (lf 9076707901557701165092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227941) (lf 9298275991627431346204))) (node (node (node (lf 9346855575561) (lf 9372081009808703979598) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105505) (lf 9002956940865608237068) (lf 2105505) (lf 2105505)) (lf 136904835899593) (lf 3309941)) (node (node (lf 270361) (lf 10804838420) (lf 270361) (lf 270361)) (node (lf 14027432133) (lf 1126027458379579406) (lf 14027432133) (lf 14027432133)) (lf 69826975031351) (lf 918821190502998046)) (node (node (lf 1450033) (lf 1126010968322555978) (lf 1450033) (lf 1450033)) (node (lf 65427317907479) (lf 1126034055449444374) (lf 65427317907479) (lf 65427317907479)) (lf 2105593) (lf 1144031961552699427)) (node (node (lf 16711622825) (lf 1107996566926999560) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 1126015363751493670) (lf 14832803997) (lf 14832803997)) (lf 3359023) (lf 8855220874082240544808))) (node (node (node (lf 30238650343447) (lf 141300398063624) (lf 30238650343447) (lf 30238650343447)) (node (lf 125358554316997) (lf 134148203380750) (lf 125358554316997) (lf 125358554316997)) (lf 138554573095084) (lf 3277179)) (node (node (lf 125355869667493) (lf 882794047985975322) (lf 125355869667493) (lf 125355869667493)) (node (lf 7583965257) (lf 909817289648668692) (lf 7583965257) (lf 7583965257)) (lf 113643749955258445950812216) (lf 927833887450095656)) (node (node (lf 11879686289) (lf 76968364179464) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 7453367395972985421850) (lf 8120901657) (lf 8120901657)) (lf 3547567) (lf 8043564121643404345360)) (node (node (lf 4094124061) (lf 76967290503180) (lf 4094124061) (lf 4094124061)) (node (lf 17114587343) (lf 9224471022924181962820) (lf 17114587343) (lf 17114587343)) (lf 3547567) (lf 9372026945722454507560))))) (node (node (node (node (node (lf 22541666230281) (lf 9371765740242601426990) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009373) (lf 945832893064839180) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 9076843030437243453514) (lf 1827037) (lf 1827037)) (lf 3342661)) (node (node (lf 1252047979033067543) (lf 88520081391628) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1761481) (lf 127550328324110) (lf 1761481) (lf 1761481)) (lf 7584178255) (lf 3359103)) (node (node (lf 1324087979945549858) (lf 1157540563290570778) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14027448465) (lf 134148203528212) (lf 14027448465) (lf 14027448465)) (lf 9445854497302812229816) (lf 819749694678155308)) (node (node (lf 12550856885) (lf 1107962482066030600) (lf 12550856885) (lf 12550856885)) (node (lf 14564368585) (lf 9224254827052323602458) (lf 14564368585) (lf 14564368585)) (lf 3326217) (lf 9372026932528314974224))) (node (node (node (lf 24740957921293) (lf 8855419035764380090414) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341871) (lf 9076491715581447454732) (lf 8523341871) (lf 8523341871)) (lf 194620672196642) (lf 3473751)) (node (node (lf 10404369013426366930954) (lf 1125988426924900364) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15638077641) (lf 1044925280483049486) (lf 15638077641) (lf 15638077641)) (lf 16443662547) (lf 1080943082922860560)) (node (node (lf 12550791341) (lf 1157562554194542628) (lf 12550791341) (lf 12550791341)) (node (lf 119861130461395) (lf 882790193923571734) (lf 119861130461395) (lf 119861130461395)) (lf 140204578660539) (lf 1144009971319988270)) (node (node (lf 16443154597) (lf 111055640625160) (lf 16443154597) (lf 16443154597)) (node (lf 121510733373595) (lf 882795691481808932) (lf 121510733373595) (lf 121510733373595)) (lf 3424537) (lf 9298113859841822457880))) (node (node (node (lf 17043571204107) (lf 8855392028460266979400) (lf 17043571204107) (lf 17043571204107)) (node (lf 1564833) (lf 7748515293456293724172) (lf 1564833) (lf 1564833)) (lf 1908967) (lf 3178857)) (node (node (lf 990895282853224588) (lf 111061479538702) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14631420107) (lf 1126007667169984526) (lf 14631420107) (lf 14631420107)) (lf 136905641205973) (lf 810733699330375708)) (node (node (lf 1548461) (lf 1098986072023400516) (lf 1548461) (lf 1548461)) (node (lf 134704738771141) (lf 945863679390810134) (lf 134704738771141) (lf 134704738771141)) (lf 1153061709118619838) (lf 1144026463994478659)) (node (node (lf 3825541145) (lf 909817289648668680) (lf 3825541145) (lf 3825541145)) (node (lf 6241820749) (lf 909834881834975270) (lf 6241820749) (lf 6241820749)) (lf 3211559) (lf 8855193846986918133790))) (node (node (node (lf 114359947894924) (lf 76968028635144) (lf 114359947894924) (lf 114359947894924)) (node (lf 1613893) (lf 9076897039547911536652) (lf 1613893) (lf 1613893)) (lf 9150634525732254580904) (lf 3252619)) (node (node (lf 1319057) (lf 88521021014038) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 137447140933652) (lf 1695823) (lf 1695823)) (lf 136905775308983) (lf 963857187447791646)) (node (node (lf 3288703017) (lf 1126015366369067090) (lf 3288703017) (lf 3288703017)) (node (lf 16577667287) (lf 8560027925209495666714) (lf 16577667287) (lf 16577667287)) (lf 3219847) (lf 1117024657037197379)) (node (node (lf 12685107355) (lf 1126034055449444360) (lf 12685107355) (lf 12685107355)) (node (lf 8523604055) (lf 8560199085085080240196) (lf 8523604055) (lf 8523604055)) (lf 3359031) (lf 7896026211044618059816)))) (node (node (node (node (lf 1188972293469110281) (lf 9150485876150976970798) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12685107373) (lf 738667307118805004) (lf 12685107373) (lf 12685107373)) (node (lf 1826977) (lf 9003056058540317540434) (lf 1826977) (lf 1826977)) (lf 3293515)) (node (node (lf 84628054252200188107210772) (lf 725164211797442572) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1892559) (lf 738675003700232206) (lf 1892559) (lf 1892559)) (lf 7583948847) (lf 711647908310794256)) (node (node (lf 57727112241189) (lf 1157560354500165658) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948553) (lf 1126007667169984532) (lf 16174948553) (lf 16174948553)) (lf 69827377979499) (lf 819750794189783086)) (node (node (lf 12483739828) (lf 84664140283912) (lf 12483739828) (lf 12483739828)) (node (lf 14564270233) (lf 9076707896060143026202) (lf 14564270233) (lf 14564270233)) (lf 3211535) (lf 8043492068447412797464))) (node (node (node (lf 9887797112474236461066) (lf 9372080992216517935150) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12819325087) (lf 7748371178268217606156) (lf 12819325087) (lf 12819325087)) (lf 16242229476) (lf 3375457)) (node (node (lf 120409073901723) (lf 17247158286) (lf 120409073901723) (lf 120409073901723)) (node (lf 58829979623499) (lf 107756703236110) (lf 58829979623499) (lf 58829979623499)) (lf 2023667) (lf 702645107102547992)) (node (node (lf 1523884) (lf 141301337702438) (lf 1523884) (lf 1523884)) (node (lf 1744981) (lf 1125984577425457174) (lf 1744981) (lf 1744981)) (lf 1135045111048782010) (lf 981884780365135907)) (node (node (lf 11437260579666835849238) (lf 84664140349448) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 122610245001371) (lf 1107975676205776932) (lf 122610245001371) (lf 122610245001371)) (lf 3293467) (lf 7822230220953321111580))) (node (node (node (lf 25840603750411) (lf 9372081006510169096264) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548449) (lf 9224254819355742208012) (lf 1548449) (lf 1548449)) (lf 66528037642281) (lf 3244399)) (node (node (lf 86441664369572614550765582) (lf 127554154201102) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912724082885) (lf 1107996566926999566) (lf 114912724082885) (lf 114912724082885)) (lf 9298276040563618513076) (lf 1144000075715338268)) (node (node (lf 103915460010125) (lf 1126007669787672644) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269854716114) (lf 1044946171204288534) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2105473) (lf 1080977167783411747)) (node (node (lf 12416639145) (lf 909834881834975240) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 1126007667169984550) (lf 8389369885) (lf 8389369885)) (lf 3326247) (lf 7822230222052832739358))) (node (node (node (lf 46731190542357) (lf 17247092744) (lf 46731190542357) (lf 46731190542357)) (node (lf 1459212463857246274) (lf 84664140333070) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 876619) (lf 3408249)) (node (node (lf 10773132750418941878306) (lf 111061479538710) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12322848423588720623630) (lf 909811792090447892) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 9372063017957968363702) (lf 1116979577060089886)) (node (node (lf 7583703081) (lf 1157562558757945448) (lf 7583703081) (lf 7583703081)) (node (lf 16577716439) (lf 882790193923670042) (lf 16577716439) (lf 16577716439)) (lf 3285391) (lf 1144050653250650179)) (node (node (lf 16845889723) (lf 882782497342078988) (lf 16845889723) (lf 16845889723)) (node (lf 14967070935) (lf 8560235113882099269700) (lf 14967070935) (lf 14967070935)) (lf 3350935) (lf 9371873823335123632168)))) (node (node (node (node (lf 1812045835) (lf 9150512897748741242926) (lf 1812045835) (lf 1812045835)) (node (lf 16980091061) (lf 1044912086343401484) (lf 16980091061) (lf 16980091061)) (lf 1810593) (lf 3162451)) (node (node (lf 118759605141657) (lf 88520081588236) (lf 118759605141657) (lf 118759605141657)) (node (lf 57729796874309) (lf 945840589646282766) (lf 57729796874309) (lf 57729796874309)) (lf 1648379043382935598) (lf 783705504496336912)) (node (node (lf 89462576903014139050622984) (lf 882795697723179044) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12470404365078758056002) (lf 1107996566926999572) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 69827243630683) (lf 927837185984978990)) (node (node (lf 16241868982) (lf 111055640576008) (lf 16241868982) (lf 16241868982)) (node (lf 50033349713947) (lf 9076743924857162055706) (lf 50033349713947) (lf 50033349713947)) (lf 3178773) (lf 7822176175558769311768))) (node (node (node (lf 112710479126669) (lf 9150539922645040398388) (lf 112710479126669) (lf 112710479126669)) (node (lf 17114325175) (lf 9224110704167666089996) (lf 17114325175) (lf 17114325175)) (lf 15638241445) (lf 3514795)) (node (node (lf 119859250954395) (lf 90170758299662) (lf 119859250954395) (lf 119859250954395)) (node (lf 99740291233317385855918146) (lf 134148203528206) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 2007157) (lf 927825091357073432)) (node (node (lf 1351112876781576204) (lf 141303753916454) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 46734814781461) (lf 1044925280483049494) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025498824769596) (lf 1144016568389754938)) (node (node (lf 135252682408119) (lf 84664945688584) (lf 135252682408119) (lf 135252682408119)) (node (lf 138003407790235) (lf 9224254832549881741348) (lf 138003407790235) (lf 138003407790235)) (lf 3490079) (lf 7822338307344378200092))) (node (node (node (lf 9961593105863934074890) (lf 9298239990318203011150) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 2105529) (lf 9076707888363561631756) (lf 2105529) (lf 2105529)) (lf 1621357445551554600) (lf 3482023)) (node (node (lf 122058542678175) (lf 137449758998542) (lf 122058542678175) (lf 122058542678175)) (node (lf 112713566560397) (lf 1126015363751493646) (lf 112713566560397) (lf 112713566560397)) (lf 69827109511255) (lf 783713201077731358)) (node (node (lf 3154436111) (lf 1157552661139882058) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 1126015363751493654) (lf 1761367) (lf 1761367)) (lf 1056881) (lf 1135023662652096547)) (node (node (lf 12416622745) (lf 945866977925742600) (lf 12416622745) (lf 12416622745)) (node (lf 14832853149) (lf 1107996566926999590) (lf 14832853149) (lf 14832853149)) (lf 3391789) (lf 7379481348182792060968))) (node (node (node (lf 1243039678521868309) (lf 90170758299656) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 116561924391109) (lf 111055640625166) (lf 116561924391109) (lf 116561924391109)) (lf 15369609389) (lf 3195259)) (node (node (lf 99517413531813) (lf 134151224066070) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465229) (lf 1107970178647539732) (lf 5436465229) (lf 5436465229)) (lf 9372058511608756486326) (lf 1144001175226966046)) (node (node (lf 11879702673) (lf 76967156219912) (lf 11879702673) (lf 11879702673)) (node (lf 5973401673) (lf 1098962979258679322) (lf 5973401673) (lf 5973401673)) (lf 3350935) (lf 7379454313390888255504)) (node (node (lf 16845856923) (lf 1098955282677088268) (lf 16845856923) (lf 16845856923)) (node (lf 14967038159) (lf 9003056050843736145988) (lf 14967038159) (lf 14967038159)) (lf 3473729) (lf 9150566937645734903848)))) (node (node (node (node (lf 5033385995) (lf 9298113871936450363438) (lf 5033385995) (lf 5033385995)) (node (lf 4228341815) (lf 7231817308207136849932) (lf 4228341815) (lf 4228341815)) (lf 2105553) (lf 3293523)) (node (node (lf 50029725442059) (lf 945844441829752844) (lf 50029725442059) (lf 50029725442059)) (node (lf 12101532535098593321028) (lf 90162503909390) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 16175145137) (lf 927820693310562320)) (node (node (lf 127555161366692) (lf 1157552658589745188) (lf 127555161366692) (lf 127555161366692)) (node (lf 120410953392339) (lf 1126027458379579412) (lf 120410953392339) (lf 120410953392339)) (lf 140204713140411) (lf 1080959575597277230)) (node (node (lf 12416622757) (lf 135247849177096) (lf 12416622757) (lf 12416622757)) (node (lf 121510733439179) (lf 9224416956638909235226) (lf 121510733439179) (lf 121510733439179)) (lf 3211543) (lf 9297969744653746339864))) (node (node (node (lf 112160656195725) (lf 9371900852629469298742) (lf 112160656195725) (lf 112160656195725)) (node (lf 96718788214909369626001440) (lf 1098955282677284876) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16443547845) (lf 3228003)) (node (node (lf 121506572230797) (lf 8657354766) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410416455883) (lf 945863679390810126) (lf 120410416455883) (lf 120410416455883)) (lf 68727329169461) (lf 1116976278525206552)) (node (node (lf 12684992677) (lf 945863679390810145) (lf 12684992677) (lf 12684992677)) (node (lf 119311307530437) (lf 134148203528214) (lf 119311307530437) (lf 119311307530437)) (lf 2089087) (lf 1080973869248479299)) (node (node (lf 3825655833) (lf 1044919782924828680) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029609626) (lf 9224281854147646013476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260709) (lf 6420223629252828135454))) (node (node (node (lf 26939175854093) (lf 9150666041026793046100) (lf 26939175854093) (lf 26939175854093)) (node (lf 9445588753034933305504) (lf 9076743917160580661260) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 132506789159081) (lf 3342709)) (node (node (lf 270353) (lf 107762944606228) (lf 270353) (lf 270353)) (node (lf 14027432077) (lf 1108019656671526926) (lf 14027432077) (lf 14027432077)) (lf 1684415537923154006) (lf 927828389891694622)) (node (node (lf 3288719405) (lf 1157562556744679498) (lf 3288719405) (lf 3288719405)) (node (lf 12617996333166656897046) (lf 738675003834531866) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 2105585) (lf 1080983764853276707)) (node (node (lf 16711622809) (lf 1126010965704917000) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 1099005860212703270) (lf 16980353229) (lf 16980353229)) (lf 3440943) (lf 9150368779262130241576))) (node (node (node (lf 47830836387863) (lf 115459526115336) (lf 47830836387863) (lf 47830836387863)) (node (lf 14430101705) (lf 135247849226254) (lf 14430101705) (lf 14430101705)) (lf 131956697825452) (lf 3309947)) (node (node (lf 125356406538405) (lf 909811792090505242) (lf 125356406538405) (lf 125356406538405)) (node (lf 7583965201) (lf 1125990074983677972) (lf 7583965201) (lf 7583965201)) (lf 113643749955257345633878072) (lf 981877083783626787)) (node (node (lf 16174686381) (lf 882782497342062600) (lf 16174686381) (lf 16174686381)) (node (lf 14564384981) (lf 7748515301152875118618) (lf 14564384981) (lf 14564384981)) (lf 3178761) (lf 8855220860888101011472)) (node (node (lf 8389107771) (lf 693631310173995020) (lf 8389107771) (lf 8389107771)) (node (lf 14966972575) (lf 8560235117180634153034) (lf 14966972575) (lf 14966972575)) (lf 3178821) (lf 9372062974519473537064))))))
set_option maxRecDepth 524288 in
private def p19461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c04a87a90abe15642ae840d04ba096c12b824901ae048c08d87d3088e10dc2d9846110c20a0c03f8859009622ba1bdc5590abe1e1c04a87a90ffa0dec003855f0ab2103412e82490506216443780d700961f4a2d9c55f0ab2107c12e825b051a0a1c42c806b10961e1c004804b10dd159e34485e68a9f157c2ac854f089a159a2a7c55f0ab2153c425457b8c5e15e634485b28ae719e4331456788a61ff22b1c44101fd153e22787ec8a6f06dc0c9437b8abe15741bd855910ca1ea43fe884b08a6003444144ff8bca1a0c337449d92b20e544b8446b895210ba234c63b084d100e2138c3305710dee235842908d10de60f8819685fb195c30440ef8282010204cc5590aba210c2ad8845083610544858099087610c421c896b09720d5441f40998ab21574421855f0ab6106c20a847b01de02641bc837b107e20f4138834c82ab0e6c4aa409981de157c2ad847b08fa156420a825d04a20bf404c87b50076031a04cc90b0ab21574421855b108a153c20d825d04ae05540e5809885fb15642ae88430ab6211420d8415096e12e462e415584160f3c27f85370cde03de341868081df157c2ad847b08fa242c2ac855d10862104422854f082a097412880ef0fd607240b780f702aa13fc33786710af215ec3408655093a100c17f85370f06082c01c8c9e82ab15642ae88430836097412b837d013302643d040f78ab615642ae8843108a095c12884b7097620c462481a881df157c2ad847b059211f4099890b0ab21cc4399855d0216055425384cd099e10bc1978345033203dc0cb81e10ace1114077825b04ae094412489151246310417e892481df03bc2dc85c10ac615cc2e2860504de041c4944567923e25142b380ee8aef17042b7c62d0c0905562ac8ca70abe156c23e825704a2055465888308acf170c2bb826e85fb041c23685c70b96159c2b786770cd21474272839306ae0cb20aac5590aba210c41e837b0abe210417e855b121621142a7825b049212ec0e284ff0ce224d42bd8655093a05540ad8806994f329c22d8ca9896a10ba653c5590abe156c23e8ca912161574421884512d612ec65388309953129c217845b1951242e2ac855d1086157c420855b0896113c3f5890b195610e42538ca908f932ae48585590abe21042ae8843089e1fac225825704a212d40c98ca7087a06a2653c55f0ab6096c12b8ca708f9242e2ac855f10821574421844d107a156c6558caf08fa11ec65682e304e2156c2ac88450aba210c41f84b9121532b62ac855f10821574421844f0fd6095c1288cad196303dc0d44caf995615642ae88430ab6211420d841508760d2c41f84b912c623944a44cad8ab21574421855b108a20c425d8963083610541a58949107e239619b88e4995715642af88410aba210c22787eb0896156c21c847d095232a62ae855b04b6095c2678ca781ee04724b0c96f12ae0e544b045ff884e17fc652c6750c75328e21e847c92171564128841504ba031c3da88a311ca02ec485841b012a1e84037883f069e07c4650c4b5032d025620d825d04ae025264fc0c70f6932760f8818e993712cc0fa81968c3b098c00e82b88adb001430e86510ad932660fa80b0992f00442e2857f8cea15fa64ac19b01e9324e0bd80f702353246124840d01a9030e07180c2991f038c1eb83f1084532361f88c8d07a20f4c13e45f38be608fa646c3030546108a27ac327065212c41df44f189e210b427a4639895e06522bec57d0c71175e34185d68d0b176432b86848d0f1a24343491997820e5c5df45ab8cce16aa48bc919122e097a44ac43504f5224e44a889304bd2496492892704bd322e218842e99130e1c18482710555318e07080e50f19167e631859e871f03941c78096990f039404b40d181c208bc068461b8c1a186a642c05919071724640c6670b2131fe0f9813098fb186c63dc6670cf531e6152829298ef050401e4c75895212bc5334c73895e10ba30ac6890c2931c662281048c7b18f42134c6f8b96168632885a090af157c2ad855910ba123442b4c6d883e097412d803900d131ae61a85c498d315a42d545778aee181a2e7c5770b9d319e06480a900b216a42c7c6790b1d31962b6800498c719e430c460d8cce1832630c26f18bf17fc2b185618ac2001262ec34f107d31662ad855918b210ac61f4c5b8aee170a62ccc5518af12cc2174c538876314a62ac55b0ab210b461f4c538abe156c621431b84ca0c6a628cc290c2d31262af855b189130860028c2101e9165e33a8596814f005c05d80a6989f050c07e410981d6042230fc62d0c3d313613284bf0c83109c18d86411897194430e4c49828611f2623c15b0261311621385c70cf218f2621c2d508f504260ab81089883156c2ac84b1187f07cc2954c3d821e041a61dc47b059215aa61cc0bb00f530de3208426986b19d42dc45898cea1622619cc1b0c1915a63338568986313744164c2b98560af2307c62d0c1d30be48d810f12ad1fee2af855d0ab21ffc3fd848d0fbd15ae15d860d0ad630b62b48004985730743064c298cea17fa613c55d0ab20db42764c1f983e171a612c4270c8615c62b985710009209e131855f0ab2209c414848b0579308e0028c218b7219d42b04c1f8ace15962b28004983b15ac31fc63f084d306e333863e983319e42e34c1781d6042218bc265062d) (ReplayFast.packedGroup 6 0xca241ec4b1065920c662f826a817f02cc07180bf084520be19c8318904f09f4197831a904b06b40444823821a03c240bc30104f116de0d68c16847f16dc11f468989661a0e21a842e8cf304343ba467589f6130a31bc637084d19ce2218100843b0f8c10e80c68ccf08d406b465b80ba00c232cc61f0b81195e02e8c2d0b1a00c2328c33506310bde11282f68c93110c13e464784ca00120fac4b303ea065231bc61f063118b60cc80f48bfb139418e853f072614c22f7c46f104d09be04c85d28417154c10540db84c209ba05ec0db0179150e2a8854284db0984136426b84c209aa27ec55509f903c607480f081e703a4079406381be018a047c0dd011d024606e80908a6b154c29a42b984c60ae215dc26305750ade13182b6857b098c15e45b18bfa16c22dbc6370b6d00162f780048b4b17bc2d2459d8bde16722c3c5ef0b0d16be31685ae8b4718b42d1459b8c5a166a2c2c62d0b09184e32b86128bb3195c2ec46258ce618922f5c6730bd517b634185ec8c571a2431546438ca2196a2d6c6510b59166632885988b1b199c2c646358cf219222c0c6790b0118ce33a86588c6319d432344278c86109a202c635080918be31984048bf318c420245f78c5e101211fc5f9047d15d62fb823e800b15d4002431984ca0c6218ec2650639033606c80cc820f03ac083410381d6040a082c0eb0209033e06c80ce8f5315643d444cb8ab6132a3d5c0e70f55018606f8060902b03a464a480f83aa324a3c4c77d10ad019e073806680cb039c032406b81ce01aa034c0e700d1030607180c0818b038c06240d781c2035a250c55f0941024e07280928a171574285454d8ab21532284c55d0a11141e2ae85068a0b157428240d381c2034a06ac0e101a9152e2ac854a8a9315642a445478ab2151a2a2c5590a8914f62ad853c8bf7039c3c445f5847e17d42e8c6730ba115f611f84050afa17ea2f8c5f1047d203611f85fd0bf520260758c3c8c9f109c60d864e8fff12c4645449988da12623fcc4b51915177634485dc8fab1f5409847ef83e204c23f6c0c70faf052409747d583e20ef23d0c1f702611dfe0ad812c8cf711b42a087fe8b2706ac0c94569990a305a148c62d0b25097607485688133026412d8257088e048a02cc01b00b1026612d824902b602620aac4fb09c502660aa82910abe15742ac825d025a02642238449126e25b40ab85b905021f5c176895b05861f7c6368c910efe1f5204cc1550cf61e8462080988f43135412b8249036d026622387a1050a16e404c896e8fbf0ecc16347dd8972208233dc44709aa0a4462a87dd126624ec33d85410502153a3eec157052119a6328866881eb03a407a467d8ca219f23ebc55f0aba1f6440b844f10291f5604a882d089e1f820aac25b088e095c3f681548cf715742ac877d02ae24cc49b893b0a82025442d844f0fdd055614782910492096c0ad81310892111c20a840d18aa07c41de82c70faa055c33d82ed12ae257c4ad854102aa1fe23eac933126e24bc495893b072a15043fc45b98aba16e233dc40d082a0ef42af855d102a205c40987d902aa113c4b745b98faa1f743ef844d0fad15a607a8427194a16e2148c42d0ab6156461f8569052223622b4c44911a90a4623682910726111c12d82490a8223040ad88d101d604b4098813303c21474337867b1176199c08785bd01e10a46216856905220cb204cc5410132153c49981ad11e915a62248809088e15742ac8569058e0a0446c88d111aa2334459854107320254431844d109115a646c8449101205542b48937121e25944ad80eb003e099423684290abe156c61d480984b609240f88c468ad315040aa8559083e103417a88c90ad2214a0aac80902aa241a404c399072a240a3fcc55d0ab20254431844f0ff1201e333864e900b306430048038a8214723ffc51d183a19ea322c64508da109a3eac55f0aba1f523f6c66f02391f3642d8817091a21522a7c55d0ab202542a787cd08a221323eec44f08a2203a3eac82b0fba114c40647d3988a041a3e6c55d0ab2153c3ff44998a8212623d0c55d0ab21e843e684d909ae200a3e6c5590aba1e8404c84db10491f2e32284268f6b10a413c45158ab2025c414851510111dfe245877f00961f323bec495091e02523bac0eb18e116462c8877500a21df22c8c04b009a1f2a2b4c55904b6092445988d9073611240ad88d50a820254247882880b3032402c80050ad216423d5c17d00d11ea61f9854c8f43201461888228f130c4c0c2806a8f0f0c241e984228997132c1ed853c818f038c063420b841614d23c1c43b04f11cce1c083f70606108a2bdc2530486056a17bc0d905ee0144202857b019d1a060028c69014519de21d827a86f7157c2ae8447054a0dea338c8d311a213ec46a466f887a3122331c4b50892309a0b8c2d7007d025e2ad85590cc6213c12e841f0836103412d8257049201ac3c4809701ae1eac3ea800910de01240b84663850615642ad866310b9165631b85948cc7156c2ac809504b60924247817182b620ba030c17105fe018232ac4470c7710e42354609894610cc302c445085d118e2af855d088e118a2f3c4a3085d179621f842e8ba710e421745c7888609ea2e1c90909f6243a2d9c6570ba5169e33985a686f710d42304095812a107c12e825b00d502561bd85590abe)) (q (ReplayFast.packedGroup 6 0x2bc06a481b84c630aa40cc1a70321139e27388548a930e0c284431f86fe0c7c1b844eb87f208dc27585488fc70b5416143918722077c643426f8226116413781068f5b1e4c3f1806f0f5920461d882c490170b8c13c4801825a08b4097417d87a60f641954045808a00fc0be806a812b025446040bf812a02fa1d5c09507551e1e04a87868e67025439947fb812a32323f8c095191d108e04a842284bf025412f47e1894205e43eec13d02591f6e17382c28f670e4c163479f90721e7c03787b28fb300542b847d5898a0c6c30f865c8fa7196418d457784da15dc07947cd84c230923c4c133025917fe2ff80da8efb0ac4612476d83ee04ba2ffc0e90bfd19c607587d28cdf044c082466384c61902327c7c10fce01fc3ca46459846208a316c64f0931182e2b7826c8bdf054c09645c3832a04cc31645b981d63114084455f872615760f880b88ab7006c633455987660b122a7c2d705851456197826c8a23050407e44df896210ba24ec10f0209118e0cd80f2882b10ec639440d821e03c41a5cc6b020909be2e7864c84b7098c2b542578332064a128c0e90939092627d84de823b15dc07a4095823a0252092c13301e1047612d824902b502661ab8650812b0474629809501321054206825b04ae0944124866f085e04b4137843108ee0b1409289171242247c1a589230cc631fc3ea434b84c20e4c09881e10aba156427d8c7f124e15043b6867a824b047404a8099085e04b423b82c504ba09bc62980e9024a234c4a488a304c200541a5441f8cfa14721a5c34b076225c420dc46d18490d2e0988415081a07cc3ea412584b6097420f811d012a02642178069086219bc629841b082a10341a588c5024a226a1bdc157020904964a2855f083e106c12d8257024a0aac43e854f0b72045402e848d0ef10d2e074825b023a025404c842f025a11dc1628133086209bc337825704c20d2c33183b3024a21ec07887fb0b8219c42e1801b0ae10d2e130811d012a0264217812d026610c41378c53083610541a5887b01e2118c19a837a88c7096c3378257023604740968c5308c61f6a1bdcc5b01d231fc3228968823b047412ec1490259047608e877d0cde025404c842f087210ec2af855b083e106c20a840d05ca120409982f506f61e243f7825d02ae316446c88c9118a22cc44483bf07360b2c428425d925224ac48a893504c211bc25d825c823b025404c842f087610c4337841f081a0bd408e449d8bfe09b208ec25b04ae047420f841b055616e44ab89331106234448f810d05da1f62230c43d085d0dee415855f0aba15643e64097872a0c7204ac09508c2107c20d8415081a025c49481571189025e04b842b0ab6157c23d855d0ab2105420682d506f612bc25984b50772144424e8937126624ac49d892f09f615041ca88628a2311bc236895e893b0dec04a80eb0856156c2af847b05c60b543be82c904b6095c12882490a22098c24e84270c1e0ae415b8019072a2282288c0eb0abe156c215847d02662554132814308d230bc487891a893b098c215855b0abe11ec17180950efa0b2407584270c1e0ae400c801f11521e8444840978952025a201c0eb0c7d025e215855b0abe11ec230894905aa256404a877d059211bc17188a300320ae4305858908fa04cc442803100ba234a04ac4610856156c2af847b0aba156420d84150806025c41684b3093a198c25185110ab2105420682d506f60ee4414896106f615742ac882d012a096c12b8514893b15742ac8403105a0254230825b04ae12744a6837b0a2a25b224ec4b308061184215855b0abe11ec2f782d506f6127228ac44f02461f8224ec559082a103425484b5077220a428a849d12c514562ae8559105a025c25d84fb100225bc0c585148bdf15742ac882d012e106c20a84a9096a14464a4834b0fb9100e25984610856156c2af847b059212bc25484b512ca09942888951127625cc4b882d506f60b8c075895f12de22a423784fb003220ac2014511895e12d44b2826508c210ac2ad855f08f61054206846d0a82253449b82d505c603ac4ad83b9114a0e5400c84270c1e17ba230c4b50952099c2af855b085611f423d80990aba156420f841b082a10341a584b311c6118c40d881d103e204441082f5057e0a0c40c846110161444226896e88c7107c20d825b04ae050c08d846305561fc4499815711a11fc62af855d0a9e123442f87f108a6211a471c4a911c623944b148e3866a0cec47148118abe1564410881b0916204232dc0150cb5195e00a865692cb25942a08968933b03c44b5c5bb1832041a492c14905c9243e61a80f090571df42af855d0ab220ac245882c92170b6c161487b9216220c087887a9217043408a893288c710c4231490983a61422483c3d1077d241611c80d491eb0e1c1bf8292918b230c4628422876b12c41da832a88ab13ec22a48f391ea23cc12f490386b60c6246ac1ad020d23361da883c918308540b9825e9143228444f825e9177241c482825e915f0cd4583486f8cd2172a432c1ab020d20961ad882490c30754091485d834e064a42dc3930635216618687aa90af14bc29582370f5121560e9850690a706ac270484f82a6305a426c113020d212e21a82a504f121264ce881513150eae1d083ab0845211658088151795210e0d68808908330d4411483f868a) (ReplayFast.packedGroup 6 0x64c08688648cc703ac1308aa5154611bc158c4270f9615bc33180db0562191a53cc261186e109c3e586430ade316c1368a79098603cc2298ad2998f04340834cc58862242c178862505b61f5c0a4825d0fc220040ad8481126609346204cc384ba30646494cc182e6056a569c43115a529e60cd8a78997311b465c8aac997f2a7c65f8c95956211bc07482610862325455a4cbf956632ec6294cbd87a20f641624cbb88da2aec65cc7d7029209740f78933196f05e40ad4cb5821e31aa659c5cf020e32c6086810f13353256213856f192932be00f8004995b07cc3eb4c6b835a041c4378154847f31ac11f8ad498d70cd46354cab95be0cec53f4ca783e63152652c12d02a6041264fc1f3032932660868823020a17be09985ee98a703a4629417d876220440be82c68efb31c455b45ff81d209842ff877d0c81325662889928ad70e5c00f856a8adb184415d435383e206521a8c35308220d42159c0f3097a1162157c2af056615b2649c153093932461ca84710c81323e27c84f2991b0cec5384c71867629ca636c3930ade21441624c6b867629e2634c2c3058e0b241c9884698cf18842654c5d87621892629c6410bfe306e1c982c9058908fe19a833714f9037606e823e8c6f099431b483184c220c2209c4490825071e06f81c692d310f46294945896a25a2462c22d118920fe07485709033129c41f469d85aa2512090c4b50659047e0908253023d149e0a1869c863f0fbc18f43cf89522062105c3cf0415086611885268077086401d44018712306a11ec23d0801139e1c184e6901710ec4054c59888609e262ac4b50329314e0a1810098a30a741364c49860e01a21e1ca7b154e118c56c43c18786101c1e04c4786721902622c4a909a131061ea853c8a47084c291853c8a4f149c1f9854a88b7095412c845b024530fe12a8259024530f62558c8a9877050c0954c339872165c2b04813848e096462347d1889231ca3c2c0e701c21f443c28049102530c6256836d0659189616d82c486c318bc3128360847f01f40df823f019d131e263850a985f07340db43d787ae030a615c1a9032115b62b6831a83cf079c0ca4c2784ca09844e84c2384ca09845f74c1d8b560292460c3d7018900ee01d88c098370764264850a92e7006c0024349868e0d24211497185aa0b124b2c46f003a25924b7c4a30ba525b61628301058d14be25285390a5d25a629e8213034606524b2c26305da30aa4b1c1f1025d207e0ca81cd032d05f618084b102fa12c441e881f0655258619b831a92bf16642df45ff84c217fa4a2c7e307e20b12320c2650c8124de20b80e301c2103c49b8315128a0eec1dccc990771119622382a5086a11924abc85511f925164ab82bf128a256e07380e3007d25664ac80150036223a4acc887002e22c22b1c1a70ac5255e485894492ab056c63f494592aa005400d894492ab221c00b8855116125462228949895e322a49dc4ad191524de49b893b0036005c443493b926e24ec4a48015129b232c1d988b0926f24dc49d494984aa093c12c824711420ecc447493b9292231c00d893a9293252420784170fae21540f983be9293007c00c894590aa223a49dc855120124de073841705b602b249ac4a9032524ce16d84810a4a0b12497c33b0c9524ae13085708c970a7427d826d0c961162494c0b107ae031a200c40101ad221625a888501a2065a442c4b5046a221406a83f50659132e1cc831a882713dc27783670a15053e203841305e9052e0a5814f04bd085e10b84ca8c9715bc325492782e6097a491c3830a0916762ce860686230c4403548dd87c6030a077c2db01dd22ce22180fe8e3b08f420080d48e2b10f407d4511887a144234ec43d11651a5638e80490dd51a3e34a86df11ba1a3a34ac7150d2a014434e47158092237438a491b8282246a490c143087a11fa48fc9150a95179e22085e6923704b409788011189245e19a88468ed3050c097474f8ed2245c38e84950e9d245e246848b0e29245611d823102611da63a98769091e1c92355c7530dea012c355487b846621ea487c44311650c0e16184430c920b1413c838707e20f4418184228a270fbc28948e5839e03ea471c143087a120a46ec04d00961b5246cc1430259234e400815a918b050428888a9118a0402464c395063522ce097812d01fa0404459820d1191231610688c491a304bc09688c9845a23160ba825e91830f8406348b38202075407e48a9828214440ea8100861f0c3c250413f827e04ba452c30105e9161e2c3860691470db427b489b8116004a448c3b11079083e098820f025922261fe854a838f03a40758007038e17d62fa811689d7149c27546f184ba01a2296c54109c9144e1c08786857b0bb415e40b583ee14b409780b504361fb2108c6f10a261bd2056c1490fae010c10880ad0185221611a83fb01ad220e0bd820f04bd21f619d826c90f708ac098485f827204b2357c0e701c6215442f8c770d5d218e47d80bb11b91abe07180e501d623ec46e889701761abc475808b10f1217e07480eb1225215607080e303e202c2423c84701b5214616480da908f314418d4841821a041442085c4907312d4194482d88fa11fc10b882b87be14f2414c30502f21282410c3fb01a5207e1bf858b87ee108a018c031002216042c5481d89660652057c22f07ea))) (q (q (ReplayFast.packedGroup 6 0x191a280c4330a01355e05c8d558472056a6a9c357052a0a4a154c2a90f0d3546224896e9a9f21346a6c80518a1352e0a18a349a93043c4ce4d47866e2c0a291c143025e11fc23e82d90a45351629c84829a87050c4c64d418c42181c6894d3f8a6634fa1e1c6210c0e0cd41e14d3f8266120a158c261056134f61bf84f2809f16942e7804e9a7711bc5684cdb84c2336a280c4a30a02133269cc4af0c0934de19b81e89a6b0ef41624d33983230d42f740a1814215c2697c5410a31158e1ad8d2e879f0f3c2b18233039e06da42dc0eb01d22d7a0f4c26110b506060a381e9025d01ae183818100d534c61fc85449a5f06b467840a186b6168c30f80a0900711b44014d1188da3442294c5390a5214ba60fc53909a5178e60f8108873b0e742f14cf1872a14b4678831c9a5b022c0434d2b88da2efa694c46d1825349e06480a89a4b006c4fb4d2388da28a254ec46d15393486237846d172132e60cc8cb909a1347e19a8640874f0bc4179842305b20e9c1624b0988da2c2268ec39717b1346e2b78c509a3311b42378b549a2f173c62d85ee9a2b0fe42a54125824a04a2689c3370785028605088248113006c064808918c933ce00d80c919e63192676cced09d9013e41285b7009e0012044c5a10111344661b86690a5927b600e801913d9343e045819900f1161e14e811318a2161c44d4d0d8a0213b2685c39b057514a62948d098462153248dc91b1a0f05046654d0589a613340ec8548997703ac65d4325997a0c92681c33718a2191c3034cfb81d2043c67d4cd199a213ca418c29d1061145614a85148f5f00a43d74d018872297267fc08b00f133f614e889a8c4710e42188ad88b6316c43114cfb983e0dea3e6c0e90f9933e61db82c48bdf043c2f74cf788722f52316c46d0c5927c600b89f099eb263463f813302a610322cec08b0b3931861308c6099e716b40544cf18c3e19aa677c081063118de1ad86368143028418e4ced89e608dc4444ceb86720c6a309c1d30a1510163098404978710f421c8431178533a619a863697bf10e42188bde963b10e42188b1c99cf10c45c54c05886210e46024a2d887a28b2510c01b14412fde21d8bf699cb10ec2188a4899c711b45ee4ce18876291a66fc43108722e6a52dc43114b5303e21c8431181d337600a8a8e9867005c074819b1865336e00b8004945b10ec5164cd9866e0cd4504485b98c20014164862110b60b12315c43b14250e76315839c99af0ec41634cc5876e0b1a661c10d12d725ac0794cbb8036309265cc4f908b132ce08780f297ef10e42188bf69963043c2e085cd0bdf03c42f7849c98bf31bc4124adf833203ca543c10f08c50ace08a82b292bf066c19c895e94f3022c0cd8339022a257e03c895f08c529b662d8462933f0e14049498d83e604ba2cec19b067601e42ce80da92670cdc3bec11501160a7462885870025198e62f8c508bff0cdc63443b5807a01041f080c2827704ec097431787e2241a11fc3b50332098411f8cc5062e0cbc2ff877d15be03a4215832906da10c45658adb150e06b4659857788de1f2a18bc3b5198a066418b866301d210c42bb466381d210c40cc8261156e2ad46628a6d131a2ac218bc431153e2a9c6628932847f08fc1da831708620664331899f01d210c40cc857784c232c42bb80f3186a11a42378acb053a265a4cfc0e904c22adc5588ab514da26362348471195a2aea331c3b5062e198a499caa3132203ac1308a7918a10c5e11f84310c4a0e4c0cc8261197203a465d8cb101e616ec2e08c35183215bc30f8469062e041c0d58933131a06b44cf4933885610a427b8219032d0c5e312839306ae0c5c4994cbb81d2098455b8ab51976330a65cca9f154a32e4075864099ab10ac0f58cd3832e08cc0984cd183b2142a667c4810bf60102666c29d022a15da665c0e301ce00f2664c2c307e20ef2661ca6d08d132fe097821503512b7e08780f3198616ea545c5b715bd2a261198094823b047406d499f95b631444cf42138a4a084c29e498d95122a1c545898d12db0454325458b858e25b42c54cab87ea034a64ac1d1190d31c61948c710659324e11c80d6991b05dc0354c7187a20d5262ec23b0a9524ce48582f108da24cc56b4aa98c86130a499c1490fae1f844994a798ade11bc2134a6d986a30a431980f304da114c26143c381b6306c18d43b584c20f0c1978a79047e17fc0748a6d156e2b342378c370f9619a441c835706da2b7c54481ad195e14b454c83b515c129b619d8aa914d92b4e0bb815a94db31c419d80e9065e098461b87cb0cd220e41ab836d195603a453b8a6d035a32bc2968a6f03ea2a02554c46f14ed29e62ff877d047e2aa453c833b08da2b4a53ccc5d14f12aa6074832f04c22aa461b866910720d5c1b68adf151206b42968ad398ba2b82554c0e9065e098419d8c370cd220e41ab836d14fe29b40d6852d18ba2a0253cc46d1501219607487cb18b621922ffcc8d15510f0e2ff8cc5078611bc2368ca715a10f0e6628663192a098407487cb0b9e0f0c649825c878733143318c9504c203a421887cb18b6266c08683c290cb043441185ef0ee9198e1308a9f154603ac23784270ade10c45538c51132117fe65f80eb198a198c2ff8ad5159211bc53c45ff8bfe11bc2368cad15a117fe0758261085617fc3e585cf132e) (ReplayFast.packedGroup 6 0x45e01a813081a3084436d40cd8a822daa063c147025d03060608bc917960ce458040c1818222bc58240c186760cdc5ed409d81d203ac0664061877a0f4c161405f826208e400583f501ad00d60ad8173025d00ae21a8d38804f12d40c9400b80be027400581a301a1002e04e872f00be00d4030800b0d5e03ac0138735043e03040cf825f047208ec2ae86e90eca03642a880c70d7606fc03e802b035d031e2a880d90e5e1cd410f80eb07221d840e084d9036200ae2f485670bda17c401581ff018d030604e818f004f017c030800b0d5e07ac093825f033e03e40ed86bb00161abc0f5825f00be0184093819f0e561c340f880eb087a231403286a501821b34013806d1405027602f809d01bf079409f40d183ca063a04ec0610466017c00586af04be018e0cf896880bf017c030800b02b5017e03080e901d608e42ae86e9153e216c0648b30806b03a407580350d4a05a43868063153e017c0a48a2a80c700d4352816902861c3201ac00b0bf61d7c0b5816f0e1a1bfc01a814100c900d600580e901d6019408d880f006a076c39586cd0d7601b457d40618e3601840b281630ebe018c35240618e36027400586af01d203ac03086a501a21ba402481590bbe17442f580df03ca07ac12f81b9026a1cbc0e781d10dfe1aec0038116826b06e407581af0362020c03e84d50eb61aec0ef876109b21d941fc8d0881bf1c6c03086a501a21ba402480e901d630ec54f40d1826207c4068409d844e088411287650e6a1ba40f8871c80c7002c0314061801631fc38d80610ebe018e18986f080c3123424787650e9a2454444402b813a07f40f1400b80561a940c2875f00161c6c122848d091e1d943a68c7f111100ae005871b049a057407580df0dfe05ec0c1870d13f21d7c03186e9009208940ac85e10b2a0184010802700561b343a280c587c2031206fc24501be035c11e89fb0ec9037e005871b01d203ac3748049153e002c38d80eb02ba1ba4024822502b217742ae80df049a04e438688bf026a1cbc0de813b0be104d6386800b0e3603ac0ae86e9009208940ac85dd01be22fc09a81870e5608040e185f0826b002c094406380161c6c122871d01aa1d941ff84950e99002e122817300c6002c3b2898d0a9503365d785411761002e122806302e605dc35281750dfe05e43af855712c6035437482290e1a033400586bb00fa05b4397820103f60bfc395400b82e605dc35281750dfe05e43af855712c6037c3868253049a057409d800b026a07241c88760826b03a407585f48017002c1c7873c819b0fb411486a501be1c34126815d01d203ac09d80cd0e56070c2f885750af216cc2ec80cf022e017409a40cd849a1c340ae86a50276033436683b5018103361f6822901be03a401381350baa175c2bc85f3019a06f404e872f05ff061c39a413b8412081c063c76311ba1b32031c407018e101c0bb86a502f21d7c17f817502e6093403180c30079018e20484070e1a1bfc129824d02ba03a406286cd004e081c09a85db0b2a018c0038c870d75031e0f8813b018d27ee1ff874d092a1c6c0bc848b0ebd031e12681f1018e02da4fcc1f1025101a60c2806892a303a40758a9f0bf61a3a1e7c4a7065210fc1e7438d894e0caa183c38d0a09011601f83070089086e23f847b04360f6c29e47a1858a0cac19683d90bfb0dfc2c545e787a20dfc1f78422879f0f3c13d452380320b2c15d4519872a11c428c4513839a074c26743cf84fa144c19541f783ee098407585230ae200142e683c30bce10b422483cf02ae04242db81ab14ce298c0c981a719f628d21e7c3cf13ed179e13080eb000a0f0c2b885cd0bce055c08485b7035631d40cb842f0abe07840f98439144a29a42f7c39919e5179e4fa89f719620f3c2f389ea8a4707dc13080eb0a4610b4224855f0bde27a44fa89f9079e0d6c0d687a1014219ac0aa45ef81d6006c513835b035a013c68886210cda28a40f985fc8abf07c46698a8a879f03ac4fa89f906b606b468889fb19ea31fc0f983cf13d5148e0fb826101d618ec3d08335078631a462d85cf05e21f84291801b009e04240d5855f095e298c51385ef1a96258a2afc42f032e33540f881f3144e348c4448ce906ae13da291c3c30b9e316c4fa85ef0a4627aa0fbcd5704c203ac0fb8005078615c42e684471ab6157c0ab85b712a203ac612846d0862315c60a455f84c203ac0fb80050786111c6ad855f18ae106c570455f8896188a0fbc4471ab6098400a801703ee0f0c2e78335088e03ac2188c571a72157c31b85b7153a054c3f7455f81d62b8c54d846d0fde157c545c7ef1982258a0fbc0eb153207dc3f7896315c2054c0b9846d02b618f466a8c191a722a2a6abc4471ab609840758d570ae200142e683c313ee055c2db8c751915355e6ad82610f420f0c2e7826101d6355c1ad81ad009e16dc688815318fe27ea6abc0eb1aae006c4a88a2703ee1fbc4b18a6b02e611b40ad855f9a3e08e42af4d5792a227e23d0c0eb13ee006c51281f70fde07c44b18a6902e611b40ad87cb10f6013c63a81968bc703ac2f141f78f421db40fb83b702e6355a291c43d0a4610ba2f1c0150bc535762e681089ab710cc2354d038266258a06ec22301b90bde1f582f6995f03ac681457784c615da0e3c263195d05b60b681c69ab30ab4690464781d6)) (q (ReplayFast.packedGroup 6 0x7a600081e888d3000469b404f8002013a220c00119b5109e0008d108143000405044258002324220dc0010c6d101e000857687f3000468f4089800202221f2c00112e50f8e0008c2087c3000433143df800215aa0e3c001038d0f6e0008c46855f000415743b5800230921d8c00112c90e3e0008640869b000440d434b800218b212dc00104b50c4e000867a85ff00042b2423580021582110c0011859087e0008c64842300043e5420b800230da0ffc00108d107ee000863e83c7000421341db800218f2002c00100090166000805883830004340406180023132019c1db02860b2401982bf029211dc23c81fb0002078c04d8937081e07fc0e08061096a10bc2238831123907fe0f181ff0136103c20b81c1077907fe49b8261076207fc49c82098002106a0ffc00104c204cc32241fb8286076c01982bf029211dc164847903c6026c20781c100c212d40a18477085e21a443b887910da000413087d91962111c44041e3800209840998255049e096412381e303f6224c32b88b683f7000409981e304c207ec447865711610706207824703e6315c259852b0382065a0fdc1330fbe07ec12a824f04b2091c450894d0cb616342de8823125907ee00082610bfe22ac32b888a83ef000449541e390ea1f7c43f85ff10e1077e0008cf283b7099c0e4c421082e2492019c149028604cc23b8032837b0454089891280670b1c164828f01c2038c05982c7039210bc000895904c2107412a8259095212d428382830ac2046c2338589037a076c019865710c621dc67d888083b7223444f81f7112d07261478c72838700042f741c189d215320dec8bd10da22ac4678caf119506e600085708363000463041af83c2204a0d3c4af03250616254885c82df0f641a7416d8a1215241c4832882d715343d483f9024105a60eb802682cf0e141c5832882cb08cc1168243048206a4254819682c710f407e40c5888603f201bc037018901a6189806882b30504094414784ca15c209fc1cd131a2a2463f41358a7214bc29583f307a20eea075c33908c6205461c807b098a059c10481370d0a082a074c4a903290376223842e81ab0f441f9842281a304341a580f2818f006c6934035806a031c1cb839917d9031e5fa839b17c900d65c38b7f072a2df2000c063006a00041c981f3096614c435780c701a2064411b812f124e04c2068c03518fe031c01a8001072607cc25985310d5e08ec09a40c7806a090c12989548187030c5b68b65072a2d8a061c91907360e645dc406383ca031a01ac0c300c600041c986af01d203ac42d8bb107360e645d480351755030e00083930d5e157406180d501a208d43f7809512c503560f88001072602dc03180e901d6207c25a812f00760b145d88bab072a2ea2061c1f100020e4c2ae806301d203ac62a818f046a2ec45d5839517520b1c1ff80d680c7018c06180d50ed2079406e853d01f3069c4b440dd80020e4c07583df07b60b1404e80a881ab00041c981f1016e04fc1f187ec81a300041c9855d03e21abc0c787ef025e08e404a40c38286037c3578ca3025a05e4400825e815302a45ee8b7307362f42054c0a907320e545b840a99a3a2dea04ec4b5065500d625a87a0801732f42fe4001801600d40f881f30186000404e80a911c6000401a81eb03ca1abc068825f027207cc0058c4111a20152068c001018600d40f981e503e2002c0cf80d107aa31041de84410286239401340d18002002c01a81f103e6030c04e88e301530f4c15f83be813b0004061803503e607ac0f281f100161abc030809d04be067c01381cf0152049c38a40a991b2000204ec0a9006a000409c800b03e6079404e40a990be000204ec17502f201546208ca280ab069c22080fa8003030c01a81eb03e2002c07480eb10b62a7c06a80010432015459880c90dbe034424a8cb70da9015637a87530d5601445698724800303a40758b31006a07840f881f3018607ac06a80e901d62a7c42d80c91762109400080a90b5e19fc173855b0a3a16a42c7805502a604b404e848d095e112434a8473085d018603083c0818703e4061803500160fc41f983f507de037409389510e9d04ee2238682822f07ac0ad40f9806a002c1f883f307ea0fbc06180dd03d607c40f0812d022e216a06ec4b5081207ac0f286af01ba067c0d3825f18e204e422180f901f9037625a840903d607943578027028603740e7825f01f305d40c1874e81bb03ec220844318e1030e09d8063006a07cc0f8800b07e204ec0a383f508120f9420381eb03ca1abc075825f02ba04e4096890f11a20d340bb80f9034e030c0608c41190e1c2c37186cb0eae1ae4350872d0e92081c2a9804b01b9051e0f581e50d5e061c0a381cf110623420a3c43d028603ea09dc03503e607c400583c1006a07c442d800b07e20b0c1fa83f3081607ac0f080e901d62a7c08b868f025a00e43d5411781d203ac54f815302b605e408b8b3081a31bd406886de822f03242ad86f501a3122c375405f994230bc62a4035801604c402f8769022e00d407480eb166214341208233047632840cb8bab095212bc6208baf013a03441ad87310eba01f41f78371070a1b0208bc76901d203ac08b8bb0826b02544c6411781d604c43b480e9026a2eb42598117047614e4295413582621da425984b7022e090412182331855) (q (ReplayFast.packedGroup 6 0x230a067c0cf118500fe01f88fc819f033c00a800704ca0014310856706360d6c4a588df08920ce44b78946819f00f444c80cf0392332a067c89901470b6c01e4091803600fe01f80578176237a01fc007043e16b406481af014500f62c880e701c606bc02b803f019e00f40488261000e229c44e839b038100f601e8057007e033c00382c5072609840d781c183be221a01ec03d00ad033e01f80e701c62154048888e807f00fc42a80cf0032005c48040cf807e215402b81af04c2001c06782cb1202231c06481c101762382067c26104aa093c12c8247019e070c4808911117611c41ca852e8387082400381c312a607dc4b341c3800e077c0e1839712b9082646388d7119611c41ef40cf881e105c1df80ce83ef0e6c0ef40cf813a0cbc0d8403f90aa015c130840f082e091c01f88b1058a0ef425a854b11f6178c00381ab035a243422488a2807f001c010895900ae09840d782c50726077c01f4057800e039c07080e3129e215447e895b1132015c461806d81921b7436280290d21015e42a88fd002e0822021c35b0acd00fe05388aa805f03242a086f6805b032460e8220800f01b401782c9000e23dc21f827d007e01b4456800711ee00b4477840f0842105c1a288f10772239c1dd83971026049c17a8476807f01b400388f7087e00b4477802f01ce038c1648043111a351447c80cf04c6015c46d812f03c2029c01f402d80da07dc1be8281065e08a44788265111a00bc164828519f200b40cc8c9e850b01b41be822905090a06114800711ee10fc01782c904ea0a04142c85505090a0601782c918ae0a041614285805e0b2420784171a6908a600388f7087e00bc1648345103209d4142842e80db00bc16481f7111a23b4036822906fb001c25488f686ab07841894229800e23dc21c842f088e0a0411441f7805e0b244ad4171888e11aa02bc41d081e0384210893700ae02fc473801b1159015e49b802f0592223400c82c511dd00be07080e302e222340178937002e02cc473402f915a00bc0ab88ea805f22b40b8888d005e23bc0fb822119020d5416a887300ba1f6c02b435582e20d5422380071ab623da1aac41d08420aac114cc3f0ba107de45680e704b2091c439815b00ba1a5a0b8c02f11de039c071817111da00f607380e30079040e1318004819f0e4c1cd856511cd00be15685db115a11bc13182ed09d1001e12a80e701c6093c25b8007005e223463b81a8805f00bc456402d91ce005c016406d85960b0c477402f8bbe005400384b704aa039c071824f0352236c081832f06720cec47888ed019e192447382c901761a34036802e8207001c2ef819910aa005408140cf819e002417688ee8207236c07380e311ce00b405d868c819f177c00a80e704b2091c475815b02ae1a5c02b8c81044101b62c68220807f2154473402d805a236a003c96911d2033c446806d007e001c25b841d01c6105c46d835503361ebc2ee40cf800e01b416488ad007e23b425b841d01ce038407184170086236c1aa8d0702661774474819b102a1f3c2e0804703ed02460a4804280db00fc00388ed096e107420b88db06aa01b406d80330c0e0244665888c8123001c47688ad04c20054002406d81c6039441a87b700da1e8a01fc00711da0cec46d403d807e00cc665402d8ae2239a004c3b30ac9001e456803d11e2236c07380e30122001c0cd88e918aa009c45984430202341c0f081ab021604cc446885511ce02ec00485df0d19002605d81b9046a07042e68589005a012408188ea800f0244003832f11b6038c004888d10aa239c61c80bb0b321b1c10f40099a0e23a407180e702e223bc131809107c604cc6654007807a23c446d8009000d024645680e701c600542ed81711119002625b80e318aa009c41c809d09ce002404884bd00e612fc3de409181c603943cf84b90a61002612784170a4a14f2003c8db01c617a4072879b01c21f3c39485e10bba00f447884b7096a31540138839013a13ac2738937107620dc1f6822903960df406785b50b4e02440038009046a1eb44198c3508b6118c4748443085d17a601e88f111b612dc071841701ca066c4748c55004e20e404e84e70bd217ac03687a509761e9a2f5c7b909761eea2f4c525128917862f0803d11e223bc04e83930761178607380e302e2223446d85dd0bbf0174439403d91b612dc20e8417062a0ce41a788ad0bba21cc13280e701c6017444681710bb608d401e8c350266205463b88e88bbb039c07180e50f021dcc03687708bb722b400e88ee8baf111c64545d5887610ba0b1c14302c517460738255049e0964123887311d623cc44688ad0ba2044c02e87768ba309541278259048e21cc479829d11d916f622385b38966322a2d7c443189d16a625981f3032d16560f98ca08b2307cc409458f8036051a2bcc32f107115de08680f28adb15b408141bd8aee06f44984577821a044c48e45719872165c11a456d837217322b3c2650acd15ae21d84828acf152418e40a7814e16ac110456581c2038c059456180ae320c082455d802e051a2adc1b91ab9153615288948a93001431045318f6201bc3ce452f800a15b2274c4e9057114760aa850d8cd2082a274c60d044111de07380e10b221e121dcc40f01c2038c20b83b9016511ce0dc85c0800300043ec41478002051a158c0010561) (ReplayFast.packedGroup 6 0x2f0c0868bf704c210ac41180f3026606640968153032606ac2b642578356095c079457197be15945e1857117ee098411a82ff186a306464c457d8b82173464c45718ae2337c00d86228ae315c45fb8007181e350458e45719786316c2e78bdf1932159621c843113c50e6e2158cd50735152614984470af6048a01cc03910b1073e0e781d5004d14f61868066877310ac0cc85930771075e197885083a310ac0e881d70325143627d850d09c114c61cc84cb18fa0f7a297c01b107d14ae548801f156114a62318659105d033e0678406813f007c1da407b8336118c2e0859b0c3e0ce4675807b013e051a124c455090a0922293c21f0b3233fa292c01d0371141e089837a89e30e7c07144cf899e134c1c48908899b0e1c06a44c7832a03fc0d344a5822a03ca05fc42b017d04d609a809484b3006c12c43e184c20f821efc46d1a5d0c6600f8d0a8233110c08c431789460f7a157c43b188508be1c3831684270f54109415184c60aba0a5c4a50a51046640582e302a21444117847e818b03840a5811901890b361668c588477099418c417782ee234a10ac26504c630020f7c11b1079076611d822d0a550256263898d094a10e429c84cd03b202520bfc17f0941023e1ba808e812b085409e80e103de14ac098823b01290fc61e983ef01c50e961f883a505e2038a277c44906da0a4a23bc219004e12d4090883908ee13dc2228400827f165409f8ca6873707c43f7839b025d06961cb83b0834306840d280e0864b1124256836d112233b412f839f0649097e17982f101c60e2412f44eb895a0cb222dc45b1a7e1f4c40a403f803e00fa274c43d1235108e257855e87cf06ac21142cd82c608bc4904269878e0bec13482cc844f154411383e70af9023e037808e880b0f1c202425b8032096a273c19b0cea043c536865e8503006414044c9860e141419f827a898f129421c8c1e897f043c4b544bd87121004484819288ef328410c84f088bf09940ff438d868a0e32051c2f10145117627984ef046234521d5c3ab0ce9116e19c819b0fa9029e00b80a687ff0ffc6494423833224d2210c5a50cd90efe1f783be805b005401642bd803a11bc15e441f89660d9220ec46d03c506fe256836d18e1023e0df8081011d105e1528447086a0db425682930a9a039419640ff8456040407f81cf0315103e1c48d3c87bf111468643198a920c621e7c3970636007c13285488777098c2a4436583e6061e0ca8187032d097e256832b06520e7c1b280e283130bb423782cb0c39061e0e6813104be04ba05bc1870312215a059c0b301ae02da1dcc84d04de173425e860a800f10ac1d9800706590eae31981fe800f10ac1d9800706550e9e090800701390e6e0ca881f01290df62598c9b027e0d4a188c17706210dae1f882f484ff0d0c193827f04ed0d2619a83191aa609b2117c18308be0c3a06bc22f01ad0c5e1ec830901c50c0e18183170f32020c3ca431780fa01fc3f343038f8a1e3404087c085cb12b41b5832c859f0ffc45242b9841a08b407042a9867e038a104c34504110a2e00b8cdc850b107c105428385c609f2140c2630769097e119809484b316dc0648c8481cb0fc41e8833f01c6039440b402d817600b212ac3f507f60482127c46d0b71091e19483170659002e089864a800f001c0054229800e162a104c007079d04fe003813e81ab001c06a41f7800e179a0e4c0070551070e00383a682fb001c0be41c1800e0d220a5c007029506f60038526835f001c468418b800e220a0a6c0070605025600380948237001c1d54103800e1e1a073c0070e65039600387fa81c7001c21140e1800e097a067c01d000902fe00383d10852108c06a83f109ee00cc14981d308ba131a051c2cf0585024616a843b0fc60a0c13c4075800e0b5421d8275054a0a8c150869d12e2108c1ea847b090605fc1874059829a060c062405784c2036c61481fe807f0e5c12d403d888e31e2019c44909d9001e42a800680130db446640078012001c2218033085e001c004841d082e12a425a834f102615340c5803e80670024003825504b2111c09185ae800f002401e841d081e095412c824700ae0dc40db811b00ea00cc02c800680eb103c20e83710012095412c8247036e046c03a8033812210d422382a50066119c254854d0992064a048c1bd110221dc087887880eb001c07080e50c9d016602c80830102318a02cc00701c203943cc807d0f89015e2c884b50012103c12a824f082e015c0d4843f10320d14217832b05161f8c1df4057807a095412381b7004d00fe004825504b2048c459403d8fa210ec0044033888e107412a82590a0e046c2334009807a00240198259048e1dfa010c59900e900260048957004200f400b82db113100860108393127a00fc00f88fc807f00f420e840f01c2108420b80bf05c90026004803f127a0bb4461403f80120b9c3d98020801300f400380e101c6108420b805911320b9401f82651282002446188fd0192015a01fc03f00420e4c2b2403f9186016401f889880b30164051893c80b300f41648007055a098c0e481030c220ae4238825d129e054c3b688c300b223f2010c8c30042226405183b1127900860678941000e105c210803d00420b9400488fd1186032407080e30122015e02b86c48123105c210803d00420b9400488fd0122))))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc5f2807d0196034c04d83b717ea34c42a087590dee1b0c05780ab0e6e1b3c0fe83cb00de0cf42d880bc81a7032c03e826504c20d8c1b38bf306fe0e0c2048411077a034c1328261012a2fc437286ef09f612e45f786f30862148406e40cb84ca09841b1826301962f9206bc0d7026101f6132826106c6098c5f2807d01970a34163407d84ca09841b1826317ca2d1c49f894306ce2fcc1bf838106e601f415f8abf0192032c5bf83b717ea34c42a087470eb21d0c17d840504d101f61c9826504c20d8c1318be5168e24fc4a1836717e60e141bf838106e60d5c5e4821d198a2fd469885410eaa1d643a186c306060be40ab807c843b09941308b7f01922afa03ec26307d601f4177852d0c2a19942fb8c7b07920f7a039c3b3074d01c6197819900e601c426884d3072208743c543879a5a167c417435d8b3e34b21acc3a909e10d4616c82d101c50c0e0d683030b6d0cae0d688d5060721bc27242b3802a006c4ff42978226115a0b7c27b02de09e2135c1eb01c10836132826317c9075665e838701c5074600f801d13d1028608783a080f7028400384290856118429a8a2d03aa074403d41d5853a25ea050c007145a01ec214842b08c20284517833507362874265841f146d074630b8c290b4902860038429085611845158429085611840038a0f000e10a4215846100f628b429a80a1146a0744197800b12f50746003807b0a6a10ac194835718d6044c4bd40a1885210ac23080070a6a28b41b6883912f60cbc2c38a0080f7001c21c842b0852118451940078a1e10e4003807b0b1a28fc13580a114ba0db441c858b065e3142050c439143228fc04f8621021e098421d80a103a206ac08385cd03720e6c6928a2483a310e42258a3f021e10ac0cb8193082608340cc823101c203cc2dd8c19093a03de0a987dc81430c5421581d10366064c1a88cd903aa1f94677879680f710ec28780a11472043c07b8ce10736287c03d8a0481ef028421d850f089610e40038a39085610a41b688390b5a16e41818cc28143143c00380a101ee284450a836d107225e4197835c81ef143c00380a1087603dc14b809f0c9a09ac0878261053a314422b82b3042216ec60c848909390a5e21d80a101ee043c21c844b085610a44c1836d10720a5c2dd8c1910120c0e0d58193081e334214bc46312ed027e62d85cf013d03de51e836d10720cbc2b840a1866a028418d839301ee09ac62880db05920b144c08151056109ae30086071832316c04f40f7866a028418d83930ca20d5c130842b085225f414e811518a20f84300856f0c6a078c22c82b509f228ec163841f19d9028630c8617183230d4614809f18a225f204fc42b021e095c40440078a1e027c003843901ee028453341558912115a050c439147e099450c88d50b9a02841cd8a2481ef001c21d850f01ee2934509835b196a28e207bc0070a1e03dc50d898714f2282a07bc3350876143c325897906b60d6407b4007800e143c6708d0102aa297a124c631186a0a7408a82b30c9505564c18115125e281a003c50f000e027e08a810f12f9001e28780070606027c1ab843b087210ac0aa81ab0326066413582971472098407985bb186a18d42b9824903fd0a5e287842b0356064c0cc81ad0c5603cc1d085bb183218d424e848908a909ae50c81ad147d0556003850f0606027c215832b06ae10e40aa858d143228fc46a85cd0b8a15bc61a86310ada09ac16482968adb163414e858a82ab0554330866d186a173c23181071405027e215832b06d20d8c04f80e31482043c2b6822b14ad15b6520843b149a11bc1d0c26103fe084461a85cf01e6041c0cc81ab004d027e21d8a4d04c20e841cf83a314d6295c5138471013d0ee6238821086070cbc0038357087610e42878303021e0ee41ac858d143226146a688d486b3143c65a862b001625e2181c32f0876143c1818a4d1436261c3be8a0a86070cbc21c850f06b2143c21d80f78ada28e2003c43b0872143c225842b10720cbc25e8007060603dc51f8a39148215b64b6897c81ef10ec21c850f01ee0ee65268a67130e0d7614e83b9199903de287844b01da047c21c80f706b3163450c89850efa282207bc50f021e098c21d84fb0fea03dc50989ef11aa14942e640f789f6043c005886b10ce25e40d688d506ba0d642e685c50b9630642b7866903b6036c07b84e08607291452a89811476002c52b400788560cb441c83d1087610e41d4800701c608ae17885b4800f001c4428839065e03b421581670ada08ac50c8a1b1422139c4fe422b889603b408f8571021e0c0c11581b704a606ac0ad87891a9115c65018a390efa25f22b6c42b039b06540cb805f039a09040d4450f886227d42188ce50ada294c2b884c10b5e2992260c1f30b110a5e21580f301e2115c0cc8133093606541098480840b0d5c2bc40f7985218cc260826d079a143c14b85f901ee08122dcc19b140916d616882c28b5f11c43e645ad887625fa292c2630a49169643e8a008b27043c2c8c1ad12d5163621c843b1495162e21c89848ae3006c2b845898856061a2b6c56d0ae30e6c511456d93ea098400d83e50372098423983c314b605f420e8a648a6b10ac214843108c228c2102c4c30982081429a456588622dd2239cbdf0aca15c46028623003a2fdc13084728a4711bc291447388e6) (ReplayFast.packedGroup 6 0x98c132803902bd00c6080810b007200bc1318265052a275c0fb80110b0a173400182c914a200c40998ca517a1040629e8039005e07dc353826304ca2ffc026869b050e1144349811f03ba110c2e38123080205ec080415f843a1a4a028c2dd009900e6003812100a201341e9800705ba00e2028c00700a1052e5a98b4f09f62d42028c051060200bc03e4051805e0134131803d02be2064277829304f610a4216833f09920cb40498cab02ce01440a5816b16a62d3c59e89b3022613ec0ab872105de1c0a0b5c26302d627740458b1682d705b437386ef02c6135c37b823702d505b613180c900fe26ec5b88b8b0e76003463540518d6e1ac416880510d1605b435a4167805e098c53b899715962b3c54282691599057e0af804c82c7020403f86d8809b01341808007005e0984131826517ca01f61b58120809b001c130802f04c609945f28163168a01344e78167119a2fb40908839075a038c117838b09de2c2c5f5854500f9059e130802f04c6058c1328be5000e2af40b38b4516fa03240c582930ff201341558c89081213d20c5c26104c6273c5e3844705122f9c0ab81130dae0bbc3684167805e09841318b45000e00bc130826304ca2f9411e8167089212b427b866707ea0b920b3c261005e098c55e8bc702ae09945f28beb035a09540b3416384c609840178bc7157a09945f2840b061213bc5f58b45035a055c0b181678cce324c387416384c200bc131800706120a4c5a2826517ca10b419489cf061a2af416082df148a0174170869080fb022c03e415f84e220e2034c8610ce501361e983d9064d012e04586b28073048441c83ad055100de25a81ae805f07240038121075220e411784b5005e0b540b18261006e0a4c2778447097a04c40c5812d158211d406540378096001c0b181c90fbe221409083a9107208bc25a8265009a1d2c370873907d20364112804906ee1a7c186803906b21c240b3838902be1adc3a8807f0aaa072c1af8629101a07e410380370d910136025816303921f7c442804d00a2123c376890b00d1012e003816303921f7c4428121075220e411784b5005e335c16a826104ca1c5c38c86d70e220fa41bb82f90606012c34b830d06b2059c1c486b50e4201fc1af862705fa0a7c22685fb0e3d0c0e1308ac709de151456285410e4d0136028804d0d210b6624a848f0ed50b4e25a818685a31ac402586b682db0c34646402f82c6001c0e48cd705aa098416383a918ba00bc20c830906160c34169829309de111c177857b0a12032c4e98ac11492017416c402f8392001c0b18261058e0d6466b83a918ba1f7c16a890505a20a4c277842d088e15ec17787e102ce05b40658b8113a62fec5608b4917f200bc06485410f210b460b182c7000e07241d4822f107107260b1890b04c2099416a8abf04c20b5413289d104c20b5413281631792291c1688309052a017403382c706062fbc0e483f5075e2d1c34880c916fd0c0e2838113192d0b46130826505aa058c0038bc90526111c6118c27157e044c0ab82d105b6291c033805d0d2e1a4c177c1750a910b8603f80830d161a641c58c9485b31a7c353848b0d590b06351874b00961b9a13dc293085209ea15fc6bd0d86123435a4163857e058c003812084bf1124256825f19d900be045826115da00bc586416385ce0b5416d826104ca291c55f8bc902ae000c613805d0ac2042c086816317690a1e353869b089a1aa213fc76f0e4212343b34229958e055c5e7421d82262f420e7c0a306b20b020d7c1870317073c0f281eb031606ba0e1c43f094e34141ea838c82972d444ed808b1629034e33585a31a59032e06587670e82114438140cb81961bec22687008197114c227873e81570a8413d406f82ae2f22003c06f015608a4003806f01560b0c1d282c4800f01bc055821d000d01b60e182c2800f052c22580ab01a601bc13082650452032c16182c503860bc43f883bd16fe1f841ea8abf124211ec2408bb502921eac5a3882100da001a114c2d905a20fc4114421d86d20d440fec2c3058a0bc41ac414b83fa034c1308265029611241b6894917dd052e055806f043a0d44069826104ca2fcc5fc814b0bad0876069826104ca0dbc1b48bf283fb09fc10e80d304c22d240fe85d6843b087413fc0ab09aa34c4069806f04c209945fa83710a820bcc1fd80cb0dee242c3aa853d157e012c356421d8156135469880d300de09841b483510ab220840fe85d717f62b040178b8083fb02ac037836906a2052e19182c48157034c131826104fe0d5c069826104c608345a2836d17d607f40a58be9043a0984106826302d22f9c27d80ab035a2f1a0b4c4470ffd052e13080d3041a0db41b48169012a0c7c0a5416984c2034c10681fd04c60db45f5806f17da05a4698807c82d332540b48c8684ff2f9c21880dd01a6098425a820c843b034c131826117da2fa4106836d17d601bc6988541089613ec282876e83fb09840698263168a2c2c04589ce81a701bc10e82dd05c2038c1b480d305c609941318b11169a275c4cf806703ee07f2134c4fb01161afa10ec43b050e09e20fec08b0d1507de131826514a2275c02e8ac881a701d405181f712e1032e1f783f7058102f613f80e28157021c21084e280df01bc1bf83810ced01f62a086c280df0e141bf837304c60984132836306ce)) (q (ReplayFast.packedGroup 6 0x11c18a8d2103e604d2037c003021a076c0ff8c19186a041c1f3857680b710dc3024059824211dc6504053896a1a0a023c05316fa011c5c58b8916e201bc02d842908922e3c577807f171a02145b1800310720164197833f03320eac69081ef05ba0b32042c57909cd01fe5c4805316fa011c5b8806f1031016e5c4805316fa016c2218ca880b7011c5b88b63023e2e240298b7d008e01bc1048b8d171626ec0898839065e0cfc5948aef0126022c0cd805b0f2501be1b68b8f16520d5c5c5806f171a31ac08989ba80df0db41b48363087e0d140e180ab01c5014e0238b8916e2014c037407d8006156a037cb8b10720cbc0378b2880a7014c5c4835706da000c5c78b71165206b42138d43172101be4dd858715dd01a662888050cdd014e5c48b63008e2e2c5b8810f074204fc6904047971212d4023813b16f9011e0238b63171212d4032404797122ca41338053171e0db402389ba80a7014c2238d5b1719019621b80dc808f000c577808b16e22df45c4810d00ca16642d08069010a331c2e685850372003c0238a9480d306ac41c8027065e343a032cb71021a172c2df858311aa118c67e8b8f171a18245c5405b95de06645948cff0b3216fc2bb4059804e03fc62a405396e22ca457781ad0336330c4dd404b88660372024c471072a096a01ec0030ee900ce49480b8805f0ff42a2402980060942003c3b50007001c099826304c20124019802900062af45a28bc7007a305c2e68291005e014c064896316f900be1308263009200cc4e78abd000e04cc017805b00ba0104522400784c609840248033178e098c130804900662d14014803d00ca001c3878707024e3282003c065027e001c0328839096a00a413080490066098c01e8c170b8a30d4017804b06a6066410b80f511c62eca025c261006601241318065000e048441c8b7d120e09540148261009200cc131803d182e171461a8abd139e032441186d70da62ecc119813902b500f61318261009200cc032803d06da012a01ec26304c20124019803d00972fac0d68b44807b06ac0248065089212b427b88390b2a04841bc83f3120d00e6276861309ed00ce032802f007200cc20b836d103200f415084ef04ee01fc285840103a6069a01ec065006612b41b6802f007200f461880bf065100f6032803306da105c017827d04f200f40374033800e00cc017804b05421ed4149404b805e0b34017806500d2012401c80931096206428280590096032c25a883904e60a24217405980ca20642508245049a094c02c81b70352009a019c049029e001c0178065006600e4024884b0a0a01f403fc02f1096019401c804900d2024c150830518b2032c025406980d200bc425811e80df112425684ed099a13aa032c049005e0984106806510960b3408f406584c20124106826304ca00a401789d708760b344258bb917fe045437c806f08fe05cc0a481f700ca1a4a037c263009209944eb802f04c208344258bff059a2ee408a85fb0d262f440fb8049005200bc1318265008204cc0a0840d177101462e78c9880930244024826104ca2afc20f8bf5005e0b0c179891f005e0b0c132826100920a341478b47179201440d581ad17e612bc27b4051805e0b0c1738049005209840018265021215a42e480c9100e2dfc24c842317e50136241806f090101260178811005e0b14026807f00a200bc0fe80490682084c097407f80a200bc16281fd02620d04109404d805202d4132802f0ab20144391804d05e20bcc14687190e260f342a98121110a0e7c1ac86d704be07541b98389071603641f485450e221c8435a807f0e4d02d601782c300a200bc1628049064212042eb882880a300bc161805105e20d641b1883880ff135c03f82fb06c1028e18287e280df10c44144049824e0b4a019c43f068a20640738274805300a40a9802f016a00cc03a80a3009a0b1409882f30382084a019c0b5006600a4024806f08ca054c131826517fe2f444eb81130e02123c24681310dfa1c14118851f111102d6014843b009200bc23d4033805210ec024802f08f6001c090802f0052001c01c843b009202d4150827d0686038c049806f08ca00f440c803102a6098c08d832101ca03541fa8c4105b209fc01982bf0482092c0db874b02c6052a05ac02f0052001c40c843b02a6012413a821b08f620f410981308097098c5e98b13177627645a7810d009501be014802f109601ba018c039006101be08f802900d300bc1664049805200bc3c18029054a03dc1874029805200bc03482c304c20994192806e805301a4017826104ca0124014854104522044037c06f157d01265628157179900a603481530fba00bc161825d189204c416280af0432083c13082650e8e1bdc3568049157e27bc2ac802911821b3a034c26104c62f1c0ab8abc80a300bc162404d805e0b0a01ec819054200e4183850b089212b40e9827d09ee03542754039867e0a8c13b40318146073c1ac82f3017900be1318265005e00e45648bd102ae00bc01c8031009a001c2a683d900a200f417a840907fa01a410a8317069d01a6003804d005e098c1328039006200f402882f507fa0b3c1b5854d07b22d345e882e7159216dc12c85c91712201c24c80b5180500c602682e304c600bc132803913ae2ffc026853d03ee0404018818308ea01a408f4101805e) (ReplayFast.packedGroup 6 0x27e04f80fe80f702fc2e64053824220e4123890709de23d420582aa80a3014403d80530b6633d45c0418b812634cc069408d89560d9203dc5b300a2014c005807b012a0cbc046407b80f616a2001c0030771061600183aa8307000c297417b800614320b6c0030cf105ae0018526819f000c06740a78006029a0b3c0030839058e001824e805b000c0164001800600020b0c00303bd013e001804e82bf000c67d4089800602220aac0031975054600183e4829f000c1f1414b800630ca0a0c003069504d600184028257000c1894123800620fa08ec00305fd046e0018234820f000c11041018006087a07fc003042103ce001820a81a7000c0ff40c9800607ea05bc00303c5024e00181da800b000c002405396c2014c046c08d0015014e1978335012a2da2028c04700a204fc5b28b930b5207cc0d580b70c71014661e80478016024c028805316e6034c5bd80a908e2011c5bb80b587b62baa029c05100a62d7c04980c9041202165bb89b70006002c5ba8b7b0772316c08a846315d5014e02880930016014c5b9868916f61094030c32f0a99014e028805316f6002c23880030016078c1da85250a55014e05a809280a3034c0288ba516d6024c0238ba1001611c40298b971386000c1ca8471021a0844105807f18b619f40d580f30332063c0f080610a35014e4e184b501c90146029810101a6002c083805113822714238839507b62692028c003010a0ee462d8050810b04345d1808515f1014e00181010126034c0298107001603fc5cc8b93172a0ee4087811a822326fc4e08a871349041e023809280a7000c083800b08e2044402989bd172a04341dc811b98b6118c57841118952082407289bc820f014c5cc410181a6024c0058b6d02020e54238804716d20f6c574410181262d9407fc4b50ba903de1a28819071a070c1df40e7937e0396001821118b6043412b807e81bb000c43240d3812612cc2ea40c98962175205ac43509bd024e00580b501262d845b780c9170e0e545c2847108be30d44dc8003021a01fc07981ab03320d540c740c98006024c5b780b5170e002c2388b6116fe03245c0810f0772009e0068c5b03562b7c01340c98ff22dfa049c00b0192024c00180b501920c5400580d316f602a4238820b1896258457540db95f20cdc04640d381a602d406483150782002c06d80dd000611c41ca820b1896258422f8c35134a000c086807f00de15dc08f81ab0332063c0f0828509b213743fb89230fe5037606e863b174503765cf833509ce2be206dc0db0006002c1ca84710416312c4b089a50772173c238845f186a326206dc00b1ab2322c2548ba3066a106c59740d3816a032418a800b0186000c5b684710416312c4b08ae8819711c41fc40c9816a03245b58b9700162e942388b790ff202845ce40c9816a002c0648b7b16e6032c5ba8b5f08e212d400181ff085e10e45bb8249136d032e06487f916e5032605a800b0192034c0658b6481a702d400580d30ff2002c06d8471173e12d42e980bd1746171412489c481b706ac00181db183201fc06d40d396da1fe45b380030772173c0d5884d1369032600180b5001603240698b6517262e6408783b901ab173c46a8b2a81a7034c06a800a81b720244df40d5804e066406a8471173e164c59740d58006084462d8cb30aee26fa069c00b16ce000c5b68471004e12d40cc842f08722da405c851d040a0eaa064c0b5001603243fc80cb973211c459581ad00fe26f2064c7f916c902fe00181b8817b2cbc4218b9e817306b4592407b80f606ac25981f3032a02de0cc84be80f72e6c19a81ab096607cc62b81950fae066403d82cb01b6047430081331832213c09540b58982315a055c0b7099d026619a808c8127023419b8af6811b0ac40a881b1056a211a043c10f001901fe086800c80cb0d6c069852c808f10fc2354029800608440ff802918b618c41978cb901e5002e023800b08921052023c1bd16e226ec5c7804716c604345778085171a2dc4086807f00060192042c3390336118c294896b0b7e136c554407786b606b46968c6f11a9019600682110356316c56f8934801b000c338400b80162df44dd8b71008e12bc0068b8d066a01dc5b180850356353c0328b8a810b000c4dd8047066a02145c5829d0226314403486010ade18d40aa81e2810b11140238aef034e066419a84af13762ca467f85990b36165c301865d0c2e0d24261828d191d01de0238335095e01dc0d58d4f1716339c06e4077808e0cd425781a7033215dc2e085bf0c3e190c22484c309f20264279400d80162df407c84b709aa26ec5b8804716c600340d58b290c122e2c14e8d4f1a9224cc25f826f066208040e284fd09fe0672006c9bb16c612bc02381a703322bbc19b8ccd00962e2a005c9bb16e22e3c5be808516c6011c0438b8d066a002c5c58437011a003406e84b31a4100360018087171a011c19a800b1716111c0428b63086e23fc0ed81e3183215cc2cd856f0c3e305c083826d01b605840858111001a0a5414d829908ce2bbc27c83db00ee20bc03c84e1078a080c113408d835a2ca2043c08516c6011c0c281ab15de0cdc594835b06ba240a042c003021a011c594835b035a23541958cc3133a173460c82010b46187c0ed88251a5a021c4818651063a0fb40468333033a145c1ce407f8952))) (q (q (ReplayFast.packedGroup 6 0x1fc25a82d303d62a3404485d715b902260d684d50112164a03fc05900fa04fc55d807b85a601ec1d3407d80b201cc02c807f013a01f40a581571672027403f805906da027c41c8b33166e0cbc03489b082970b4c08183a703c205ec5b5407d80b2027403e84b502ae058c0a081ab05ce065c03d82c680fb0164039807f013a025c5b6807d1675027602c807f174e05f45d881670ade052c5af83b30ab2075c04e414b80fe01640be80b3176101fe25a85d700fd027e0b4844706da30c441c839f04be13bc47a818880ff016425a807f05a6157c08183a703c207ac1c9809f0296006c0b081d88297157c5ce8157093a10342e28133186a04b4659815b0332094c29b409f96f205845a0407f827e016416983a703c20e4c09583a707260b4c0f581e1096a157c03f809f16b60034597409f8abe01fc26a8161035a2e7c25f80899a9206640998193025a06dc129815a80ff2d0c0b08b7a80f707841c9812a80b3070c02d802700f62a8c5d4807f177a0db40a5805880ff2cd45d4807d835a022203dc02700b601f403d8abd159e107c224836d15a2027c236819480f7009c00d807f00f611242238bd702be301a03dc02700360544303813f013e0db45eb807b13b9027e25a809e80ff006c5e3807b139d01f602d807d150a107c5588ad1035a11b403f899680fb016c09f80b300362d5403e8bd8838f055c236803c83130a9c1ac410388920db42568c31064a0ca41d482c3052623d408140e3835a058a059c46d00bf054407f4053896a073201cc449082e014c224836d0412105c2568c3106520eb419f80b300720a84277854b19da090c285405b827e0ab40c4805b01c613a402f81c881c7033c0e9800680b703e402d80e2831304fc0e340e386da11240298839096a0624071833f19da00e428582431111071e06781d3055a03fc0e381c3004d027e123809e83b3057c5ac41d3855a074a03ec1ad00f9075668d80b683a711c469d40e3896a048441c829307a20eb447a80e3054231c204fc8390a2a0a4a029c09f00a5074615681d080bf12d40f8837910f6017a02dc4ad00b5074600e852a838311c40e041cf895e131a0e5c2d50ad5072600c81d0838b0ce422d41c3896a157a0e0c3190592212a059c0e307460c9c1ee80b2801f022c00741bf872e007c1a641b9833207d205fc0bf0af906c619b838e833b0e5c00f83bb12c100ce0b9815b047200ca0c8cc5f11a906261b68c31037e0ca420c836b11e905ee1c9816080530d5c01440cb8592209a05ac10f0195010605a8040829706ac04441118622010207bc43b04e9039e25584490ba903560f9881c819b007c00d89f0817b04344ce40b9802e006c4f540b582ee04b201ac01b0069025e25980968153067418d409783e6263463f817302b60904121887b03b2064429c81a88113006c03e40858676052a03dc10d006b01ec1bd4029835a0222006c01b008d000e005846f006a000c04b8b5f0052009c5bd80a9025607840698c35085a170c09740038006002c0148111006a0214224800d174a0e541d88a9a801b02d42378093183200340f080bd072a04aa006c10f085a00340cb40b5973e158c59640858006002c0138029006a10b4061808516da04ac0f08b6d032e06ac678835b1649000e088802717262d940148b99006a002c5b98449021e2e5c06a8002812f11245bc408588922daa023c0bf196100a605a8034804f009c2248034804f009c02380e7027e044401a800b16f235640148b6f01ee0212014c0d3085a10a44db829d022a09240144027808e04fc0888035085a002c6ac802701ee034c0728096804f04fc0058d5901ce011c08780b9170e009c00140b9827e039c023810f001635641d04047801604fc5b6847116d6039c0888b5f019a011c5b080f716d202e40bd4047827e2db45b5800b008e2a3a073c11116ce04fc5cf8035001611c45ba842d01cd04960cc81ab097d00a60148b768223111c01a40b5885a0d92046c12b01a6078461a812481030e541d8404782ce0bb430781410312054c12e8a1c806b002c0238035011a02045bd896f16ee0e5423880b48103044401a804701022dca088c00b006a02345bd8471008e2dbc08881b1072a35440dc41b18896014c5b94111806a002c0468047036204420dcc3f916ed06c65af8b6f16f60e545ba81b116ee0cd448b82c90aca116c57541b18946322a088c03516ea011c49d8b72811b023402340db8946179204fc20906da12b46188329067e027c48340cb82ae00f2006c1ab0019027e1f98038812f30d40884035808e105401a40838c1a041a040c4ad0ba90146257845d032d00d606d8051013e0c541e080470016032c5b08035170e2e0423880f31896024c60c84af164e202404b81ab0102020c1ab84f709e61c741c8878e8197011c04f8051001618ec06581b100160e5423884af01ca0fe44e040cb862a002c5b680c301962da206dc051013e0c54023800b01b600d45c38471038206e45c141c183822e1a0dcc3db15d9036e028809f008e002c06d81b100160e5423880b70c3e25840dc40db81b6070623880b70192187c63d8425012e0cbc1ab8501062e14cc29f851883730fe457a41b181322e8a0d7c8c9033b312c08041959852034a04fc051008e002c4a4819516ca2e642388b93013e31ca0cac051008e014e1b684ad00a5) (ReplayFast.packedGroup 6 0x324c098402d826204bc0a9813300f500460de801300be00b4004841f000a15f42b7861f00c2344c2368011169501862368b5680bf107c004802d00460014086857d0b0a226c14a80770c3e15bc030804d00be344c034407792e21a7416a83bd197a03da016c46f0012107c016846d000a043420f8b5500ee022c606895f1aa2302a04dc1310fba09aa042c46919c501ee420800480c302fc0024059818202a202ac0bd0009008e0568004803303ec02a80de800b06f4002400d80f604ba002c41f00c211b400c8059016a006c0048023002601340028bf51636057c60885d7095229840428d28800b018405a8059003611b40808599028e19742e08023009a107c00c809b002600140888447020618ec0528bfc800b016405a801b00c211b40028013001a107c011846907862c7c590847302e102d6236841f1341018620f846d13990166236841f00b2010408d405980b2107c03080b5002a010451440b5883e010454e4061809a008a02cc41f00320024011841f00822be45c38469173101063f781f112c606043eb8032806325c416a80408047107c02c40198046024400781050022006400e80b518110066048800f020a00240de8ad115022b7400f800303e20064254812501d1008e008800680332b7456b8ae1134229e454640118022003c00c810480230244008810508de003c604880b14b2011c00a8ad08023003c2378295054202440828c0913be011c21d8c09020a1f842be8d170b0a19340088297091210340998023006211fa00cc10f021a2792007c655054a041400789ad0122202c58c8a0d00320434573811d183223540158b22801f0a940828129021a02444058061181629a400c811d0b022d74007805d15c101860308129820a00244f089e70672066c04889df054a041400489e1079e271440589890032340c0a74061820a0434030846312be16ec0458c1906f62a32030c009020a2c6c60989e116ae066c08684630b82166c0308cfe824b04941bc412199920b1206dc44901b502360a9808c814328e400a8aae809b01f4050853b0099046e2368b7a822711b45214111883e2fec085c069008d041e61a8087821e095c0434105837a004a081c46d161d03be0ba815a81bf10f40cf80df105901ae077851100d6242a07ec3951192186c15b40c5888612bc0e78103033e03f406241038346079a06fc1790571032e1cd81f101be22a41bc8159019608cc07040fd836a07b40cb40eb86761312066c2d50299032e09c80fd02ea04a2061c0cd0392002a041ca8d035a2b8a024c2cb009101a6034808313dd017e022805e800300044cb40ad8fde07c40a9812f02662102046c46d011902960cd80ea814713e4622408f872a0014310861101960aea02bc057071d020e00b8a92807f0abc051803e80d3006c00a8a1e80bf2a5c00b89f2800300044c0405988da11bc4ef405388760a0a022c015144101061c981c4807f072c0bf82ae806b014c252403185c62962016c46f08da300a009c009083e004c5e0846d00b22d9402f8aa48027107c02c8045000600d40098031037e0bb40904013806a01640228003018600b40188105003e06fc1e78567020e046c08e8041007e0b9c17582e905da0cbc1ba83570b5615fc60c83c7117229c445a8991154e09ec3178113109a19bc14a85a711360bdc009808f014900d602c80450006030c018802d177e2a8c08889c70036191c01a86210226132c0308bba808b024402c804508da2bfc5b68aad176e0cdc00d81e8808b024402c8007015a011400d8aad14e22a841cc81b0808b02440168059151e2d844da8ae902ae0cdc0348b67088e356c03e402d805a01641568003034a2a7a020c01f01060702016c059005a2ec454f8b5f02060544633402d80b22ec4236802d0006017c551402d976201645af8399005a011416b8040805b2a7c5158b31005a2bea082caad13922efc29282ed02ae173432984970cde041424d8bc502161192090caa315420674538411195fa06c45d9410395f60cdc5d340b983e20d4c40f8cbe816702dc19a8c6d07f102b605c828b14390286312814905b609740bb80ac813f12a42af409d85c6202c0a4811104b9011616b854f028a011204bc1a1126902260f887d680fb01f43eb407f802e0402026c90b04ba0b6c0a4804c80af306c02b407d92160b6c12e8625029201ee109804c80b707841c980a6808b0b141eb804480b3258c3f7817302b621ec0b28c9c80a730d422f4039866e1092018c46f1a5500a6237846d17b1009e2368bce801306f402c80310012016402d8aa3004e105c1048acf132e2b345428a7703362ac40868590804f016c004841f15a2016401c8acf15462b2c558810f08da03fc2e788d51509002602c8031005201ec02c805b00a62ef401c841700122eec01389c7022600d2029c07b0052016c20f8bbf01c62cd2014c059006201ec20f805900b600e401484b50276107c6068c07021e071a014c059096a04ec02d805900f6107c01c841f00522d3c68c80b4805308240e1802700a60784014817b024101ee02c803100b604fc0e18bd90166009a018c2d50061016602c807d00f601fc0818aaa80ff01ec02c807d096a04fc03f8103158a175c0818ae308da028456d407f80f601f402c8103157101ee02c807d00fe025c03d8aac80ff016403d807d027e)) (q (ReplayFast.packedGroup 6 0x4bc09980f5033212ec429818e806f003c1ca8007003e183415e801500a6262a007c037000e107c58f800f161d00de20f8037003226b201bc007003e18341ca82bd14fe001c00f860d072a148c63d880303c200dc3eb8976806f001c086808d007900be64c89a8802f001c00481bd0026005c25780431351005e01780170c1a0e5415e8007037a004c4c584af008500be004800b000e107c58f8b1b001e2c3c04c8609164100b60de8013003300a4003400b80b2001e0058065000d002e0168009009a28f4005803f16e5002e0308c5b005a00640048bab00162c12006c2c5058600340964019883e00bc0a1812f025a10f401b8018805f00b40a1812f00d603345e48a3d03e20184016844116e500b6034805703e200b401c8c290c3e344c575858f005d015e03481870952015a034c09100d1002e4b1809f02662054005406980122f2403484e9174e00e40308c5b005e163c5b78963013e04cc422406981420042033cc1900610196067802e80b30164082404580220114159805d866e015202dc3351381015e02b800a800b00140434059800a062a02bc00501650156002805680a700140374043800a039201ac00502d900b6002845e804b00140aa401f800a04d200ec00501e5005e00280c88017001400b8b7706fa2f8c0048bdb0736002c003802f003a023c0058007005e00740048bdb002e2ddc1be8be3018206ba00bc00917b6002c0038397002e007c02c40178012002c0038bdb072e007c21d87d117c2010c59f400b80162f6c0488bcb062a107c5f180170182258c0a1802d1759005e03e8a3f16ee005c0058bdb0732024402c400b80fa28fc03983a705a62c1c02d8b76800f01540328025178e2c0c005819b000e2f52005c00500162f4c01a89ca801700945e380ed00ba2f5c4e58b030a9a2cf4197808b12060d6c30b823b0b2e002c03c84a903362f52012c1bd1752351c0298bd51606066c59e89cb02d633fc2ce85990b360b242df865d01ea03ac09980250a66333c51d40538caa01944e58005012618d407f8c5b17a60a74029811503aa129422c8bd5065e33dc0cc80a280cb06f45d44007800a272c581800917a212a407c805d17ae001c005c02f00122f4400d800b083e0de45ec8b3d03560192029c4b7000a2f5419a805280c3001407f405d967a11244e58ba9095e1a0c06d8bd317aa29e4581405580122f42029c1d517a500fe00b8010807b001401e4031800a024a017ca7300622abc0178ab100122acc19b8055005e2ac40048ab300622abc19b837d079e2a42018c03f002a29cc002800915660ce40188ab5005e2ac40298ab9030a0f6c2128199072e2aec0fa8a9080a700245598339006200bc5588993156a12bc5418a79079e004c5488443039e06640b580cb13d900c60178ab100ba00c2017c091005e2aba01fc4a9007e014c558403f80122acc2eb807505aa00fc197834700da036c299853915222ae42988aba80a712a402580091566018455d843f095229cc55a8407084a316c197899301f2004c08f84a5022a014c0384061800a10fc2548009156616f404a80e70a720cbc0558c9b071e0e5c548405f800a034a018c99314e62ae421a80091566017c55880cd0062004a02fc009156629cc541833906b6240c1c38617047606ac2cb81d11a1e327202eca73000a00245598a831326017421a84b7079e2a4402f808f02d606e455d405f895e27b406280b880bb0024559833914e501562128aba8073001405b402f80122acc5398337000a002402b8ab2805b00146294029800a0372013c0e10a26025a011c005037a004c07280d3020e266a00ac005083e2b8400a802315b210d40138009054a212c2a6844715aa05bc164832f11ea0b9c07e4023800a008c0148119002900a60028027050227da013c0211599008e55b818b002500860488015800a2b0c0048ad5016e15bc30f80150012107c5708ac315aa00e453e4015959a344c53e4011800e0016237841f000a02440208005009a004458480270236044c00b8009010900160028011005100160088b3d000a2c0c0458cad06fa28ec00580d500fe02ec0cc8020802311bc2368015083e004458c4015805a35440268005020a0244004810d08da00bc1bd85cf020a00142be841f0306008c0918055002a293a011c105083e008c5cc4055820a107c0918015078629a2017c41f00222a02016c02d009a08ac0338105083e00bc23680550106055c03d8133025a01a4111846d01b20014082810d083e00440a9822d01a201ec2a3815b040206ec0ae817900be1dec3fe85570aea176409b805d1501017e111846d01b20014082810d083e154424283ed0be215d43bc86870bb2150c09b81ad00ba2a3202ac02d000a0414086841f00aa04cc096822d00d2151c0ad825302f206dc3f484850fd500be016805f020a002420f806100ee00bc0528069025a04cc03d8005020a043420f846d02ae2a34571819115ad02960028105021a1f2424284930f8e1efc24f811680ef00b402f8105000a0434163821900ee1f2424887c2805b00b4082407788da041420f801100d204b4099807b02ae2a02034c22d01dd018602f80050456041408681bd023e1f843e38061090e1f0a030c005020a04340de811f0456017c3f087c7083e00bc24287c880bf017c16382f307fe035a02fc0af07ea) (q (ReplayFast.packedGroup 4 0x305a005c015025e0784003809100120074005804d0952012c31d828f058e0e4c0118017008a003a00bc017000d0056003841f00120074031800b026604f400f809b0262090c00c818d0bae005421c80270a7611e4090401580be30d440a80f1002a043c0128b9a8033018c00f809b048604f404b81330122002400e800b000e0184014801118b6006400d8848803f04f40de812702b621ec0b2818e803b018c026896303e200cc3f74019937a01744dc4017803605840538047142d003e003810b1701002e007800b037a004c00c89a68017001c0de80130016017c0188c351832326400b801d131626ac07189a2803b107c57c8007083e00945404017800e107c0188c1912c61fbc0f88153003a16dc00b8ae6803b001c0de8013001600c460c805f186a32644d5401782e6054c0a082e7058600ec6aa80b0801712bc0c381e10846005c0058007083e007458f8af30732007c2d58ae5018e29ea00ec007095e061c0f28423002e06f420f8609005600740188c4b183200bc0d481a7035604240108a8114ea0cd42658a6e805f11140d9850300a1005e00481bd002e004a007c009037a004c00780178062306402f8c35005e001a007c1bd0026002c00b800f072a00dc003803118320074334805f186a007c63d8c991356150409583df03c2) (ReplayFast.packedGroup 3 0x240018005000e06f40008bb5157e055c01a89d0800b002c01680030002273c0168003083e00044ca808113a9000e04e80410016030c0084001805a002400080391332002c29289d68003000c04480390016107c00085250019000e00381bd001e12bc002801300060154025805a8027001c0de800f095e001401c858f0aba25d469c804b047d003e00380390c3e018420f800f004a268426583371315003e003898f1386013c4d7400580be30d40de8013000a00e4011858f137d00364ba80491341002e0de8013000e018c20f81bd002a04b4097815303d6056c1298179001600340d4882b08fa10ac0c981ab00ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19461 : (runProg 6 (evenMask 217) (s19461,get4 s19461 0) p19461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h67 h69 h74 h85 h89 h99 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s19461 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5520,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1530 32),(R Z6903 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2437 112),Z7801,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3633⟩,⟨⟨Z522,(R Z6006 u68 68),Z522,Z522⟩,⟨(R u99 Z1797 99),(R (R Z7052 u71 71) u74 74),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u118 (R Z2784 u117 117) 118),Z3874⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6318,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u112 Z2058 112),(R (R Z7217 u74 74) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3080,Z4299⟩,⟨⟨(R u96 Z1244 96),(R Z6723 u68 68),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2273 112),Z7447,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3352,Z4831⟩⟩,⟨⟨⟨Z247,Z5571,Z247,Z247⟩,⟨(R u32 Z1574 32),Z6939,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2485 112),Z3706⟩,⟨⟨Z633,Z6076,Z633,Z633⟩,⟨(R u99 Z1845 99),(R Z7085 u71 71),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R Z2891 u119 119),Z4021⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z6392,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨Z2115,(R Z7291 u74 74),Z2115,Z2115⟩,Z3137,Z4411⟩,⟨⟨(R u89 Z1337 89),(R (R Z6747 u68 68) u71 71),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2327,Z7486,Z2327,Z2327⟩,Z3427,Z5001⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5704,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1643 96),(R Z6969 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2557 113),Z3771⟩,⟨⟨(R Z718 u74 74),(R (R Z6120 u71 71) u83 83),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7131 u71 71),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2967 u50 50) u57 57),Z4117⟩,⟨⟨(R u85 Z1127 85),Z6542,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2165,(R (R Z7330 u75 75) u83 83),Z2165,Z2165⟩,(R u55 Z3222 55),Z4579⟩,⟨⟨(R u32 Z1420 32),(R Z6790 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2346,Z7551,Z2346,Z2346⟩,Z3495,Z5196⟩⟩,⟨⟨⟨Z377,Z5859,Z377,Z377⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7021,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2675,Z3850⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6202 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 Z1967 118),(R Z7171 u71 71),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R (R Z3021 u51 51) u57 57),Z4223⟩,⟨⟨(R u32 Z1206 32),Z6632,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2212,Z7401,Z2212,Z2212⟩,Z3317,Z4697⟩,⟨⟨Z1466,(R Z6868 u68 68),Z1466,Z1466⟩,⟨(R u112 Z2389 112),(R Z7630 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3542,Z5339⟩⟩⟩,⟨⟨⟨⟨Z159,Z5541,Z159,Z159⟩,⟨(R u32 Z1534 32),(R Z6914 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2473 112),Z7807,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3656⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6032 u71 71),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u99 (R u67 Z1801 67) 99),(R (R Z7065 u71 71) u75 75),(R u99 (R u67 Z1801 67) 99),(R u99 (R u67 Z1801 67) 99)⟩,(R u55 Z2791 55),Z3881⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6328,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u112 Z2067 112),(R (R Z7226 u74 74) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3103,Z4339⟩,⟨⟨(R u89 Z1284 89),(R Z6730 u68 68),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2280 112),Z7461,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3372,Z4903⟩⟩,⟨⟨⟨Z262,Z5580,Z262,Z262⟩,⟨(R u32 Z1582 32),Z6945,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2506 113),Z3724⟩,⟨⟨(R Z644 u9 9),Z6100,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u99 Z1852 99),(R Z7092 u71 71),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u113 (R u89 Z2928 89) 113),Z4039⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6412 u83 83),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7299 u75 75),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z3152 u117 117),Z4443⟩,⟨⟨(R Z1359 u74 74),(R (R Z6757 u68 68) u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2332,(R Z7493 u83 83),Z2332,Z2332⟩,Z3443,Z5053⟩⟩,⟨⟨⟨Z308,Z5782,Z308,Z308⟩,⟨(R u96 Z1647 96),Z6995,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 (R u99 Z2615 99) 113),Z3794⟩,⟨⟨Z735,(R Z6140 u71 71),Z735,Z735⟩,⟨Z1924,(R Z7145 u71 71),Z1924,Z1924⟩,Z2988,Z4159⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z6560,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2179,(R Z7356 u75 75),Z2179,Z2179⟩,Z3260,Z4621⟩,⟨⟨(R u32 Z1431 32),(R Z6805 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2360 48),(R Z7590 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3501,Z5207⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z5954 u68 68),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1723,Z7035,Z1723,Z1723⟩,Z2679,Z3855⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6238 u75 75),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u55 Z1980 55),(R Z7188 u74 74),(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z3043,Z4233⟩,⟨⟨(R u32 Z1215 32),Z6652,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u99 Z2226 99),Z7408,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3321,Z4717⟩,⟨⟨(R u85 Z1500 85),(R Z6886 u71 71),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2408 48),Z7745,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3574,Z5359⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5559,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1548 96),(R (R Z6919 u75 75) u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2477 112),Z7822,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3670⟩,⟨⟨Z590,Z6044,Z590,Z590⟩,⟨(R u99 (R u67 Z1811 67) 99),(R (R Z7069 u71 71) u83 83),(R u99 (R u67 Z1811 67) 99),(R u99 (R u67 Z1811 67) 99)⟩,(R u55 Z2801 55),Z3983⟩,⟨⟨Z997,Z6346,Z997,Z997⟩,⟨(R u112 Z2074 112),(R Z7265 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3108,Z4383⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R (R Z6734 u68 68) u71 71),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2287 112),Z7467,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3385,Z4936⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5597,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1602 96),Z6953,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u118 (R u113 Z2549 113) 118),Z3759⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6110 u71 71),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1880,(R (R Z7099 u71 71) u83 83),Z1880,Z1880⟩,(R u113 Z2936 113),Z4055⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z6426 u83 83),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2138,(R (R Z7307 u75 75) u83 83),Z2138,Z2138⟩,(R Z3157 u117 117),Z4509⟩,⟨⟨(R Z1382 u25 25),(R (R Z6765 u68 68) u75 75),(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2338,(R Z7500 u83 83),Z2338,Z2338⟩,Z3458,Z5124⟩⟩,⟨⟨⟨Z320,Z5791,Z320,Z320⟩,⟨(R u96 Z1651 96),Z7009,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2647,Z3823⟩,⟨⟨(R (R Z771 u71 71) u75 75),(R Z6148 u71 71),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u118 Z1953 118),(R Z7151 u71 71),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2996,Z4191⟩,⟨⟨(R u118 Z1140 118),Z6568,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2186 u74 74),(R Z7374 u75 75),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u48 (R u32 Z3274 32) 48),Z4639⟩,⟨⟨(R u96 Z1445 96),(R Z6841 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2375 112),(R Z7605 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3510,Z5287⟩⟩,⟨⟨⟨Z475,(R (R Z5962 u68 68) u74 74),Z475,Z475⟩,⟨Z1749,(R (R Z7039 u71 71) u74 74),Z1749,Z1749⟩,(R u49 Z2698 49),Z3860⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z6266 u75 75),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u99 Z2004 99),(R Z7195 u74 74),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3048,Z4245⟩,⟨⟨(R u32 Z1221 32),Z6708,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2238 u75 75),(R Z7415 u83 83),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3325,Z4744⟩,⟨⟨(R u89 (R u85 Z1509 85) 89),(R Z6893 u71 71),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2429 112),Z7751,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3614,Z5399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5567,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1559 96),(R Z6929 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2481 112),Z3699⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z6062,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1831,(R Z7079 u71 71),Z1831,Z1831⟩,(R u55 (R Z2813 u51 51) 55),Z4003⟩,⟨⟨Z1028,Z6364,Z1028,Z1028⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7271 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3126 u57 57),Z4399⟩,⟨⟨Z1307,(R (R Z6741 u68 68) u71 71),Z1307,Z1307⟩,⟨Z2314,Z7473,Z2314,Z2314⟩,Z3417,Z4946⟩⟩,⟨⟨⟨Z289,Z5636,Z289,Z289⟩,⟨(R u96 Z1606 96),(R Z6961 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 (R u113 Z2553 113) 118),Z3764⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6115 u71 71),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1894,(R (R Z7105 u71 71) u83 83),Z1894,Z1894⟩,Z2958,Z4093⟩,⟨⟨(R u85 Z1122 85),(R Z6446 u83 83),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2146,(R Z7318 u75 75),Z2146,Z2146⟩,(R u118 Z3189 118),Z4559⟩,⟨⟨Z1413,(R Z6783 u68 68),Z1413,Z1413⟩,⟨Z2342,Z7539,Z2342,Z2342⟩,Z3488,Z5175⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5834,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1655 96),Z7015,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2652 u50 50) u51 51),Z3842⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6168 u71 71),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u118 Z1958 118),(R Z7160 u71 71),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3006,Z4207⟩,⟨⟨(R Z1169 u21 21),Z6620,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2199,(R Z7386 u75 75),Z2199,Z2199⟩,(R u112 (R u96 Z3300 96) 112),Z4671⟩,⟨⟨(R u96 Z1452 96),(R Z6857 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2385 112),(R Z7611 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3531,Z5332⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z5978 u68 68) u83 83),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7046 u71 71) u74 74),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u118 Z2780 118),Z3868⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6290 u75 75),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u48 Z2035 48),(R Z7201 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3052,Z4259⟩,⟨⟨(R u96 Z1236 96),(R (R Z6715 u68 68) u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2254 48),(R Z7421 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3331,Z4795⟩,⟨⟨Z1519,(R Z6899 u71 71),Z1519,Z1519⟩,⟨(R u112 Z2433 112),Z7757,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3618,Z5411⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5526,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1531 32),(R (R Z6904 u74 74) u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2462 48),Z7802,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3637⟩,⟨⟨Z531,(R Z6008 u68 68),Z531,Z531⟩,⟨(R u99 (R u67 Z1798 67) 99),(R (R (R Z7055 u71 71) u75 75) u83 83),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,(R u118 (R Z2785 u117 117) 118),Z3875⟩,⟨⟨(R Z958 u51 51),Z6320,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u112 Z2061 112),(R (R Z7219 u74 74) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3087,Z4303⟩,⟨⟨(R u96 Z1245 96),(R Z6724 u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2274 112),Z7450,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3355,Z4848⟩⟩,⟨⟨⟨Z250,Z5574,Z250,Z250⟩,⟨(R u32 Z1578 32),Z6940,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2487 112),Z3715⟩,⟨⟨(R Z639 u9 9),Z6092,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u99 Z1846 99),(R Z7087 u71 71),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u113 Z2921 113),Z4027⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z6396,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z2121,(R Z7292 u74 74),Z2121,Z2121⟩,Z3138,Z4415⟩,⟨⟨(R u89 Z1338 89),(R (R (R Z6748 u68 68) u74 74) u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2328,Z7487,Z2328,Z2328⟩,Z3428,Z5022⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5706,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1644 96),(R Z6970 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2558 113),Z3773⟩,⟨⟨(R Z720 u74 74),(R Z6130 u71 71),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7134 u71 71),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R (R Z2970 u50 50) u57 57),Z4119⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z6543,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2167,(R (R Z7331 u75 75) u83 83),Z2167,Z2167⟩,Z3234,Z4587⟩,⟨⟨(R u32 Z1424 32),(R Z6791 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2347,Z7554,Z2347,Z2347⟩,Z3496,Z5200⟩⟩,⟨⟨⟨Z379,Z5867,Z379,Z379⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7025,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2676,Z3852⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6208 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u118 Z1969 118),(R Z7172 u71 71),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R (R Z3023 u51 51) u57 57),Z4225⟩,⟨⟨(R u32 Z1209 32),Z6644,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u99 Z2217 99),Z7403,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3318,Z4701⟩,⟨⟨(R (R Z1487 u21 21) u25 25),(R Z6871 u68 68),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2390 112),(R Z7631 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3563,Z5345⟩⟩⟩,⟨⟨⟨⟨Z160,Z5544,Z160,Z160⟩,⟨(R u32 Z1535 32),(R Z6915 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2474 112),Z7816,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3661⟩,⟨⟨Z567,(R Z6034 u74 74),Z567,Z567⟩,⟨(R u99 Z1808 99),(R (R Z7066 u71 71) u75 75),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u55 Z2795 55),Z3975⟩,⟨⟨Z989,Z6340,Z989,Z989⟩,⟨(R u112 Z2070 112),(R Z7249 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3104,Z4341⟩,⟨⟨(R u89 Z1287 89),(R (R (R Z6731 u68 68) u71 71) u74 74),(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2281 112),Z7462,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3373,Z4905⟩⟩,⟨⟨⟨Z263,Z5581,Z263,Z263⟩,⟨(R u96 Z1599 96),(R Z6946 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2508 113),Z3733⟩,⟨⟨Z648,(R (R Z6102 u71 71) u74 74),Z648,Z648⟩,⟨(R Z1870 u68 68),(R Z7093 u71 71),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u113 Z2930 113),Z4045⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6420 u83 83),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7300 u75 75),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3153 u117 117),Z4449⟩,⟨⟨Z1360,(R (R Z6762 u68 68) u74 74),Z1360,Z1360⟩,⟨Z2333,(R Z7494 u83 83),Z2333,Z2333⟩,Z3445,Z5056⟩⟩,⟨⟨⟨Z309,Z5785,Z309,Z309⟩,⟨(R u96 Z1648 96),Z6998,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2628,Z3799⟩,⟨⟨Z742,(R Z6142 u71 71),Z742,Z742⟩,⟨Z1931,(R Z7146 u71 71),Z1931,Z1931⟩,Z2991,Z4161⟩,⟨⟨Z1133,Z6562,Z1133,Z1133⟩,⟨Z2183,(R Z7361 u75 75),Z2183,Z2183⟩,(R Z3261 u119 119),Z4627⟩,⟨⟨(R u32 Z1432 32),(R (R Z6810 u68 68) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2361 48),(R Z7594 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3503,Z5230⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R Z5955 u68 68),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R (R Z1735 u2 2) u50 50),Z7036,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,Z2680,Z3856⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6242 u75 75) u83 83),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u55 Z1991 55),(R (R Z7189 u74 74) u83 83),(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z3044,Z4237⟩,⟨⟨(R u32 Z1216 32),Z6664,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2227,Z7409,Z2227,Z2227⟩,Z3322,Z4719⟩,⟨⟨(R u89 (R u85 Z1503 85) 89),(R Z6887 u71 71),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2410 48),Z7746,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3575,Z5362⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5561,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1549 96),(R Z6922 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2478 112),Z7831,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3675⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u75 75),Z6046,(R (R (R Z613 u68 68) u74 74) u75 75),(R (R (R Z613 u68 68) u74 74) u75 75)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z7072 u71 71),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u55 Z2802 55),Z3987⟩,⟨⟨Z999,(R Z6350 u83 83),Z999,Z999⟩,⟨(R u112 Z2076 112),(R Z7266 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3109,Z4387⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2295,Z7468,Z2295,Z2295⟩,Z3388,Z4939⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5610,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1603 96),Z6956,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2550 113),Z3760⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6112 u71 71),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1881,(R (R Z7100 u71 71) u83 83),Z1881,Z1881⟩,(R u113 (R u89 Z2937 89) 113),Z4059⟩,⟨⟨Z1095,(R Z6428 u83 83),Z1095,Z1095⟩,⟨Z2141,(R Z7310 u75 75),Z2141,Z2141⟩,Z3158,Z4511⟩,⟨⟨(R u89 Z1390 89),(R (R Z6771 u68 68) u75 75),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2339,Z7523,Z2339,Z2339⟩,Z3460,Z5125⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5831,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1652 96),Z7010,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2648,Z3824⟩,⟨⟨(R (R Z772 u71 71) u75 75),(R Z6160 u71 71),(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨Z1954,(R Z7152 u71 71),Z1954,Z1954⟩,Z2997,Z4195⟩,⟨⟨Z1148,Z6602,Z1148,Z1148⟩,⟨(R Z2187 u74 74),(R Z7375 u75 75),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u48 (R u32 Z3280 32) 48),Z4645⟩,⟨⟨(R u96 Z1446 96),(R Z6842 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2376 112),(R Z7606 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3512,Z5309⟩⟩,⟨⟨⟨Z478,(R (R Z5966 u68 68) u75 75),Z478,Z478⟩,⟨Z1752,(R (R (R Z7040 u71 71) u74 74) u83 83),Z1752,Z1752⟩,(R u118 Z2773 118),Z3861⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z6270 u75 75),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u99 Z2014 99),(R Z7196 u74 74),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z3049,Z4247⟩,⟨⟨(R u96 Z1229 96),Z6712,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2242,(R Z7416 u83 83),Z2242,Z2242⟩,Z3326,Z4761⟩,⟨⟨(R u89 (R u85 Z1510 85) 89),(R Z6894 u71 71),(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2430 112),Z7752,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3615,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z5568,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1560 96),(R Z6930 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2482 112),Z3701⟩,⟨⟨Z618,Z6064,Z618,Z618⟩,⟨Z1833,(R Z7080 u71 71),Z1833,Z1833⟩,Z2840,Z4011⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z6372,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7277 u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R Z3130 u57 57),Z4401⟩,⟨⟨Z1327,(R (R Z6742 u68 68) u71 71),Z1327,Z1327⟩,⟨Z2315,Z7476,Z2315,Z2315⟩,Z3418,Z4984⟩⟩,⟨⟨⟨Z293,Z5637,Z293,Z293⟩,⟨(R u96 Z1607 96),(R Z6963 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u118 (R u113 Z2554 113) 118),Z3765⟩,⟨⟨Z676,(R Z6116 u71 71),Z676,Z676⟩,⟨Z1896,(R (R Z7106 u71 71) u83 83),Z1896,Z1896⟩,Z2959,Z4101⟩,⟨⟨(R u85 Z1124 85),(R Z6448 u83 83),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2156,(R Z7319 u75 75),Z2156,Z2156⟩,(R u118 Z3201 118),Z4567⟩,⟨⟨(R u32 Z1414 32),(R Z6785 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2343,Z7540,Z2343,Z2343⟩,Z3489,Z5176⟩⟩,⟨⟨⟨Z353,Z5836,Z353,Z353⟩,⟨(R u96 Z1656 96),Z7016,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2664,Z3847⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6170 u74 74) u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u118 Z1960 118),(R Z7161 u71 71),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3009,Z4209⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z6624,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨Z2205,(R Z7387 u75 75),Z2205,Z2205⟩,(R u112 (R u96 Z3306 96) 112),Z4673⟩,⟨⟨(R u96 Z1456 96),(R Z6860 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2386 112),(R Z7615 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3533,Z5333⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z5980 u68 68) u83 83),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7047 u71 71) u74 74),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u118 (R Z2781 u117 117) 118),Z3869⟩,⟨⟨(R Z931 u81 81),(R Z6298 u83 83),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u48 Z2041 48),(R (R Z7202 u74 74) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3054,Z4275⟩,⟨⟨(R u96 Z1238 96),(R Z6717 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2259 48),(R Z7422 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3333,Z4798⟩,⟨⟨(R u32 Z1521 32),(R Z6900 u71 71),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2434 112),Z7758,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3619,Z5412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5529,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R Z6907 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2471 48),Z7805,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3639⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6020 u68 68),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u99 Z1799 99),(R (R Z7060 u71 71) u75 75),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u55 Z2789 55),Z3877⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6322,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u112 Z2064 112),(R (R Z7220 u74 74) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3099,Z4311⟩,⟨⟨(R u96 Z1247 96),(R Z6728 u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2275 112),Z7451,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3357,Z4878⟩⟩,⟨⟨⟨Z257,Z5576,Z257,Z257⟩,⟨(R u32 Z1580 32),Z6943,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u49 Z2501 49),Z3719⟩,⟨⟨(R Z640 u9 9),Z6096,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u99 Z1847 99),(R Z7088 u71 71),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u113 Z2924 113),Z4029⟩,⟨⟨(R Z1041 u68 68),Z6398,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z2130 u97 97),(R Z7293 u75 75),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3141,Z4417⟩,⟨⟨(R u89 Z1340 89),(R (R Z6749 u68 68) u74 74),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2329,Z7488,Z2329,Z2329⟩,Z3430,Z5039⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5707,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1645 96),Z6993,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2603 113),Z3774⟩,⟨⟨Z721,(R Z6132 u71 71),Z721,Z721⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7135 u71 71),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R (R Z2971 u50 50) u57 57),Z4123⟩,⟨⟨(R u85 Z1129 85),Z6548,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2170,(R Z7354 u75 75),Z2170,Z2170⟩,(R Z3258 u119 119),Z4601⟩,⟨⟨(R u32 Z1426 32),(R Z6792 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2350 48),Z7556,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3498,Z5202⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5870,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7026,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2677,Z3853⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6224 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1972,(R (R Z7182 u74 74) u75 75),Z1972,Z1972⟩,(R (R Z3025 u51 51) u57 57),Z4227⟩,⟨⟨(R u32 Z1210 32),Z6648,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2218,Z7404,Z2218,Z2218⟩,Z3319,Z4705⟩,⟨⟨(R u89 (R u85 Z1497 85) 89),(R Z6873 u68 68),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2401,Z7741,Z2401,Z2401⟩,Z3564,Z5356⟩⟩⟩,⟨⟨⟨⟨Z161,Z5547,Z161,Z161⟩,⟨(R u96 Z1546 96),(R Z6916 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2475 112),Z7817,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3665⟩,⟨⟨Z573,(R Z6038 u75 75),Z573,Z573⟩,⟨(R u99 (R u67 Z1809 67) 99),(R (R Z7067 u71 71) u75 75),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,(R u55 Z2796 55),Z3979⟩,⟨⟨Z992,Z6342,Z992,Z992⟩,⟨(R u112 Z2071 112),(R Z7255 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105,Z4349⟩,⟨⟨(R u89 Z1293 89),(R (R (R Z6732 u68 68) u71 71) u75 75),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2285 112),Z7465,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3375,Z4921⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5585,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1600 96),Z6949,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2512 113),Z3756⟩,⟨⟨Z654,(R (R Z6106 u71 71) u75 75),Z654,Z654⟩,⟨Z1871,(R Z7094 u71 71),Z1871,Z1871⟩,(R u113 Z2933 113),Z4047⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z6422 u83 83),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7301 u75 75),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z3155 u117 117),Z4485⟩,⟨⟨Z1380,(R (R Z6763 u68 68) u74 74),Z1380,Z1380⟩,⟨Z2334,(R Z7498 u83 83),Z2334,Z2334⟩,Z3446,Z5075⟩⟩,⟨⟨⟨Z310,Z5787,Z310,Z310⟩,⟨(R u96 Z1649 96),Z6999,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2645,Z3800⟩,⟨⟨Z747,(R Z6144 u71 71),Z747,Z747⟩,⟨(R Z1945 u54 54),(R Z7149 u71 71),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z2993,Z4169⟩,⟨⟨(R u118 Z1134 118),Z6564,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2184 u74 74),(R Z7370 u75 75),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R Z3262 u119 119),Z4629⟩,⟨⟨(R u96 Z1440 96),(R (R Z6817 u68 68) u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2362 48),(R Z7595 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3505,Z5231⟩⟩,⟨⟨⟨Z471,(R (R Z5958 u68 68) u71 71),Z471,Z471⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R Z7037 u71 71) u74 74) u75 75),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u55 (R u49 Z2692 49) 55),Z3857⟩,⟨⟨Z883,(R Z6254 u75 75),Z883,Z883⟩,⟨(R u55 Z1993 55),(R Z7192 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3046,Z4239⟩,⟨⟨(R u32 Z1218 32),Z6668,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u99 Z2229 99),Z7410,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3323,Z4725⟩,⟨⟨(R u89 Z1504 89),(R (R Z6888 u71 71) u83 83),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2411 48),Z7747,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3591,Z5381⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5562,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1556 96),(R Z6925 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2479 112),Z7852,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3680⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z6048,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1818,(R Z7074 u71 71),Z1818,Z1818⟩,(R u55 Z2807 55),Z3993⟩,⟨⟨Z1005,(R Z6352 u83 83),Z1005,Z1005⟩,⟨Z2083,(R Z7269 u74 74),Z2083,Z2083⟩,Z3115,Z4389⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R (R Z6738 u68 68) u71 71),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2312,Z7471,Z2312,Z2312⟩,Z3397,Z4940⟩⟩,⟨⟨⟨Z287,Z5618,Z287,Z287⟩,⟨(R u96 Z1604 96),Z6957,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2551 113),Z3761⟩,⟨⟨(R Z668 u69 69),(R Z6113 u71 71),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1891,(R (R Z7101 u71 71) u83 83),Z1891,Z1891⟩,(R u113 (R u89 Z2939 89) 113),Z4067⟩,⟨⟨(R Z1116 u21 21),(R Z6440 u83 83),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2144,(R Z7312 u75 75),Z2144,Z2144⟩,(R Z3182 u54 54),Z4533⟩,⟨⟨(R u89 Z1399 89),(R Z6779 u68 68),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2340,Z7524,Z2340,Z2340⟩,Z3463,Z5137⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5832,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1653 96),Z7013,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2650 u50 50) u51 51),Z3828⟩,⟨⟨(R Z774 u71 71),(R Z6164 u71 71),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u118 Z1956 118),(R Z7155 u71 71),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2999,Z4197⟩,⟨⟨(R u55 Z1155 55),Z6604,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2188 u74 74),(R Z7376 u75 75),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u48 (R u32 Z3283 32) 48),Z4647⟩,⟨⟨(R u96 Z1450 96),(R Z6847 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2377 112),(R Z7609 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3527,Z5312⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),(R Z5970 u68 68),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1759 u97 97),(R (R Z7043 u71 71) u74 74),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u118 Z2776 118),Z3866⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z6272 u75 75),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z2027 u71 71) u119 119),(R Z7199 u74 74),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,Z3050,Z4249⟩,⟨⟨(R u96 Z1232 96),(R (R Z6713 u68 68) u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2243 48),(R Z7417 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3327,Z4779⟩,⟨⟨(R u89 Z1511 89),(R Z6895 u71 71),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2431 112),Z7753,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3616,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z5569,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1561 96),Z6932,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2483 112),Z3703⟩,⟨⟨Z621,Z6070,Z621,Z621⟩,⟨Z1834,(R Z7081 u71 71),Z1834,Z1834⟩,(R Z2866 u54 54),Z4017⟩,⟨⟨(R Z1037 u83 83),Z6378,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7280 u74 74),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3131 u57 57),Z4405⟩,⟨⟨(R Z1330 u25 25),(R (R Z6745 u68 68) u71 71),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2319,Z7477,Z2319,Z2319⟩,Z3420,Z4988⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5671,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1608 96),(R Z6964 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 (R u113 Z2555 113) 118),Z3767⟩,⟨⟨Z694,(R (R Z6118 u71 71) u83 83),Z694,Z694⟩,⟨Z1897,(R Z7129 u71 71),Z1897,Z1897⟩,Z2962,Z4107⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z6538,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2158,(R (R Z7324 u75 75) u83 83),Z2158,Z2158⟩,Z3207,Z4569⟩,⟨⟨(R u32 Z1418 32),(R Z6786 u68 68),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2344,Z7544,Z2344,Z2344⟩,Z3491,Z5190⟩⟩,⟨⟨⟨Z354,Z5837,Z354,Z354⟩,⟨(R u96 Z1657 96),Z7019,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2668,Z3848⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6182 u74 74) u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1962 118),(R Z7162 u71 71),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3018,Z4219⟩,⟨⟨Z1201,Z6626,Z1201,Z1201⟩,⟨Z2208,(R Z7396 u75 75),Z2208,Z2208⟩,(R u112 (R u96 Z3309 96) 112),Z4689⟩,⟨⟨(R u96 Z1457 96),(R Z6861 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2387 112),(R Z7617 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3536,Z5336⟩⟩,⟨⟨⟨Z518,(R Z5992 u68 68),Z518,Z518⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7050 u71 71) u74 74),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u118 (R Z2782 u117 117) 118),Z3870⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6310,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u48 Z2047 48),(R Z7207 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3075,Z4283⟩,⟨⟨(R u96 Z1241 96),(R (R Z6718 u68 68) u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2261 48),Z7445,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3339,Z4821⟩,⟨⟨(R u32 Z1522 32),(R (R Z6901 u74 74) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2435 112),Z7767,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3620,Z5414⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5531,Z158,Z158⟩,⟨(R u32 Z1533 32),(R Z6910 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2472 112),Z7806,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3641⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6030 u71 71),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u99 (R u67 Z1800 67) 99),(R (R Z7062 u71 71) u75 75),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,(R u55 Z2790 55),Z3880⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6324,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u112 Z2065 112),(R (R Z7224 u74 74) u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3101,Z4323⟩,⟨⟨(R u89 Z1281 89),(R Z6729 u68 68),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2279 112),Z7452,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3359,Z4900⟩⟩,⟨⟨⟨Z261,Z5577,Z261,Z261⟩,⟨(R u32 Z1581 32),Z6944,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3721⟩,⟨⟨(R Z643 u9 9),Z6098,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u99 Z1850 99),(R Z7089 u71 71),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u113 Z2927 113),Z4035⟩,⟨⟨(R u85 Z1070 85),Z6400,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7297 u75 75),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3147,Z4419⟩,⟨⟨(R u89 Z1342 89),(R (R Z6756 u68 68) u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2330,(R Z7491 u83 83),Z2330,Z2330⟩,Z3434,Z5040⟩⟩,⟨⟨⟨Z302,Z5770,Z302,Z302⟩,⟨(R u96 Z1646 96),Z6994,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 (R u99 Z2604 99) 113),Z3793⟩,⟨⟨(R Z723 u74 74),(R Z6138 u71 71),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7136 u71 71),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2986,Z4139⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z6558,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2176,(R Z7355 u75 75),Z2176,Z2176⟩,(R Z3259 u119 119),Z4619⟩,⟨⟨(R u32 Z1430 32),(R Z6798 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2359 48),(R Z7589 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3500,Z5204⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),(R Z5953 u68 68),(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨Z1712,Z7034,Z1712,Z1712⟩,Z2678,Z3854⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6234 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1977,(R (R Z7187 u74 74) u75 75),Z1977,Z1977⟩,Z3035,Z4231⟩,⟨⟨(R u32 Z1212 32),Z6650,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u99 Z2223 99),Z7405,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3320,Z4711⟩,⟨⟨(R u89 Z1498 89),(R Z6882 u68 68),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2407 48),Z7742,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3572,Z5357⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5548,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1547 96),(R Z6918 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2476 112),Z7820,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3668⟩,⟨⟨Z588,Z6042,Z588,Z588⟩,⟨(R u99 (R u67 Z1810 67) 99),(R Z7068 u71 71),(R u99 (R u67 Z1810 67) 99),(R u99 (R u67 Z1810 67) 99)⟩,(R u55 Z2797 55),Z3981⟩,⟨⟨Z993,Z6344,Z993,Z993⟩,⟨(R u112 Z2073 112),(R Z7256 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3107,Z4375⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z6733 u68 68) u71 71),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2286 112),Z7466,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3384,Z4932⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5586,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1601 96),Z6952,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3758⟩,⟨⟨Z660,(R (R Z6108 u71 71) u75 75),Z660,Z660⟩,⟨Z1879,(R (R Z7097 u71 71) u83 83),Z1879,Z1879⟩,(R u113 (R u89 Z2934 89) 113),Z4049⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z6424 u83 83),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2136,(R Z7306 u75 75),Z2136,Z2136⟩,(R Z3156 u117 117),Z4493⟩,⟨⟨(R Z1381 u25 25),(R (R Z6764 u68 68) u75 75),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2336,(R Z7499 u83 83),Z2336,Z2336⟩,Z3447,Z5120⟩⟩,⟨⟨⟨Z314,Z5788,Z314,Z314⟩,⟨(R u96 Z1650 96),Z7000,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2646,Z3821⟩,⟨⟨Z749,(R Z6146 u71 71),Z749,Z749⟩,⟨Z1951,(R Z7150 u71 71),Z1951,Z1951⟩,Z2994,Z4187⟩,⟨⟨Z1138,Z6566,Z1138,Z1138⟩,⟨(R Z2185 u74 74),(R Z7371 u75 75),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3264,Z4633⟩,⟨⟨(R u96 Z1444 96),(R Z6840 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2364 48),(R Z7596 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3506,Z5240⟩⟩,⟨⟨⟨Z472,(R (R Z5960 u68 68) u71 71),Z472,Z472⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7038 u71 71) u74 74),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u55 (R u49 Z2693 49) 55),Z3859⟩,⟨⟨(R Z904 u2 2),(R Z6262 u75 75),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1999 u35 35),(R Z7194 u74 74),(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z3047,Z4243⟩,⟨⟨(R u32 Z1219 32),Z6672,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2232 99),(R Z7413 u83 83),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3324,Z4727⟩,⟨⟨(R u85 Z1507 85),(R Z6891 u71 71),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2428 112),Z7748,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3613,Z5396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5563,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1558 96),(R Z6926 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2480 112),Z3697⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R Z6050 u83 83),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1830,(R Z7075 u71 71),Z1830,Z1830⟩,(R u55 (R Z2810 u51 51) 55),Z3995⟩,⟨⟨Z1010,Z6362,Z1010,Z1010⟩,⟨(R Z2105 u9 9),(R Z7270 u74 74),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3119,Z4391⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),(R (R Z6740 u68 68) u71 71),(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2313,Z7472,Z2313,Z2313⟩,Z3412,Z4945⟩⟩,⟨⟨⟨Z288,Z5635,Z288,Z288⟩,⟨(R u96 Z1605 96),Z6958,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2552 113),Z3763⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6114 u71 71),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1892,(R (R Z7104 u71 71) u83 83),Z1892,Z1892⟩,Z2946,Z4091⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R Z6444 u83 83),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2145,(R Z7314 u75 75),Z2145,Z2145⟩,(R Z3184 u54 54),Z4551⟩,⟨⟨(R (R Z1411 u75 75) u83 83),(R (R Z6780 u68 68) u83 83),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2341,Z7530,Z2341,Z2341⟩,Z3465,Z5158⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5833,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1654 96),Z7014,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2651 u50 50) u51 51),Z3830⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R Z6166 u71 71),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨Z1957,(R Z7157 u71 71),Z1957,Z1957⟩,Z3005,Z4199⟩,⟨⟨(R u55 Z1167 55),Z6608,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2189,(R Z7382 u75 75),Z2189,Z2189⟩,(R u48 (R u32 Z3284 32) 48),Z4665⟩,⟨⟨(R u96 Z1451 96),(R Z6856 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2378 112),(R Z7610 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3528,Z5330⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R Z5974 u68 68),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7045 u71 71) u74 74),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u118 Z2779 118),Z3867⟩,⟨⟨Z920,(R Z6282 u75 75),Z920,Z920⟩,⟨(R u48 Z2032 48),(R Z7200 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3051,Z4251⟩,⟨⟨(R u96 Z1235 96),(R (R Z6714 u68 68) u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2247 48),(R Z7420 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3328,Z4789⟩,⟨⟨(R u85 Z1512 85),(R Z6898 u71 71),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2432 112),Z7756,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3617,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z5570,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1573 32),Z6936,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2484 112),Z3704⟩,⟨⟨Z627,Z6074,Z627,Z627⟩,⟨(R Z1839 u35 35),(R (R Z7082 u71 71) u83 83),(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u118 Z2879 118),Z4019⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z6380,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨Z2110,(R Z7282 u74 74),Z2110,Z2110⟩,Z3135,Z4407⟩,⟨⟨(R u89 Z1335 89),(R (R Z6746 u68 68) u71 71),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2326,Z7478,Z2326,Z2326⟩,Z3424,Z4989⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5692,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1642 32),(R Z6968 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2556 113),Z3769⟩,⟨⟨Z706,(R (R Z6119 u71 71) u83 83),Z706,Z706⟩,⟨Z1899,(R Z7130 u71 71),Z1899,Z1899⟩,Z2965,Z4111⟩,⟨⟨(R u85 Z1126 85),Z6541,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2164,(R (R Z7329 u75 75) u83 83),Z2164,Z2164⟩,Z3211,Z4575⟩,⟨⟨(R u32 Z1419 32),(R Z6787 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2345,Z7545,Z2345,Z2345⟩,Z3493,Z5194⟩⟩,⟨⟨⟨Z356,Z5847,Z356,Z356⟩,⟨(R u96 Z1658 96),Z7020,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2673,Z3849⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6194 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 Z1966 118),(R Z7170 u71 71),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R (R Z3020 u51 51) u57 57),Z4221⟩,⟨⟨(R u32 Z1203 32),Z6628,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2211 u35 35),(R Z7398 u83 83),(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R u112 (R u96 Z3310 96) 112),Z4693⟩,⟨⟨(R u96 Z1458 96),(R Z6862 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2388 112),(R Z7620 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3539,Z5337⟩⟩,⟨⟨⟨Z519,(R Z6002 u68 68),Z519,Z519⟩,⟨(R u99 Z1796 99),(R (R Z7051 u71 71) u74 74),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u118 (R Z2783 u117 117) 118),Z3871⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6317,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u48 Z2050 48),(R Z7214 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3078,Z4293⟩,⟨⟨(R u96 Z1242 96),(R Z6721 u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2269 112),Z7446,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3351,Z4822⟩,⟨⟨(R u32 Z1523 32),(R Z6902 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2436 112),Z7797,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3632,Z5416⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19461 ok19461)
