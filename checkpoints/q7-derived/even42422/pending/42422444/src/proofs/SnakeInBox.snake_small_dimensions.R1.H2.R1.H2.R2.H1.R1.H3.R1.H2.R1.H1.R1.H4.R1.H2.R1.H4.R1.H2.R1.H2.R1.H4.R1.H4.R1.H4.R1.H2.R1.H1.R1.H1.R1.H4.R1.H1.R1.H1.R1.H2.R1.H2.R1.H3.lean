import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30482 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 9150395794262824747036) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 6272568601973985820684) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874766045380) (lf 8560235103986494619698) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 61580100878382)) (node (node (lf 927828394321764490) (lf 7600878309163263246382) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16174686377) (lf 8560172033800502018062) (lf 16174686377) (lf 16174686377)) (lf 16174948553) (lf 66528440295481)) (node (node (lf 963870386419851410) (lf 738678859641421846) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642841239) (lf 8707908119275567382548) (lf 105015642841239) (lf 105015642841239)) (lf 5973401673) (lf 3408153)) (node (node (lf 3489988645) (lf 7231790284410349322248) (lf 3489988645) (lf 3489988645)) (node (lf 12685058205) (lf 130852890460196) (lf 12685058205) (lf 12685058205)) (lf 17114587351) (lf 6346391609265000529936))) (node (node (node (lf 324281165013975049) (lf 8043708243428550230044) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 130304812884133) (lf 8560090967907697573900) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167947789) (lf 8707809066472044118084) (lf 5167947789) (lf 5167947789)) (lf 62129722695729)) (node (node (lf 6493974569610265067656) (lf 8855419042361449857082) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482805) (lf 9002956941965119864846) (lf 1482805) (lf 1482805)) (lf 48933972369477) (lf 69277487677498)) (node (node (lf 3959676957) (lf 765703206922960934) (lf 3959676957) (lf 3959676957)) (node (lf 3825639449) (lf 8707610882799672016918) (lf 3825639449) (lf 3825639449)) (lf 14564270233) (lf 3424565)) (node (node (lf 12282355879) (lf 7748398197666958622728) (lf 12282355879) (lf 12282355879)) (node (lf 12819325087) (lf 9002893904764476096550) (lf 12819325087) (lf 12819325087)) (lf 1810649) (lf 7600959357463881646096))) (node (node (node (lf 42333143965709) (lf 6862999530218191224862) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 135249326424076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027648652) (lf 130857722298476) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8054022228)) (node (node (lf 28589181566997) (lf 747686057956655112) (lf 28589181566997) (lf 28589181566997)) (node (lf 103915996995733) (lf 9002686729286012026900) (lf 103915996995733) (lf 103915996995733)) (lf 134704470319301) (lf 134156258083004)) (node (node (lf 121508719730837) (lf 1071954575231434785) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094124083) (lf 7748515298953851863062) (lf 4094124083) (lf 4094124083)) (lf 137453853442267) (lf 3408225)) (node (node (lf 97318121808009) (lf 9076680864566774104072) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564833) (lf 9002812842170206535722) (lf 1564833) (lf 1564833)) (lf 66528037642281) (lf 7896107267041817853976))) (node (node (node (lf 918828892453707914) (lf 8043681222930297585694) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959783715651750) (lf 6567716508253387145230) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065200782) (lf 9224435001823744327762) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 65978684325942)) (node (node (lf 2080579607) (lf 1098966829160628236) (lf 2080579607) (lf 2080579607)) (node (lf 9002857884217955877012) (lf 97866467393556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 65427317907539) (lf 1056895)) (node (node (lf 855771900802154638) (lf 5239505895649074839560) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 855787295844221098) (lf 8707908120375079010326) (lf 855787295844221098) (lf 855787295844221098)) (lf 1810637) (lf 3506553)) (node (node (lf 96218878664843) (lf 9224434961141814099976) (lf 96218878664843) (lf 96218878664843)) (node (lf 116561924391109) (lf 9076743933653255077930) (lf 116561924391109) (lf 116561924391109)) (lf 1941613) (lf 6346436651858344083484)))) (node (node (node (node (lf 319497) (lf 8043600157037493141532) (lf 319497) (lf 319497)) (node (lf 97318390292645) (lf 9002686724887965515788) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874766045320) (lf 9224317890641246437426) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 16175194287)) (node (node (lf 1187857) (lf 9150512897748741242926) (lf 1187857) (lf 1187857)) (node (lf 3624304691) (lf 9076680867865308987406) (lf 3624304691) (lf 3624304691)) (lf 1728595) (lf 136905775554793)) (node (node (lf 84628054252200188107194376) (lf 10067386390) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 135801968418967) (lf 9003074038853966594068) (lf 135801968418967) (lf 135801968418967)) (lf 8120901717) (lf 3522841)) (node (node (lf 98967590600869) (lf 6272568599774962565128) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548445) (lf 8707809048879858073636) (lf 1548445) (lf 1548445)) (lf 17114587295) (lf 8043492064049366286352))) (node (node (node (lf 110512261243017) (lf 8855419025868775440412) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486564) (lf 107761535320076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 9003083072441500418116) (lf 59928820162629) (lf 59928820162629)) (lf 132507192107241)) (node (node (lf 7674638256168252833928) (lf 9371927891819419615318) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538661834789) (lf 9224416950041839468558) (lf 33538661834789) (lf 33538661834789)) (lf 64327135158293) (lf 140204578660539)) (node (node (lf 3892559900) (lf 11141128230) (lf 3892559900) (lf 3892559900)) (node (lf 12416639157) (lf 7748398205363540017174) (lf 12416639157) (lf 12416639157)) (lf 6241869907) (lf 3473729)) (node (node (lf 57727112241189) (lf 9224137723566407106568) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325175) (lf 130853024677926) (lf 17114325175) (lf 17114325175)) (lf 1777825) (lf 6346382606463792283672))) (node (node (node (lf 41784394776589) (lf 8043600158137004769310) (lf 41784394776589) (lf 41784394776589)) (node (lf 131403519221931) (lf 8781596011980690964492) (lf 131403519221931) (lf 131403519221931)) (node (lf 7449747535) (lf 134156391448686) (lf 7449747535) (lf 7449747535)) (lf 16712114389)) (node (node (lf 117108257235091) (lf 10805641224) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 9224110708565712601108) (lf 134702322573461) (lf 134702322573461)) (lf 119311307415701) (lf 115457138711704186634616894)) (node (node (lf 990895282853224588) (lf 13154394180) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8254906427) (lf 115458787917846) (lf 8254906427) (lf 8254906427)) (lf 6241869901) (lf 3514795)) (node (node (lf 128104447385737) (lf 129751499767816) (lf 128104447385737) (lf 128104447385737)) (node (lf 1515697) (lf 9224254835848416624682) (lf 1515697) (lf 1515697)) (lf 65978214719528) (lf 6641539521041959993372))) (node (node (node (lf 5301739535) (lf 9150512888952648220702) (lf 5301739535) (lf 5301739535)) (node (lf 7583703087) (lf 90169483231246) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 9224471044914414518380) (lf 7583965263) (lf 7583965263)) (lf 140204444672183)) (node (node (lf 3691241495) (lf 765700456868823054) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508531) (lf 9002893894868871446548) (lf 65424767508531) (lf 65424767508531)) (lf 135804250415315) (lf 3482023)) (node (node (lf 8191210140627843072142) (lf 76974940848136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004372998078634) (lf 9224480004834669281302) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 6376087631) (lf 3383707)) (node (node (lf 102266259734699) (lf 78074720927756) (lf 102266259734699) (lf 102266259734699)) (node (lf 1646665) (lf 107764085456946) (lf 1646665) (lf 1646665)) (lf 61579966644268) (lf 6862963500321660567580)))) (node (node (node (node (lf 1179963994568507400) (lf 7896044218846057807900) (lf 1179963994568507400) (lf 1179963994568507400)) (node (lf 130303739125925) (lf 7748380185467472363532) (lf 130303739125925) (lf 130303739125925)) (node (lf 737356) (lf 115461874925636) (lf 737356) (lf 737356)) (lf 17114718383)) (node (node (lf 82209907429036952849055752) (lf 9150539922645040398388) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 100617462112403) (lf 129751902421006) (lf 100617462112403) (lf 100617462112403)) (lf 6040502355) (lf 1121531563521802424)) (node (node (lf 101715094462601) (lf 1125988427595989014) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 90170020102166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564384981) (lf 3490077)) (node (node (lf 1368103) (lf 8559964864919107715080) (lf 1368103) (lf 1368103)) (node (lf 8523341883) (lf 93469628776486) (lf 8523341883) (lf 8523341883)) (lf 761945) (lf 7527046280379342618640))) (node (node (node (lf 109962438312073) (lf 8043537107742221467678) (lf 109962438312073) (lf 109962438312073)) (node (lf 8707709976289488437388) (lf 8781532961585907662860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 134154512400466) (lf 114912724033677) (lf 114912724033677)) (lf 132507057660081)) (node (node (lf 12013723795) (lf 134151224172660) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412501) (lf 9224480000436622770190) (lf 64324987412501) (lf 64324987412501)) (lf 64327135043605) (lf 16846332093)) (node (node (lf 1286173) (lf 11408850977) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 9076563778673043652630) (lf 12416622761) (lf 12416622761)) (lf 6376087635) (lf 3375433)) (node (node (lf 89464347826477860678565896) (lf 8707664918298619166728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9371806279240076607646) (lf 8560235097389424853030) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2023657) (lf 8043483061248158040088))) (node (node (node (lf 95118293049483) (lf 7822257243650597011486) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 9224470992137856385036) (lf 96218744414351) (lf 96218744414351)) (node (lf 61029271330831) (lf 137455329034356) (lf 61029271330831) (lf 61029271330831)) (lf 136355885252788)) (node (node (lf 117110136316053) (lf 1125988426656464904) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 8781397857995132813332) (lf 103915996881045) (lf 103915996881045)) (lf 134704470204565) (lf 140204578824415)) (node (node (lf 6375596055) (lf 15570575464) (lf 6375596055) (lf 6375596055)) (node (lf 8254873643) (lf 134150485868566) (lf 8254873643) (lf 8254873643)) (lf 6241755165) (lf 3457393)) (node (node (lf 8560118009301034123400) (lf 137448081276936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1613893) (lf 130853293113386) (lf 1613893) (lf 1613893)) (lf 16175145129) (lf 7526983236581629083676))) (node (node (node (lf 5301854223) (lf 9150566932148176764958) (lf 5301854223) (lf 5301854223)) (node (lf 7583703057) (lf 7748398200965493506062) (lf 7583703057) (lf 7583703057)) (lf 7583965201) (lf 17114783959)) (node (node (lf 387339256781275159) (lf 10805690382) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 65424633258023) (lf 129752305074196) (lf 65424633258023) (lf 65424633258023)) (lf 135804116164759) (lf 3424519)) (node (node (lf 270361) (lf 9002641686692668473352) (lf 270361) (lf 270361)) (node (lf 4094074925) (lf 7231925407792333471780) (lf 4094074925) (lf 4094074925)) (lf 6376054815) (lf 6198808649475800924176)) (node (node (lf 1417261) (lf 6567707499954620760076) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039078920) (lf 9224254840246463135794) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 132507057627309) (lf 6862972507520915324956)))) (node (node (node (node (lf 4899151881) (lf 9371783744745506291740) (lf 4899151881) (lf 4899151881)) (node (lf 97318390243469) (lf 7748398199865981878284) (lf 97318390243469) (lf 97318390243469)) (node (lf 7315529805) (lf 134153572876356) (lf 7315529805) (lf 7315529805)) (lf 1974385)) (node (node (lf 114908697059465) (lf 8043699252721969889338) (lf 114908697059465) (lf 114908697059465)) (node (lf 102266796671155) (lf 137448483930126) (lf 102266796671155) (lf 102266796671155)) (lf 117661972979858) (lf 69827243499579)) (node (node (lf 6789122479188201341064) (lf 882795697723179044) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 6272640665065582018582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14564368585) (lf 3391789)) (node (node (lf 29689901285415) (lf 91268592222216) (lf 29689901285415) (lf 29689901285415)) (node (lf 4228243487) (lf 7748434242956652068902) (lf 4228243487) (lf 4228243487)) (lf 1827037) (lf 7600842263873569800208))) (node (node (node (lf 11476787339) (lf 6862972508620426952734) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 127552744914956) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 130857453863016) (lf 130305886822541) (lf 130305886822541)) (lf 1085498367650955440)) (node (node (lf 1220629) (lf 725160912994074632) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 82473304375316) (lf 101716973740197) (lf 101716973740197)) (lf 119311307530389) (lf 137455329968348)) (node (node (lf 4093878285) (lf 882803394304573490) (lf 4093878285) (lf 4093878285)) (node (lf 16711622825) (lf 8560090973405255712790) (lf 16711622825) (lf 16711622825)) (lf 1007707) (lf 3457359)) (node (node (lf 128104447402149) (lf 8560172030501967134728) (lf 128104447402149) (lf 128104447402149)) (node (lf 96718788214909369626001440) (lf 7231925411090868355114) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2023591) (lf 7527046284777389129752))) (node (node (node (lf 112711552966797) (lf 9150422816960100646942) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 8707529813608332689422) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783577295) (lf 9224416987425234813010) (lf 130856783577295) (lf 130856783577295)) (lf 66528440148023)) (node (node (lf 954862087250813074) (lf 747686058225090572) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 6936804533563976614036) (lf 7748398204264028389396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9003002017000365523092) (lf 1148555360443678910)) (node (node (lf 86441664369572614550765582) (lf 16510099574) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 105015911276715) (lf 8707809041183276679190) (lf 105015911276715) (lf 105015911276715)) (lf 14832853149) (lf 3375481)) (node (node (lf 3087368235) (lf 9002956938666584981512) (lf 3087368235) (lf 3087368235)) (node (lf 5637734469) (lf 8560235099588448108586) (lf 5637734469) (lf 5637734469)) (lf 136905372803241) (lf 8043492070646436053020))) (node (node (node (lf 96216999387275) (lf 7527172394363048755240) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686313) (lf 8781451897892126474254) (lf 11879686313) (lf 11879686313)) (lf 14027448465) (lf 1144050661371592886)) (node (node (lf 819742003801809042) (lf 747686058761961492) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 101717107957911) (lf 137448886583316) (lf 101717107957911) (lf 101717107957911)) (lf 1108004270019068054) (lf 3457297)) (node (node (lf 1319065) (lf 78074452492296) (lf 1319065) (lf 1319065)) (node (lf 12685107373) (lf 107763145932836) (lf 12685107373) (lf 12685107373)) (lf 14967070927) (lf 7600761199080276983824)) (node (node (lf 59926403964965) (lf 8707529812508821061644) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 130853829984306) (lf 128107668906181) (lf 128107668906181)) (lf 62129856700463) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 1196170) (lf 6863008536317934354460) (lf 1196170) (lf 1196170)) (node (lf 59926403915789) (lf 82472767504396) (lf 59926403915789) (lf 59926403915789)) (node (lf 972891882211803272) (lf 8707809056576439468082) (lf 972891882211803272) (lf 972891882211803272)) (lf 69276682272814)) (node (node (lf 927837190414786698) (lf 8043618181331607306286) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16174686353) (lf 8707745986390446866446) (lf 16174686353) (lf 16174686353)) (lf 14027399313) (lf 113643749955258445950812216)) (node (node (lf 1253401) (lf 882794047717539862) (lf 1253401) (lf 1253401)) (node (lf 135802505322675) (lf 8781695095570539806740) (lf 135802505322675) (lf 135802505322675)) (lf 8120901719) (lf 3424537)) (node (node (lf 3490021413) (lf 81372987424776) (lf 3490021413) (lf 3490021413)) (node (lf 1548469) (lf 134151425392676) (lf 1548469) (lf 1548469)) (lf 14967038111) (lf 6862900443329807499280))) (node (node (node (lf 92919001391241) (lf 8043735265026314502172) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739076749) (lf 8707664920497642422284) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315628109) (lf 9076743947946906239044) (lf 7315628109) (lf 7315628109)) (lf 111225898279995991998988336)) (node (node (lf 7674566190327676371080) (lf 9150566947541339553850) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339638579237) (lf 9076743918260092289038) (lf 31339638579237) (lf 31339638579237)) (lf 51132995625029) (lf 17114816731)) (node (node (lf 6107160605) (lf 882796797234806822) (lf 6107160605) (lf 6107160605)) (node (lf 3825541145) (lf 6567806584643981230102) (lf 3825541145) (lf 3825541145)) (lf 16711884953) (lf 3375425)) (node (node (lf 100067236446375) (lf 8560054936911655288840) (lf 100067236446375) (lf 100067236446375)) (node (lf 17114325179) (lf 115459861659686) (lf 17114325179) (lf 17114325179)) (lf 1810641) (lf 7600977371862391160848))) (node (node (node (lf 42334217707533) (lf 8043591150937750011934) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 137448349712396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472298815628) (lf 134156257230956) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 8054022196)) (node (node (lf 46181367611413) (lf 765700456466169864) (lf 46181367611413) (lf 46181367611413)) (node (lf 134702859460787) (lf 9224047658170929299476) (lf 134702859460787) (lf 134702859460787)) (lf 117112149942421) (lf 2089087)) (node (node (lf 846764701413179532) (lf 1071954576506994738) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4094124075) (lf 8707745990788493377558) (lf 4094124075) (lf 4094124075)) (lf 137453719216338) (lf 3440993)) (node (node (lf 128104984289445) (lf 9224254817156718952456) (lf 128104984289445) (lf 128104984289445)) (node (lf 1548473) (lf 107763548586026) (lf 1548473) (lf 1548473)) (lf 62129453998121) (lf 6198817663272125448220))) (node (node (node (lf 918828892453732493) (lf 7600977379558972555294) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8781505959783715651726) (lf 82472901722126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783569038) (lf 9076870056433054236754) (lf 130856783569038) (lf 130856783569038)) (lf 69277219209270)) (node (node (lf 30238650343447) (lf 738668406630522894) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 107762072190996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 65426781003799) (lf 1056889)) (node (node (lf 999887088878010510) (lf 5460866824533992112136) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1126004373065261234) (lf 9003056025554968707094) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 14832738461) (lf 3539321)) (node (node (lf 102815948431499) (lf 9003083039456151584776) (lf 102815948431499) (lf 102815948431499)) (node (lf 13691846853) (lf 9224317886243199926314) (lf 13691846853) (lf 13691846853)) (lf 62129722466349) (lf 6862945485923151052828)))) (node (node (node (node (lf 188431) (lf 7379535384781250838556) (lf 188431) (lf 188431)) (node (lf 130304007577771) (lf 90169349013516) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 9224434984231558283314) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203907735759)) (node (node (lf 9346855575561) (lf 8855419035764380090414) (lf 9346855575561) (lf 9346855575561)) (node (lf 3892740147) (lf 9224254820455253835790) (lf 3892740147) (lf 3892740147)) (lf 49483795300435) (lf 136905641238713)) (node (node (lf 84122774184073) (lf 1044923634303172630) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 9003083046053221351444) (lf 105015642742935) (lf 105015642742935)) (lf 5973385241) (lf 3391773)) (node (node (lf 11544101029) (lf 7231799291609604079624) (lf 11544101029) (lf 11544101029)) (node (lf 4228341815) (lf 8781596025174830497828) (lf 4228341815) (lf 4228341815)) (lf 778333) (lf 6346436645261274316816))) (node (node (node (lf 92369178460297) (lf 9150566931048665137180) (lf 92369178460297) (lf 92369178460297)) (node (lf 8707655931444491223180) (lf 7748515293456293724172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 127557442535506) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107217)) (node (node (lf 10134659219) (lf 88520082333708) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 9224434964440348983310) (lf 33538661834773) (lf 33538661834773)) (lf 48933972254741) (lf 139654822838458)) (node (node (lf 6040043548) (lf 945847192018108454) (lf 6040043548) (lf 6040043548)) (node (lf 12416639145) (lf 8560054944608236683286) (lf 12416639145) (lf 12416639145)) (lf 8255152219) (lf 3506497)) (node (node (lf 57727649128485) (lf 7231925392399170682888) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819226783) (lf 134151559610406) (lf 12819226783) (lf 12819226783)) (lf 1712289) (lf 6715317487938654404632))) (node (node (node (lf 41784394874893) (lf 7379535385880762466334) (lf 41784394874893) (lf 41784394874893)) (node (lf 97318524477583) (lf 9002956940865608237068) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449862223) (lf 135255903092846) (lf 7449862223) (lf 7449862223)) (lf 16712114357)) (node (node (lf 99516339626131) (lf 1071945231127920648) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 7231871355800711905300) (lf 101716973625493) (lf 101716973625493)) (lf 134704738771093) (lf 115457138711704186097745982)) (node (node (lf 1302559) (lf 14093533217) (lf 1302559) (lf 1302559)) (node (lf 3959840811) (lf 127553416003606) (lf 3959840811) (lf 3959840811)) (lf 6241869853) (lf 3539297)) (node (node (lf 128104984289417) (lf 130851011411976) (lf 128104984289417) (lf 128104984289417)) (node (lf 1515681) (lf 115460130095146) (lf 1515681) (lf 1515681)) (lf 61579698176040) (lf 6715326497336932417564))) (node (node (node (lf 25840603766799) (lf 8043735266125826129950) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288703017) (lf 91268994875406) (lf 3288703017) (lf 3288703017)) (lf 5436465169) (lf 16712130775)) (node (node (lf 5838725143) (lf 801729253887852558) (lf 5838725143) (lf 5838725143)) (node (lf 65424767508503) (lf 9224254823753788719124) (lf 65424767508503) (lf 65424767508503)) (lf 119311441748119) (lf 3514795)) (node (node (lf 1318945) (lf 7748263089678137262088) (lf 1318945) (lf 1318945)) (node (lf 4094124085) (lf 91270471270436) (lf 4094124085) (lf 4094124085)) (lf 8523604059) (lf 3506559)) (node (node (lf 95669055742090) (lf 7748272099076415275020) (lf 95669055742090) (lf 95669055742090)) (node (lf 57729796874309) (lf 7748515314347014651954) (lf 57729796874309) (lf 57729796874309)) (lf 7315488812) (lf 7527046286976412385308)))) (node (node (node (node (lf 1122313) (lf 8043618171436002656284) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 8560036924712169029644) (lf 103915460059277) (lf 103915460059277)) (node (lf 737358) (lf 127556503011396) (lf 737358) (lf 737358)) (lf 16040714415)) (node (node (lf 79724190736521) (lf 8043618185729653817398) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816485367955) (lf 130851414065166) (lf 102816485367955) (lf 102816485367955)) (lf 120410953392339) (lf 1121531562716496056)) (node (node (lf 119307280507017) (lf 747687708901818404) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 8707601875600417259542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14564384969) (lf 3359007)) (node (node (lf 3154452519) (lf 8707538817509052563464) (lf 3154452519) (lf 3154452519)) (node (lf 4228309039) (lf 7748398214159633039398) (lf 4228309039) (lf 4228309039)) (lf 761937) (lf 7600833256674315042832))) (node (node (node (lf 900812294652559497) (lf 6862963501421172195358) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1433647) (lf 9002893890470824935436) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 135254024044626) (lf 130306155323533) (lf 130306155323533)) (lf 1085498367919587536)) (node (node (lf 14161207443) (lf 137449759055994) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 6051207677487115059220) (lf 64324987297813) (lf 64324987297813)) (lf 102762974726248130400632852) (lf 16846266589)) (node (node (lf 1946329101) (lf 11409825834) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 9224137731262988501014) (lf 12416622745) (lf 12416622745)) (lf 8255135827) (lf 3457353)) (node (node (lf 97318121824421) (lf 9224173752363426136072) (lf 97318121824421) (lf 97318121824421)) (node (lf 516145) (lf 8781596026274342125606) (lf 516145) (lf 516145)) (lf 1908903) (lf 6862900447727854010392))) (node (node (node (lf 112710479093899) (lf 7896044219945569435678) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015105904783) (lf 7231790287708884205582) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920488879407095822) (lf 137455463252086) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 2023543)) (node (node (lf 117110136348821) (lf 725157614727577612) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859460773) (lf 9002758786880050085908) (lf 134702859460773) (lf 134702859460773)) (lf 8117540287063797563540) (lf 140204578824383)) (node (node (lf 4228112399) (lf 15973228654) (lf 4228112399) (lf 4228112399)) (node (lf 103916399648939) (lf 135249997512726) (lf 103916399648939) (lf 103916399648939)) (lf 14832853205) (lf 3482023)) (node (node (lf 8560118009301034107016) (lf 8560235080896750436360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734412161093) (lf 134151828045866) (lf 46734412161093) (lf 46734412161093)) (lf 16712016073) (lf 7600770212876601507868))) (node (node (node (lf 5301985295) (lf 9371927861033094037534) (lf 5301985295) (lf 5301985295)) (node (lf 11879702701) (lf 7231925395697705566222) (lf 11879702701) (lf 11879702701)) (lf 14027448525) (lf 17114783927)) (node (node (lf 118209782161559) (lf 9530515470) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258007) (lf 130851816718356) (lf 65424633258007) (lf 65424633258007)) (lf 135804653068439) (lf 3457287)) (node (node (lf 270353) (lf 5460875831733246869512) (lf 270353) (lf 270353)) (node (lf 4094074909) (lf 97867541135396) (lf 4094074909) (lf 4094074909)) (lf 6375989279) (lf 6346382602065745772560)) (node (node (lf 26941055131685) (lf 7231790286609372577804) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532535098593320968) (lf 115460666966066) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 15906480301) (lf 7527055294175667142684)))) (node (node (node (node (lf 4899282953) (lf 8043681221830785957916) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577765) (lf 7231925394598193938444) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448781) (lf 135253084520516) (lf 5436448781) (lf 5436448781)) (lf 62129856946281)) (node (node (lf 97316510998665) (lf 8043708259921224646714) (lf 97316510998665) (lf 97316510998665)) (node (lf 100067639189650) (lf 8560235084195285319694) (lf 100067639189650) (lf 100067639189650)) (lf 119860996235410) (lf 8456724570)) (node (node (lf 7969822190145161576596) (lf 11006148641) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825655833) (lf 6567788570245471715350) (lf 3825655833) (lf 3825655833)) (lf 16711885013) (lf 3506477)) (node (node (lf 100617059377319) (lf 7748380183268449107976) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341855) (lf 8781451911086266007590) (lf 8523341855) (lf 8523341855)) (lf 1827033) (lf 9150404794865009737744))) (node (node (node (lf 93468018966667) (lf 7379481342685233922078) (lf 93468018966667) (lf 93468018966667)) (node (lf 61027123585067) (lf 129751768203276) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629901) (lf 134155988795496) (lf 130306960629901) (lf 130306960629901)) (lf 1085497268139327664)) (node (node (lf 29139004497941) (lf 725162012505718792) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 7748308132271480815636) (lf 101716973740181) (lf 101716973740181)) (lf 121510330785989) (lf 137455329968316)) (node (node (lf 6241361933) (lf 11945787425) (lf 6241361933) (lf 6241361933)) (node (lf 16711622809) (lf 8707664925995200561174) (lf 16711622809) (lf 16711622809)) (lf 138003542139091) (lf 3391829)) (node (node (lf 97318121824393) (lf 8707745983091911983112) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564861) (lf 97867943788586) (lf 1564861) (lf 1564861)) (lf 135255904026790) (lf 7379517368183718068248))) (node (node (node (lf 774704907479523466) (lf 9371783745845017919518) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384938639) (lf 8781316789903305113614) (lf 131403384938639) (lf 131403384938639)) (node (lf 122059751022734) (lf 8781713144053909782610) (lf 122059751022734) (lf 122059751022734)) (lf 69826975031351)) (node (node (lf 954862087519248530) (lf 9395511308) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759972) (lf 8560054943508725055508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9003002018649834291348) (lf 1148555360443547838)) (node (node (lf 105014031999119) (lf 16778535034) (lf 105014031999119) (lf 105014031999119)) (node (lf 138001528610995) (lf 9002956946363166375958) (lf 138001528610995) (lf 138001528610995)) (lf 14832804045) (lf 3424633)) (node (node (lf 3892674603) (lf 9076743914961557405704) (lf 3892674603) (lf 3892674603)) (node (lf 5637767237) (lf 8707809052178392956970) (lf 5637767237) (lf 5637767237)) (lf 132506789159081) (lf 8855148809891132719132))) (node (node (node (lf 96217938927759) (lf 7527055302971760164908) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 9224173755661961019406) (lf 11879686289) (lf 11879686289)) (lf 14027432137) (lf 2039929)) (node (node (lf 963857191877664914) (lf 10805739540) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 135802102669491) (lf 8560235087493820203028) (lf 135802102669491) (lf 135802102669491)) (lf 1108007568621101206) (lf 3490065)) (node (node (lf 1319057) (lf 7748272096877392019464) (lf 1319057) (lf 1319057)) (node (lf 12685107357) (lf 115459727441956) (lf 12685107357) (lf 12685107357)) (lf 17114587355) (lf 8043483056850111528976)) (node (node (lf 33538124898317) (lf 8781316788803793485836) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502109321) (lf 134152364916786) (lf 119310502109321) (lf 119310502109321)) (lf 69826438094895) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 122889) (lf 7527091322972686172188) (lf 122889) (lf 122889)) (node (lf 90673421238059478307651596) (lf 8559964867118130970636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249731208) (lf 8781596032871411892274) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 17114734831)) (node (node (lf 927837191354318991) (lf 7600959373956556062766) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1466419) (lf 8781532962685419290638) (lf 1466419) (lf 1466419)) (lf 16174948497) (lf 113643749955258445145505848)) (node (node (lf 84628054252200188107210772) (lf 10066599958) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 100617327796375) (lf 9003056024455457079316) (lf 100617327796375) (lf 100617327796375)) (lf 5973401625) (lf 3473689)) (node (node (lf 99517413531813) (lf 8781316786604770230280) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 135250937036836) (lf 12684992669) (lf 12684992669)) (lf 17114587343) (lf 7379409277394614468624))) (node (node (node (lf 110511187435657) (lf 8043744272225569259548) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884109) (lf 9002812825677532119052) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241755149) (lf 9224317900536851087428) (lf 6241755149) (lf 6241755149)) (lf 111225898279995991730552880)) (node (node (lf 7674638256168252850316) (lf 9371927876426256826426) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638579221) (lf 9224317870850037137422) (lf 31339638579221) (lf 31339638579221)) (lf 64327135158341) (lf 17114816699)) (node (node (lf 6107389981) (lf 11140382753) (lf 6107389981) (lf 6107389981)) (node (lf 8120639529) (lf 7231889371298733047830) (lf 8120639529) (lf 8120639529)) (lf 1794139) (lf 3408193)) (node (node (lf 1384489) (lf 9002776794681489833992) (lf 1384489) (lf 1384489)) (node (lf 12819292335) (lf 127554489745446) (lf 12819292335) (lf 12819292335)) (lf 1810593) (lf 8043708236831480463376))) (node (node (node (lf 42334217805837) (lf 6863008537417445982238) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510375) (lf 8560235083095773691916) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472097415308) (lf 135255768875116) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 65978550091828)) (node (node (lf 46182978224149) (lf 801729253485199368) (lf 46182978224149) (lf 46182978224149)) (node (lf 99517816152213) (lf 6125057704176870785044) (lf 99517816152213) (lf 99517816152213)) (lf 134704470319253) (lf 69827243729007)) (node (node (lf 990879889489035404) (lf 13153894433) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8254890043) (lf 9002893895968383074326) (lf 8254890043) (lf 8254890043)) (lf 137453853434066) (lf 3473761)) (node (node (lf 101716168319113) (lf 115457848393736) (lf 101716168319113) (lf 101716168319113)) (node (lf 1548465) (lf 7748515309948968140842) (lf 1548465) (lf 1548465)) (lf 66527500509225) (lf 6346391615862070296604))) (node (node (node (lf 1171471) (lf 8043699237328807100446) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 7748308128972945932302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465229) (lf 9076897078030818508882) (lf 5436465229) (lf 5436465229)) (lf 17114800375)) (node (node (lf 47830836387863) (lf 738678859104550926) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 8560172037099036901396) (lf 1499191) (lf 1499191)) (lf 12617996333166656897046) (lf 1056881)) (node (node (lf 999903581619609750) (lf 6272523563778688778248) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1126004373065261226) (lf 9003074039953478221846) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1810589) (lf 3416479)) (node (node (lf 102816082649227) (lf 9224443968341068857352) (lf 102816082649227) (lf 102816082649227)) (node (lf 14228717765) (lf 9003074050948594499626) (lf 14228717765) (lf 14228717765)) (lf 7517085772) (lf 8043537106642709839900)))) (node (node (node (node (lf 319503) (lf 7527109337371195686940) (lf 319503) (lf 319503)) (node (lf 103915460059301) (lf 7231871351402665394188) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107553869) (lf 9003083062545895768114) (lf 6107553869) (lf 6107553869)) (lf 140203907735727)) (node (node (lf 82209907429036952849072140) (lf 8043618184630142189620) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3892756531) (lf 115458251046926) (lf 3892756531) (lf 3892756531)) (lf 5772050515) (lf 1121531563521933528)) (node (node (lf 101715094462613) (lf 1062938032812687382) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322647) (lf 6125057705276382412822) (lf 135802505322647) (lf 135802505322647)) (lf 5973286937) (lf 3440925)) (node (node (lf 12080971941) (lf 82472499068936) (lf 12080971941) (lf 12080971941)) (node (lf 4228341807) (lf 9224317882944665042980) (lf 4228341807) (lf 4228341807)) (lf 778329) (lf 8043537100045640073232))) (node (node (node (lf 109961364504713) (lf 9371927859933582409756) (lf 109961364504713) (lf 109961364504713)) (node (lf 8707709976289488486540) (lf 8560172032700990390284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 129756465823826) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507192107185)) (node (node (lf 12013707411) (lf 88520216551438) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 9003083042754686468110) (lf 29140480991253) (lf 29140480991253)) (lf 64327403610133) (lf 16846332141)) (node (node (lf 6040272924) (lf 801734202965245994) (lf 6040272924) (lf 6040272924)) (node (lf 12416639129) (lf 8707628897198181531670) (lf 12416639129) (lf 12416639129)) (lf 761947) (lf 3522881)) (node (node (lf 57727112224777) (lf 97865662087176) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325167) (lf 135251071254566) (lf 17114325167) (lf 17114325167)) (lf 999920078052524192) (lf 6862891440528599253016))) (node (node (node (lf 86321394720907) (lf 7527109338470707314718) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403519221903) (lf 9076743917160580661260) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989263) (lf 137454926381166) (lf 6375989263) (lf 6375989263)) (lf 136905641074869)) (node (node (lf 117108525670547) (lf 1098966828892192776) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025317) (lf 91269397528596) (lf 134702591025317) (lf 134702591025317)) (lf 134705007206597) (lf 140204578889967)) (node (node (lf 2080563215) (lf 14094180434) (lf 2080563215) (lf 2080563215)) (node (lf 67623924949035) (lf 129752439291926) (lf 67623924949035) (lf 67623924949035)) (lf 6241820749) (lf 3375473)) (node (node (lf 6789194545579406164104) (lf 134149546344456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1450145) (lf 127554758180906) (lf 1450145) (lf 1450145)) (lf 65977744687144) (lf 6862900449926877265948))) (node (node (node (lf 43432789811215) (lf 8043744273325080887326) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288702993) (lf 7748380186566983991310) (lf 3288702993) (lf 3288702993)) (lf 5436448785) (lf 16712130743)) (node (node (lf 47832447049751) (lf 882794047180668942) (lf 47832447049751) (lf 47832447049751)) (node (lf 65425170161715) (lf 115458653700116) (lf 65425170161715) (lf 65425170161715)) (lf 135804653068499) (lf 3547567)) (node (node (lf 270367) (lf 8559919828922833928200) (lf 270367) (lf 270367)) (node (lf 4094124077) (lf 9002758795676143108132) (lf 4094124077) (lf 4094124077)) (lf 6376087583) (lf 3539327)) (node (node (lf 102266125508746) (lf 8559928838321111941132) (lf 102266125508746) (lf 102266125508746)) (node (lf 57730333745221) (lf 8560172053591711318066) (lf 57730333745221) (lf 57730333745221)) (lf 16175177933) (lf 8043555121041219354652)))) (node (node (node (node (lf 1677860873) (lf 8855274910680699322396) (lf 1677860873) (lf 1677860873)) (node (lf 130304812884139) (lf 9002758782482003574796) (lf 130304812884139) (lf 130304812884139)) (node (lf 1679437) (lf 129755526299716) (lf 1679437) (lf 1679437)) (lf 140203773255855)) (node (node (lf 97316511015053) (lf 7896107283534492270646) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816619585683) (lf 134149948997646) (lf 102816619585683) (lf 102816619585683)) (lf 120410819158163) (lf 1121530463204868280)) (node (node (lf 101715094446217) (lf 765702107411333156) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 8781388851895389683734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16711885015) (lf 3424553)) (node (node (lf 3691323431) (lf 8781325793804024987656) (lf 3691323431) (lf 3691323431)) (node (lf 4228309023) (lf 7231925408891845099558) (lf 4228309023) (lf 4228309023)) (lf 1056857) (lf 7379481334988652527632))) (node (node (node (lf 9597722763) (lf 7527046288075924013086) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060971) (lf 9076680866765797359628) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960629957) (lf 137453047332946) (lf 130306960629957) (lf 130306960629957)) (lf 1085498367919587504)) (node (node (lf 14161436819) (lf 725156514947497992) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 6272568606372032331796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 102762974726248130400518164) (lf 16846266557)) (node (node (lf 4093878293) (lf 11409563690) (lf 4093878293) (lf 4093878293)) (node (lf 16711622837) (lf 7231925400095752077334) (lf 16711622837) (lf 16711622837)) (lf 745555) (lf 3457357)) (node (node (lf 101716168335525) (lf 107761266884616) (lf 101716168335525) (lf 101716168335525)) (node (lf 499769) (lf 9002956955159259398182) (lf 499769) (lf 499769)) (lf 2023663) (lf 7379409281792660979736))) (node (node (node (lf 112711552835723) (lf 8043618172535514284062) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458746027) (lf 81373390077966) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405666967695) (lf 8781695129655400267858) (lf 131405666967695) (lf 131405666967695)) (lf 69827109511255)) (node (node (lf 810733705035423890) (lf 725162012774154252) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702859460757) (lf 7231889370199221420052) (lf 134702859460757) (lf 134702859460757)) (lf 9003002018649834406036) (lf 140204578693311)) (node (node (lf 6375596047) (lf 16375881844) (lf 6375596047) (lf 6375596047)) (node (lf 138001394393267) (lf 137449020801046) (lf 138001394393267) (lf 138001394393267)) (lf 14832853197) (lf 3506545)) (node (node (lf 1400875) (lf 8707809033486695284744) (lf 1400875) (lf 1400875)) (node (lf 46184589230149) (lf 135251339690026) (lf 46184589230149) (lf 46184589230149)) (lf 15638012073) (lf 7822131141761518780444))) (node (node (node (lf 43433863667727) (lf 7527046293573482151976) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702697) (lf 97866064740366) (lf 11879702697) (lf 11879702697)) (lf 14027448521) (lf 140204310192311)) (node (node (lf 100615985488019) (lf 945844441963970574) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 134150351650836) (lf 65424633159703) (lf 65424633159703)) (lf 1108007568621101266) (lf 3375377)) (node (node (lf 1319071) (lf 6272532570977943535624) (lf 1319071) (lf 1319071)) (node (lf 4094009373) (lf 7748434241857140441124) (lf 4094009373) (lf 4094009373)) (lf 8523603999) (lf 6420169578360718196752)) (node (node (lf 59926672416811) (lf 81373255860236) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 127555295051826) (lf 128107132035269) (lf 128107132035269)) (lf 131957301805228) (lf 7600842270470639566876)))) (node (node (node (node (lf 22541666230281) (lf 8043699236229295472668) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577741) (lf 97865930522636) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241755205) (lf 137452107808836) (lf 6241755205) (lf 6241755205)) (lf 62129856913457)) (node (node (lf 114908697043081) (lf 8043735281518988918842) (lf 114908697043081) (lf 114908697043081)) (node (lf 102266662445202) (lf 8707809036785230168078) (lf 102266662445202) (lf 102266662445202)) (lf 119861130453138) (lf 8456724538)) (node (node (lf 7969822190145161576584) (lf 11007172644) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639543) (lf 91269531746326) (lf 8120639543) (lf 8120639543)) (lf 14564368537) (lf 3359023)) (node (node (lf 11745435815) (lf 7231889363602151653384) (lf 11745435815) (lf 11745435815)) (node (lf 12819325111) (lf 107763280150566) (lf 12819325111) (lf 12819325111)) (lf 1827025) (lf 8043618164838932889616))) (node (node (node (lf 1155085) (lf 7600842271570151194654) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 130851279847436) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472298815684) (lf 135255500439656) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 2007157)) (node (node (lf 46731190542357) (lf 738665108095639560) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025331) (lf 8559964871516177481748) (lf 134702591025331) (lf 134702591025331)) (lf 134705007206611) (lf 137455329837244)) (node (node (lf 85837127663781805736230924) (lf 11946696754) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9150418326558640242840) (lf 8781451902290172985366) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 138003676356819) (lf 3359063)) (node (node (lf 101716168335497) (lf 8781532959386884407304) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564857) (lf 7748434245155675324458) (lf 1564857) (lf 1564857)) (lf 1908841) (lf 8043618169236979400728))) (node (node (node (lf 918820095555379338) (lf 7600959365160463040542) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 131404458745999) (lf 9002677718788222386190) (lf 131404458745999) (lf 131404458745999)) (node (lf 130855844044942) (lf 9003074072938827055186) (lf 130855844044942) (lf 130855844044942)) (lf 69277286588502)) (node (node (lf 954862087519273109) (lf 10805673996) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9002857885867424759956) (lf 9002776801278559600660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1761367) (lf 1148555359906676926)) (node (node (lf 122606218043535) (lf 1044950573076250706) (lf 122606218043535) (lf 122606218043535)) (node (lf 138001528610987) (lf 9076743922658138800150) (lf 138001528610987) (lf 138001528610987)) (lf 1810645) (lf 3449251)) (node (node (lf 3892690987) (lf 9224317867551502254088) (lf 3892690987) (lf 3892690987)) (node (lf 117111747322053) (lf 8781596028473365381162) (lf 117111747322053) (lf 117111747322053)) (lf 136904835670185) (lf 9150296715071022415900))) (node (node (node (lf 96217938911371) (lf 7600869300864496861228) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686381) (lf 107761669537806) (lf 16174686381) (lf 16174686381)) (lf 16174948557) (lf 66528440393833)) (node (node (lf 963870386017198226) (lf 9933168660) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107859607) (lf 8707809040083765051412) (lf 101717107859607) (lf 101717107859607)) (lf 1108007568553951382) (lf 3522833)) (node (node (lf 1351717) (lf 8707502788712033533960) (lf 1351717) (lf 1351717)) (node (lf 1548475) (lf 127554355527716) (lf 1548475) (lf 1548475)) (lf 14967070879) (lf 9150287701274697891856)) (node (node (lf 59927477723179) (lf 9002677717688710758412) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 135251876560946) (lf 128106595131529) (lf 128106595131529)) (lf 69276749652046) (lf 7600869292068403839004))))) (node (node (node (node (node (lf 188425) (lf 7896026204447548293148) (lf 188425) (lf 188425)) (node (lf 90673421238059478307602444) (lf 8707538819708075819020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044953874296242312) (lf 9076743938051301589042) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16175194319)) (node (node (lf 927837191354310794) (lf 8043708253324154880046) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 32439284441139) (lf 9002893891570336563214) (lf 32439284441139) (lf 32439284441139)) (lf 8855378520966094717072) (lf 113643749955257345633878072)) (node (node (lf 84628054252200188107210760) (lf 10805755926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 135801968418983) (lf 8781713109969049321492) (lf 135801968418983) (lf 135801968418983)) (lf 5973385289) (lf 3490073)) (node (node (lf 98967590600869) (lf 9002677715489687502856) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548461) (lf 137449960325156) (lf 1548461) (lf 1548461)) (lf 14966972575) (lf 7526983229984559317008))) (node (node (node (lf 110512261177481) (lf 9150548916650155622428) (lf 110512261177481) (lf 110512261177481)) (node (lf 6936768500368374268044) (lf 9224173754562449391628) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7315496973) (lf 9003074065242245660740) (lf 7315496973) (lf 7315496973)) (lf 111225898279994892218925104)) (node (node (lf 7674638256168252850312) (lf 9372062984415078187066) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64325255864371) (lf 8781695092272004923406) (lf 64325255864371) (lf 64325255864371)) (lf 46734814781461) (lf 16846119099)) (node (node (lf 6107389983) (lf 11141390374) (lf 6107389983) (lf 6107389983)) (node (lf 8120639513) (lf 93468555034646) (lf 8120639513) (lf 8120639513)) (lf 6241869907) (lf 3440961)) (node (node (lf 22542605918217) (lf 9076563770976462258184) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 129753513033766) (lf 12819292319) (lf 12819292319)) (lf 1777873) (lf 5829873772398985314328))) (node (node (node (lf 41783321034765) (lf 7379517371482252951582) (lf 41783321034765) (lf 41783321034765)) (node (lf 97318524510351) (lf 8707809035685718540300) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 137454792163436) (lf 1695823) (lf 1695823)) (lf 7852425268)) (node (node (lf 46182978256917) (lf 882794046778015752) (lf 46182978256917) (lf 46182978256917)) (node (lf 134702322573477) (lf 90169885884436) (lf 134702322573477) (lf 134702322573477)) (lf 134704738771141) (lf 69826975227967)) (node (node (lf 990895282853224596) (lf 13154656324) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4228341803) (lf 9076680872263355498518) (lf 4228341803) (lf 4228341803)) (lf 6241869909) (lf 3490145)) (node (node (lf 128105521160357) (lf 127552476479496) (lf 128105521160357) (lf 128105521160357)) (node (lf 1548449) (lf 9002893906963499352106) (lf 1548449) (lf 1548449)) (lf 65978214719560) (lf 6420178592157042720796))) (node (node (node (lf 2080514063) (lf 8043708244528061857822) (lf 2080514063) (lf 2080514063)) (node (lf 3288719377) (lf 8781325797102559870990) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 9224471030620763357266) (lf 5436465225) (lf 5436465225)) (lf 140204444672215)) (node (node (lf 47832447000599) (lf 747686058359308302) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 8707745989688981749780) (lf 31339772796967) (lf 31339772796967)) (lf 12618104422856315822102) (lf 3449251)) (node (node (lf 999903581619609742) (lf 6567671468958578475016) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1126003273486450858) (lf 9224434968838395494422) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 6376087639) (lf 3359103)) (node (node (lf 837765199746654346) (lf 5460875833932270125068) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14228750533) (lf 9224434979833511772202) (lf 14228750533) (lf 14228750533)) (lf 7517085740) (lf 6420241642551826022428)))) (node (node (node (node (lf 319511) (lf 7822257242551085383708) (lf 319511) (lf 319511)) (node (lf 95119232770189) (lf 91268860657676) (lf 95119232770189) (lf 95119232770189)) (node (lf 639052) (lf 9224471013028577312818) (lf 639052) (lf 639052)) (lf 17114718415)) (node (node (lf 82209907429036952849072136) (lf 7822347327737772490804) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 102816619602099) (lf 127552879132686) (lf 102816619602099) (lf 102816619602099)) (lf 6040485971) (lf 1121531563521933496)) (node (node (lf 119307280507029) (lf 1071945232067444758) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 6272631657866327261206) (lf 135801968320663) (lf 135801968320663)) (lf 8120901657) (lf 3473693)) (node (node (lf 12081004709) (lf 7748308125674411048968) (lf 12081004709) (lf 12081004709)) (node (lf 4228341791) (lf 7231889380094826070054) (lf 4228341791) (lf 4228341791)) (lf 778321) (lf 6420241635954756255760))) (node (node (node (lf 109962438246537) (lf 6862945487022662680606) (lf 109962438246537) (lf 109962438246537)) (node (lf 8707709974640019669132) (lf 8707745985290935238668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 130855977467986) (lf 130306155323589) (lf 130306155323589)) (lf 132507057856721)) (node (node (lf 14161191059) (lf 88520619204628) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 9076870019049658892302) (lf 64324987412517) (lf 64324987412517)) (lf 51132995510293) (lf 16846332125)) (node (node (lf 6040272926) (lf 882798996258062378) (lf 6040272926) (lf 6040272926)) (node (lf 16711622839) (lf 9002776802378071228438) (lf 16711622839) (lf 16711622839)) (lf 6376087635) (lf 3547567)) (node (node (lf 57728185999369) (lf 7748434226463977652232) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114325151) (lf 137450094542886) (lf 17114325151) (lf 17114325151)) (lf 1958121) (lf 7895909108658213191704))) (node (node (node (lf 95117487743115) (lf 7600896314765679738910) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105904807) (lf 9224317869750525509644) (lf 105015105904807) (lf 105015105904807)) (node (lf 7449731087) (lf 135256305746036) (lf 7449731087) (lf 7449731087)) (lf 16443416757)) (node (node (lf 99516339658901) (lf 1107974028146950152) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 7748380189865518874644) (lf 134702591025301) (lf 134702591025301)) (lf 121510330671253) (lf 140204578889919)) (node (node (lf 4228112407) (lf 14093918290) (lf 4228112407) (lf 4228112407)) (node (lf 8254873651) (lf 130851950936086) (lf 8254873651) (lf 8254873651)) (lf 6241820701) (lf 3408241)) (node (node (lf 8560118009301034123428) (lf 135249057988616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 855787295642878112) (lf 129753781469226) (lf 855787295642878112) (lf 855787295642878112)) (lf 16175145161) (lf 7379409283991684235292))) (node (node (node (lf 43433863553039) (lf 8855419026968287068190) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288670225) (lf 93468018163726) (lf 3288670225) (lf 3288670225)) (lf 5436416017) (lf 136905775308983)) (node (node (lf 5838921751) (lf 9529729038) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 127553281785876) (lf 30239992635415) (lf 30239992635415)) (lf 122609976631447) (lf 3358983)) (node (node (lf 270365) (lf 8707493781512778776584) (lf 270365) (lf 270365)) (node (lf 4094124061) (lf 93469494558756) (lf 4094124061) (lf 4094124061)) (lf 6376054863) (lf 5829873768000938803216)) (node (node (lf 102266259726474) (lf 6272559594774731063308) (lf 102266259726474) (lf 102266259726474)) (node (lf 57729259970569) (lf 8781532982476628590642) (lf 57729259970569) (lf 57729259970569)) (lf 16175177901) (lf 9150359765465805717532)))) (node (node (node (node (lf 4899086345) (lf 9150422815860589019164) (lf 4899086345) (lf 4899086345)) (node (lf 130303739125901) (lf 93467883945996) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448837) (lf 130855037943876) (lf 5436448837) (lf 5436448837)) (lf 1144046262788145326)) (node (node (lf 97316511015049) (lf 8043681238323460374586) (lf 97316511015049) (lf 97316511015049)) (node (lf 837769598330101906) (lf 135249460641806) (lf 837769598330101906) (lf 837769598330101906)) (lf 119861130461395) (lf 2056315)) (node (node (lf 119307280490633) (lf 801730904430362660) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 9002749780780306956310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14564384921) (lf 3457321)) (node (node (lf 3691372583) (lf 90169080578056) (lf 3691372583) (lf 3691372583)) (node (lf 8523341879) (lf 97867675353126) (lf 8523341879) (lf 8523341879)) (lf 106390194915959185433296928) (lf 7527055287578597376016))) (node (node (node (lf 11476770955) (lf 8043555122140730982430) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 115458116829196) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 129757942218856) (lf 121509793800333) (lf 121509793800333)) (lf 1085498367919390896)) (node (node (lf 945853788350218387) (lf 725157614459142152) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025198314593222676) (lf 7231799298206673846292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 119311307530437) (lf 16443613373)) (node (node (lf 6241361941) (lf 1044928582843695146) (lf 6241361941) (lf 6241361941)) (node (lf 12416524441) (lf 97866601611286) (lf 12416524441) (lf 12416524441)) (lf 8255135827) (lf 3359055)) (node (node (lf 92919941079177) (lf 7748515291257270468616) (lf 92919941079177) (lf 92919941079177)) (node (lf 499761) (lf 9003083055948826001446) (lf 499761) (lf 499761)) (lf 1958055) (lf 8043492068447412797464))) (node (node (node (lf 112711552868493) (lf 8855274911780210950174) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 7748299121773691174926) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491791) (lf 9076843034835289964626) (lf 131406606491791) (lf 131406606491791)) (lf 69827109511223)) (node (node (lf 954848893111279762) (lf 738667307118895116) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 134702322458773) (lf 93468420816916) (lf 134702322458773) (lf 134702322458773)) (lf 9002984002601856041108) (lf 140203773386943)) (node (node (lf 6375858207) (lf 16375619700) (lf 6375858207) (lf 6375858207)) (node (lf 138001394393259) (lf 8560235088593331830806) (lf 138001394393259) (lf 138001394393259)) (lf 1810651) (lf 3539313)) (node (node (lf 32438747504683) (lf 8781596009781667708936) (lf 32438747504683) (lf 32438747504683)) (node (lf 5100863557) (lf 137450362978346) (lf 5100863557) (lf 5100863557)) (lf 136905372803273) (lf 7895918118056491204636))) (node (node (node (lf 87420906365067) (lf 8043618178033072422952) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 7748434229762512535566) (lf 11879702673) (lf 11879702673)) (lf 16174948559) (lf 16577650871)) (node (node (lf 118209782210711) (lf 1044923633766301710) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 135249863294996) (lf 101717107957927) (lf 101717107957927)) (lf 9076798002144061571222) (lf 3440913)) (node (node (lf 1319069) (lf 7231763262812585050120) (lf 1319069) (lf 1319069)) (node (lf 12685107381) (lf 8560090981101837107236) (lf 12685107381) (lf 12685107381)) (lf 14967070935) (lf 6862891436130552741904)) (node (node (lf 24741897609229) (lf 8559955859918876213260) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 129754318340146) (lf 114912455598217) (lf 114912455598217)) (lf 1957999) (lf 8043564128240474112028)))) (node (node (node (node (lf 40133852274697) (lf 8855355975473992138780) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460010125) (lf 7748434228663000907788) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315497029) (lf 8560235113882099269700) (lf 7315497029) (lf 7315497029)) (lf 62129722695761)) (node (node (lf 114910844559497) (lf 8043744288718243676218) (lf 114910844559497) (lf 114910844559497)) (node (lf 102266796662930) (lf 8781596013080202592270) (lf 102266796662930) (lf 102266796662930)) (lf 1744981) (lf 8255127610)) (node (node (lf 7969822190145161560200) (lf 11006910500) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825639465) (lf 7748380190965030502422) (lf 3825639465) (lf 3825639465)) (lf 16711885001) (lf 3391797)) (node (node (lf 12282306727) (lf 93467615510536) (lf 12282306727) (lf 12282306727)) (node (lf 12819325103) (lf 7748515307749944885286) (lf 12819325103) (lf 12819325103)) (lf 1826977) (lf 7527172381168909221904))) (node (node (node (lf 24740957921293) (lf 8043564129339985739806) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 134149814779916) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989720716) (lf 137454523727976) (lf 990906280989720716) (lf 990906280989720716)) (lf 66528305913909)) (node (node (lf 46732801155093) (lf 738678858701897736) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995749) (lf 8707538824106122330132) (lf 103915996995749) (lf 103915996995749)) (lf 121510330785941) (lf 137454792966332)) (node (node (lf 103914386137229) (lf 1044932980890206258) (lf 103914386137229) (lf 103914386137229)) (node (lf 1531963) (lf 107762206408726) (lf 1531963) (lf 1531963)) (lf 122060556427474) (lf 3375457)) (node (node (lf 128104447402121) (lf 9002893888271801679880) (lf 128104447402121) (lf 128104447402121)) (node (lf 1564849) (lf 8707664936990316838954) (lf 1564849) (lf 1564849)) (lf 66528037642313) (lf 7527172385566955733016))) (node (node (node (lf 918828891648401546) (lf 7896107270340352737310) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7010555477762724118670) (lf 9224038647673139658766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065200782) (lf 9076861049233799479378) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 69277286588470)) (node (node (lf 1237015) (lf 9396297740) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 7231925398996240449556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 65426915254355) (lf 1148553160883421374)) (node (node (lf 122608365592727) (lf 1071984265468428392) (lf 122608365592727) (lf 122608365592727)) (node (lf 138001260109995) (lf 9224317875248083648534) (lf 138001260109995) (lf 138001260109995)) (lf 14832803997) (lf 3473785)) (node (node (lf 102816082665643) (lf 8781713103371979554824) (lf 102816082665643) (lf 102816082665643)) (node (lf 116561924391109) (lf 9002956957358282653738) (lf 116561924391109) (lf 116561924391109)) (lf 1117024664621220008) (lf 9371657643955939688476))) (node (node (node (lf 783713206245908618) (lf 8043618180232095678508) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879653521) (lf 7748515294555805351950) (lf 11879653521) (lf 11879653521)) (lf 14027432081) (lf 66528440295513)) (node (node (lf 963870386419859607) (lf 1125988427461771284) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015642841255) (lf 9076743921558627172372) (lf 105015642841255) (lf 105015642841255)) (lf 5973401685) (lf 3375385)) (node (node (lf 2953117733) (lf 9002650693891923230728) (lf 2953117733) (lf 2953117733)) (node (lf 12685058221) (lf 129753378816036) (lf 12685058221) (lf 12685058221)) (lf 14967038159) (lf 6198817656675055681552)) (node (node (lf 59926403964941) (lf 9076464693983683182604) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 137450899849266) (lf 128107132035209) (lf 128107132035209)) (lf 69276749652014) (lf 8043591149838238384156))))))
set_option maxRecDepth 524288 in
private def p30482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35d620f83da9ae707fc21385ea9ae310442478415083e127c1f38b9c942b28546b7c67d0c8135b61f48d6b882a0f8a6b4c427081d357620f83d691c70b944714d5181620a7a695c535082534a615081829a4b060c66fc2a10539330629a84908ed3188c3aec7510e811d1e0b787468ea70e4466f474b88de34a23a2c50b1a551d0e0588d248d970cc466046878dc61a1a342c6e30d0904f60b7813c8d931b8436446838dc21b2a0b9c6e30d0502460b98090811b05cc04646278dca189a084c171021104160b88104820f05c408346238dca188a379c7530de51ce63a987388e6b1d4c39a46f18eba1bc2008c7690021165e3a585968e831d142cb473f8e86165a395c7410b2d1ca639f859687731cac1dc46ef8e520ee2008c6ef00211bce37980108de31bc4008408f82e6023a0acc16d02b1348e2bc8d229a4f05ec6934d1f82f6347a0efc37903bd22960b988a499df1b946774ce382ee338a670c17519c1330e1988cc2815305ec05440a382f6028a050c17b0141029e0bd80a6828f05dc0a340a582f602920a2c1770289050e0bb8142829305dc0a4416982ea05a20b2c17502c9047e0bc811e823705e408d416382ea058a0b3c17502cd2dde01b8d50880f05ec20340f382f203ca02cc38500b11d6e1f485c68e2b1d7438a472d8772165c3ad872c96eb13441f348e38cc6124436188bd8a4a1aaa39bcd6517ee1cdc6008d5b16e91cde39b88bd11af07e40ec48bd96ee14260ec800d001214d4284473796e607e46ae47238e460ee2397c3b90e5e1cb2398c6c30d5514260ff81f10922123c208841309c2137c20a84190846107c2f184530e721cdc3a987690e8a1cc41f885c70a12235c45e88e31acf00d4049805e9acb0d2c6454d63812602026b0c1f91abf07646aec19302fd356e0d48d5983f205fa32dc28d0cb612426abc5330825118e11f823d17211176231859d08b920f60a6883c8e3b1da438e4819807220626aac0390649354e29284129aa3085c0f64d4f8cfa19826a6c1f903b5352e36286a09a9314e42094d478a6e12426a2c1f703b5350e18281009a8302cc0014d3f85de0a3269ec6c50c05196e32d86a09a770d440ee4d39888e103a69bc23703b134d60ff81da9a6710542074d31836e062a3d1c33f03b91e5e11981d88f0f1e5c3d180750f0d34be036806f107d34b629c84108f4320ec3d04d2b82de02f419181089a53007c136803f1a05349e13d80a4822b045406c4d2586020a7c1d080f8880f121414180a6880b10142d384069a4711cc22d4d2188f615542d646258dca189268fc483014934763278d1b8aba1af266dc3350c961a420efc1df19b5346613d822c8e9302d424e40f381e60cb43a44d178b3216742214d1582da119403a8cfb8b2e33ec0ac45098dc614242cb4d138be60f9a688c16f06ea00fc09e4d0f855e0acc5704d0d815e131424d47498a2e046a192c25103dd06c619281b08df71d2437d48a584e211c404648738b7213ea42dc4d107c9206612880868e231d2438847df90b620b440c81270fbd216e439885b02462292659ccb30c4d21ce092812110e5342e1a881da9a130a3c1b14d078072000a682c36303d91c5e3a987168e0305c438047038eba1c0a393c7270771340e0b8810901223406381875d0ded33fe3b087078e921c1a67ec0af093133ee389873e8df3165c381875d0e851ba637486f88e271da4389470182121c0409e4cf9869e0a3267bc1b7031933d608580ab01f91bf61fe83e28ddb1bb437e4765867e076a385c0b500051c0638587650e011d4637487508e671d4c3994cf3806e000a678c1c90315015602a800299df09c4238862699db17542004ceb87ba1002384c6ed0e1133a621084108f2310840fb808b0f21339e159818299cb07c40ec4ce38ab20522670c3a102cd33562ec869499a3061466a474799a204f225ac5970e8e12d266fc6e10a8e1a642cb86c90ece1cfa065c38102ee032c0a34cdd893214fa66dc2730459336628c84d499af120431d48858aa615541f347258e4a0ee242ec61b0c0120ee42e806f00da20ea42ec85d00d6221266ac1cd0b66074a667cccf0771334e0c281d28eb71bb43a546e78dce1d6a668c5970e161d943a047198eca1c6202cc1770ac601640a447478e821cee3b2873a8dd71bac3a38596999f1c8c3b3c7690ecd2e3629a8b8c8e3f1d9438f4ccd8a3e1a4a5dcc34f1771332e1ad82ff053133261ad82ff053d331e2ee8694998b09e41bf8185044d1c863ae8720998706141bf82da99830dfc13c83ce823305e408c492192420f3a5cacb9506962e3a65fc2cb197b06d40c64cbb8a3a04760bc811c9973087c10c83ce82c305d41d08160996f0d7c0f74cb58eca1c2a659c3b90ea21d4c3944cb18dca179a657c4c3093532b605680028e7b1da439e4cab8e9a32a63b48736994f0b5c0c74ca5846e0772651c14b025d32862238412993f0abc0c14c9d882a0f6a64dc4a5091d326611c81d8992f02ac0014c9583520602402c1331009324e21384109923000c0f1818e991f04cc0634c8d815e000a645c2f105193226157828a990f04cc0964c8585620a2a641c4c307cd32060f881da98ff00d40414c7d882a31ee292841098f3107c2084c7786960a3263ac0350126020a639c0b1000531c6101842718df04cc0254c6d806a000a635c23903b9) (ReplayFast.packedGroup 6 0x31f44bf8c1703f2076c19f8dd9082a0f9c2608b0319ce060c15082ad19623032581c4c109862c0c5854d6b95c62cfc5f48d5b85e6364269cc3830d812586197869087c3126c24c83e10a7a2582692c5b710f932c605a829c98fb21f42848bb38b6e30ba18cc49b0932144c1fa893a862b0c641de831490fb21f465843df893631f41ef487d976635cc43e8a0b1a4a02cc05a8b1116e60bd463b4d2598da375a658c87d183f14245bd4bb390fa2daa5cdc4110a4a2e5624d849f07b52b46179828c94270bcc63b44bf815e12fc24d487d83f221f44bfc41f0bd522f626e849c90fb142443e88bd12fe284c50ac5af182d284e0fc8ddb0b5e284c20a8dd894271bf41f384c30982261467389e292ff142443e88bd12fe07540fc81db1ae20cfc6928b9492ff07e42d78a1503b6284c4b9c49b0a4a24ae208841507cd22f660881f903b208cc2d78bb31bb608dc4eb8a9f1ae60ff45248d6b1a7231d243ec653125621f445e85ba92c7126c24b80b30b020f944b0c51309f522f60fc81d9046e08cc0ed833f1bb235cc20a8961117a1494209844712c6356c5408c751459258e0fc8ddb1ab626e245ecd7303f2076411b823303b60cfc6ed86ab0d861b443698963117a25cc24e8001016605940438d5b150125ce32984dd0a22198c27d82e505e235444d58a1b18ea29ca4b1c49b092e02cc05a84dd0cc60bd41788b3492c3376c4b083e307ce146426184c1092a258c1fb893b02f20f340bd83cb039e00aa4b1c97318da258c673897092e725fc673897292c308cc6ed85e10d561b0c36886d3117a0f8c329896109ba144c33184fb05ca0bc40598d51143a31b453a4961893a125c62a80010166146425d86c102ca0f1c1c48387010e16b403083f712c121f643e8ba8942b130c2608ad0942702d41a58b9a927714ec29e85ac90fb24ac5ce8dd9082a07e40ed833f0ca622f41f183e710fa124c28985e10d561b4427d80b3093612ec26086c1078e32c243ecdd9082a35cc0fc81db0bc2315443e840d127614ec29e83e7093e146424a8003183e31b450a8a12983f17840ea803b183e32c62d683f71bbd307e1e683c702ee05ec114806292770cfc0fc85e10d56127424b86d10da602cc25d81650d820e241c387ed024220da43ec4130a4a127424b80b5015e12ec3608383070e2eac687887c917b111c30788bd082524ae284892b183e356c5cf492b8a1224ec4958d5b185524ae0fc81d90466076c19f8bb1125632c46ec841507c60f9c1fb83fb093e35bc5da84cd0b5a1b4435585791b3b185c30c85e69ae302d45ca4bb787761b7a568cbb719ce2b42658cbb11b42266a581c49f09862c0a62ac4c107cd2c0e6b78b02927714245d98d5b18a914262848daa91c7001453445098a12238c6b845098a1216cc47183d11b3a330426f84e116fa246c48f81af1b55238e2848d9d03f207646ee81db046a08ec65881fd02fe060c0d2831f06d624ec0fc81d903b60cfc11988e292771064211833f09be138c39689051b160d2c49d4deb8c36172a6f3c6910bbd37961798d949ba300443944dbd87fa0f926cecd9d0a111a0629a848e8a1336ac34085091ae3107c5bc450983f217ac0fc8d7103b208e411b82331bb61a042848427083e28c454289bd006a024c04184471a551a0628486811b7a37946f38dd11b55379e6f38daa9bd3186c2f24de7923e246c27084df07a210540d78b7d0dfa37526e8c23903b2178c6e886009bcb2e046dec1f91bb6076411c8dbd1396378e37e8de1882a36aa6edc1a702fd36f60fc81d90472356c61c46c7847a0762340c5091b7a2daa0fec52f0896104a0d7c61b07e21a040fa81fd084606ba340c23b0d8e17fa1f8c61b0bcd06be20c872d0e821a0439985c70b9206bc1f84dbd9bb6376420a8dbd0919377e5d28da11331377620785f90bd1376e0fc8d8183aa137c27184e103b235cc5d48b1d141e118c5358c6d1b0202c45cb4dd983f217aa6ebc00d14d1375600489968e73114c39c87409ba7104419f88bc9ba310342484dcf883e103a6e6c3e507c614442ad85ac9b97145434845098b5e14226e4c10b0061365615782888a1317842848d888e6f0fa424f83e48a1317dc2f084890e6e36546608d5b1ae617dc6cd8a0b016231b453482370a11371e19f82989b2b17dc2f084890e6e33046ca8b7d016207e40ec8d73046e371651c8c6d151d35f60fc8182872f198432e86e1072e35f43414dc38a6a3706208848f1b7f10546dec49f07cd36ee0f88dbb034a062a6ddc4150bc60f8c1f485ca9b7310541f3849f1add36de0db81869b6b19f43224db3858e32f46658cb9031d36c61aa829c9b5f304c6d6c41f1b5714d42084cbd859a32f26d4c2b10511369e168818e9b4b10dc1f34da38542061a6cec5b71b3936860fc8d969b3b36745c04d9f854219426cec1f903b6330419f84e3169e0d2c6c58bf891c7238c0d14d9b89c62c426ccc41f094e0f6a6cbc1ad02fd36562718b4a99bf076c0c1833f19bd364e1c386c09b230ab41444d8f895212326c6c33f1b1702c4182829e9b1335c45d34d87869635da6c2c3790459360e252848c9ae314d46b846218c4207d42f44d81925214d41a58411082604bc0ee84231a2b0e6468a4d7f8216035a6bec6eb0ed535ee30c85e48cff19fc3964d798cfa12a43224d778516076c15081f1031d)) (q (ReplayFast.packedGroup 6 0xc233fc6fd0c430d0c6d1452d8bba19421a1c00913950bae1ef85e303ea30e42f082eb03b607c40c782a1068614b42f5c4110a4a2fe405a8dff1be62c2a296c41f117a36ec6f98e0918510d0e1ef8d7705d70f7c2f181f51872178419f834b0d4625044a18343068e22f4310840f082214942b4852d0e9a1aac2f58c0d0d8607c42f2818f0c3e193c24d84970166137459e86630cba0bac33f48bd883e258a351c0b51be632c414f8e1105ca1b0c35188bd0cc5258e20a8bef1b720f9c2608c0c8da307c40c782a1082a0f9c1eac49f0c8d07d62d786d10bc60f7c0fa81d903ba35cc0f8833f07aa062c006800f034a066417282f1183e287453a8e17166d0f5619f896307be16dc5ce841f0822149435586c30bca0f5405a8dd28e9b19f43a643d5893a126c26e849f0cba16fc1ea474d8d561b0c32e864109ba127c24b41f59be21b442f1896303b235cc0fa8a61083e373c20885690bca11a4312874d195200342294a61801a2a02368c5e31672383c11b823307be1784539841f1b9e1044223852517da17ac0f881d70316063c1988b950d863544327849b092e000405984dd19161b4433182f514c129ce1ef85e114e602d46ff8df3161614ec3604b0b9616126a539c9631ae617845398c7f1aca286a63fc035000602cc3688e1d0a4a104c2238c7f1b3a185a70ec6ab067e322c5f446d18da21b4c3078e1a94e735945394e0f8466258c1ef85e11c1e16dc5ce841f1b9e1044223852517da17ac36181f10316063c1988d51016a127426e865d0cfa2eaa707c5b71beb374c6f9c0b51be9374e6c38b96967308cc2f18df1046e2ce26bdc27904592ce66b9896307be1784540841f1b9e104422385250bd607c40c5818f06622fb459c8d51172b02d45ca4d518706354469c4b39858e2ce25f6cd7b0c2d2ce6361864f0936125c05984dd1672198a540ca2d150200d40018d65016a2fb26cec485012a18ea6a8c4bf05b9258e1ef85e10ca636746a881d903ba07c46dd833f031e104429286ab1be6258a6a8ce0f1b3a0f7c2f08dd303b207740f881ff067e063c70886110da21b4c307800d1aa1374e32984c11be60f9c20a8dd303b9384e63d86aa9c1f36741ef8df11c2618440ec81dd1b76374a6f8c5b71749367611983df0bc2194c6b98df11c2608dc6ce81f10316063c66b86170da21b4c6f98d511b761044292896392c612ec69c4d9d8466384c2f083df1be2367436886d31c1d385e0598c6c9c1f08dc6b982330ca637cc6a88e0f1c2e28fa70dc165010d3866199832902ce03e270bca9518ea385600489cc9b8b00244b64d5194722a3c6a88dc49c2717841ef8df10b6e194c70981f10316063c66b82a10c2e37cc5d28e091755384e2f083df1be216dc3298d9d174a383c6f98baa9c1f36e42f54df389821a8c4b14d51806a021c05981648e730dfc13983ce8bc71ce42f18c2e935f26bc6a8898e8e7337cc0d28e0f0bc61ce400781dd03320cfc17282f117e635445a44df387be062c0f88df29c231aac2ab8d389c1f178c706c5b7174537ce39c81d88bc7178c6f94da38b662ea2672c67d0b99178e2d785e2963f00244d645e3963e1ce46e183df03b233942f18daa99cb07640f883df1b5a33940c781a5058e06641788be88bc707c420f85e31826306433e85c90c8606946d14e0b85e20a22704c67d0c85381e178819899af335c14083e308fa18ea672cce5031538164f4800512d1380e213841f143538062528ad29bff0afc6d84dfd831a37ee1508288963f17842db8d888e732c7c39c85af185d09f613e86369bf300244e24b1f963e37ca6fac2c71bd92c7e2d787398e722c7c6178d731be937de08580d89beb08cc6158a371822373c22385b7174608dc5468c75173337bc4e24b1f8e7230bc39c8df494db29145ab8a9b14da02c46364a6d9b0e3002508cb1f142229b463680b11b0e2e626facd7307be08cc2f08a370b6e2e8c11b8a8d1be2002463a89c48e731ce46f9cdc31b5a305a39ccdc30bc216dc6c482371982137c27085350822104c211841f083225144a4873896730bd41788b389be3111c307840f0826105429283e70d560cfc1be855d03b61b040f8864f031d333e66786829bdf0fbc6ae4ded831e0a740f887649bbf0cc40e84d91858e0a6a66bccd7050209f40c54d71800a26626b5c1c7059606324f6c1c7059a063243ec47f1a4d14262588d7487bf0f7c4f685091ad607640ff887d1adf103c2f1860090fb113c43e4d6b87be27b4284823d1ad637740ff887d94d2282c43e8c6c9ad727b42848d6b10fb02cc05a887c9ad7109c1ef823d0a1229a46368a0a983f02d414f49ed983e14261ef81f903b2377420f850913da35bc05980b5015e35aa6b7c3df13da07e40ec8ddd083e109c11e8a7d18da28a25dbc239173927b628483df03f207646ee8427082a08f411c823303b60cfc2fb85e10ca62edc00080b51ade16cc1f384bb0982125435586c10bce0eec1c383890c361b7c03085850b12021c4f64d6f86962e5a5dbc1f903b2076c19f85f70bc2194c5db8525082617e42f34bb78936127435584bb09821b042c08bb69a4b31b44b4450987be07e40ec82390a122e8c0fc85b307e230aa1efc3df1a4a2e0263ec49f1ae92c2e2ae86c09607127c24d487d9622284c5b943df90fa16cc581431986320f7a581cd2503f2) (ReplayFast.packedGroup 6 0x5dc0bc87b702421ec276dc5a5078e1a5c35f4ed98b560f342ec863a9daf023c37486ee8193032408d4ed5853e0a741d48ed386520c5a768c3ad0c2209942dc86de9d9f09cc1184ecd8ab2051a765c353053a00040f64ec986660344763c51d023d3b162d786de9d8703dc2c181649d830cd432686949d7f09ec0544ebd84ae07ba2aac5550885181e30384770c713aee1118e8d087238be71785f49d73031c092828a9d6f127c06d4eb584a6091c1e74eb3853a0ca414f4eb1855a3abe0c1828b03e20cfc0f64e41873a063c720818c9c5311cc1b4849d1c52126a756c4b707c93aae253848e9d530d6c1818c1e9d4f0cfc1454ea5840605fa751c17b02ee0172750c2c703193a7e0bd817501013a762ea81ce9d371c0c39348738b52167c4394e9983e2060a74bc0bd07b13a5600488b49d270fbc4644e91818a00641ec4e8f87de0f62746c223031d11160e283cf041a11140f6422f805600c42418d26845708ac1e2822e9d170ca40c64d01806200ac28984830b5913f6193850f020e340404744f989fa166c27c4e898a2613d2743c06b07320562742c417083a1cfa741c32b04ea066c0e84173864e05ca0b4c58902d135c60068d709c7b02d471e829f1d0305841d0816709de3a0271ec0b5074e38f40b38e818afa127273fc22104360f3a73ec3831a3939ee28a868c9cf339e4199818c9cf300ac68f8c0c9cef1aec36085990aae1b7c3554e7594ea39ce2278bf89ce30ebc2c481669cdf07b40f7820d0412093c1e74ded841e37b2736c2110be937b60f581ed1bda31fa735c51f0a360f92734c5770b5a144c28883e49ccf10841eb4e618b06250a63fc20f18fe3964730818e9ccb14cc2474e6383da07ac0c5818f1cbe0ddc7314e6186ee3982731c39f1cc309d41e74e5f831e0cc40c54e5d838a063272dc3ef07ad39661078c7f0662063a72bc51109f5120624086389cab06dc729c18b06fe0632728c20d1c9f0e0c0c7444586ee063a220c4450b461102508c5150d2916162c28a109c9b06f40d14e4b893e1942724c5dd03a5391e0f7837903d539162278412842b0854721c35703d939061958e3a9c7f07bc71d81ea9c7b0e9c07b858302d138ee13c8379079d38e629c86a09c6f068c1ce81ee920308240f548bb920222ec71ac17b02f238d247cc13311f136760ba81791b3938d60db802a9c67094403f4e3182f605e40154e2f870617b468e83e69c5b17d41c185610d79348605784c307ce0f9424c849b07f615dc6904633890218ca715c58302c538a6288857f0b59389e16382989c4b00d40498d6700ba0e140a340a38152028c13b8d8092c319b44b0466f8cde2582711c5150d25388605984f10931331e19c8cc69c3f0e1c2f986be9c3b148c19d811e9c1f148c28b86788b9f173c31d4df3827e0352670c58319c137c621c83e29bdb00dc0f5839f03d90da62aa855b09350d9e31485f485c30d9c1dd836885bf0b841e182de9b77082c0f54db9893e123a41bc34d051520d6254848e8f5f1f5c07187ae8f571f2c07287aa903b20744328121113120ce3e28837024a20ca3dcc83501c21ee26d9c093005936be0d285cc9b470bbc1444caf815e32ba6cec30501f1360601c81ea9adf12941ec45c38b8605fa6a1c0b11a853546271849099b308f40ee4c7f841e062a614c2f30cc130360db803097df130c16e465d8d8a19725f6c34d03b92ede1598180976307dc6734b9585ca307a59ec1f10f2d2ce633e865c961707c40bf448b894a122a540c217006e07aa539c421081d29b624f83d894c30d346454a4b83ee05fa518c34d0519284630a86de935f0294051827f0061266e0a28149070203624c5c55f06f605224b1c5530a8125761c2822c92870eac0b3494180520cdc08f48bd8c3617a22e4c009001e262a206c67d0b9106be0d785b30819188613b80a8881b0f7c0d780f3081a2e8c11c81d903e2062c0e48df8881b36b420644df8012003c4c6440d87be06bc310840d03b207c45ce818b001207244da440d81e618845db41af81e606bc26f841f0819137e31081af182110366f48c2a83fb02c414e41af8c4203cc6d58d2b083e07f42068daf128a252424884df035d1d3648583ce8cff145c08f462187be03cc2f186210e9a07c40ff818b034a06e40e48dc31b0e19fc508800713351d362fb81d9047237742d9841507ce127c5d18d81091919fe11c81dd03320024007833f05ca26ba310c0f30bc60f7c31081f103fe062c6e1867f0d4736ec6f4467f94da001c4e981b7001e2ec2310c67f0c4203cc1ef81d90472377420a842707ce0f8c6e183f1180229145d8895d015a36cc2ae8cd88cff188407985e307be000c33f81f103fe063c0c581a50d4600d46e18a45143e186c2e482c70cfa292a351cdc3153629dc30d85c9058e19f4550467f87be000c31080f303b23774213867f006a370c5228a1f1b7237b41638a4a8cff07646ee85e307be370c54d8a771b7237b41638aa08c43361c1ef45eb89c612322f1c44f047a35bc0ec42eb883e2e6a0fac49f0a4a126a079c2eb07be07d42f185e11b4600346c380f30cfe17aa079c3df05d6361c07981db03e2062c0e482eb03ea188233fc427083e2fbc5188a85063302d463640f387be0bac0fa85e3067e19fc20a84110a4a2fe44a980b519620b1414f8319093a18841ee80f30392))) (q (q (ReplayFast.packedGroup 6 0x5d40b981b10f5a3b6c2d483cb0a161414286885110a6212c2ee86490d2917760ba82b702f61e0c0bc85dd105e0074355802b11a11b360ba817b0f0616ac1e6847108de215c42585d70c7514a60d8817502ee05cc3e6854b02d6165c38481b102e614a43d645858d2a16c4348452982ea05ec3c181770f9a0f1c2d286c10c92192c428884106421fda0b9c3c70b4a05cc77642418b560f343a2417382ee06c409185ab079a05cc382881482e705dc0d881230f5a3b6c2d4859f079605d41e08179048205cc29488170cd20adc40180ff01c62444366882a8a5305ec0bb81230eee1fc403584710dca15b43d6816b0a1e14a4394871301c23a1a294c1770b5205ec0ba83c70b5616942a38529101e1b042d7860f010a23dc47a85bf0982100440541738362048c0bb82410fe205ec3bb856d0f5a167c1e385a507821b7c2c28653102e143c360863d02e619c433987591022200c38980ed1d0d090612081b10ada048c3d6859f02ee0f1c2d283cd0782184436f86530b0a205c28786c10c7a05cc3388ed10ce61d64408806510061c4c07681588b0b167c1e086df02ee048c3d683cb02ea0f1c2d283cd02f219a415b880301fe038c486890f0c361d3434486c0848305ec0bb81b102461ddc3d6817507660e6c0a9814f07320e543ef87f1100616143348815102e11c400a84fc836306c42d583cd048222843a2c6370e2f16bc31d424182f206c43de82411146143c193871702ee204c0bd879d02ea21541e5816b079a09c423887450e2a0dcc1ba81350272223443f8d030026007466888768e8b05e43de817b0f3a05d442a81770736054c0a78399072a1f7c27e888311263ba4009801d1d0621da38ac71508e209c439683b9026e04ec37d8707114a0534082471584e2055c0aa815107721bec3838ede84831c5c0d881790f7a0f1c2d2824106421c5238bc1b102ea05dc2d583cd0dca1b8445087df0e0b181431b424183621c7438b824102f21ef40bb881302f61e740b583c70b4a0ee4383870510ee00743a2889d0c921b02382c1b10e3a1c5c120817b0f3a3b64382847111411c760ba885502ee0e6c1ca87df0cd2224a38bc1770362204c1e385a506e61c56457888c8e0b05e43de8177102605ec3ce817510aa16a40b583b90e0e1b9c44b8cc70c9222742a7850b017a1cb40a881048dcf1c1c37d850d0ebd09060bd879d04de09c443b8ed9114106c676d817b02ea05ac0bb87b7048204841b78789036216342ca850b0a0a1434287886b10da21844388243056e1f7c33383230e5e09bc13888310fca21ba191c5a902ea0c8c19088311086193466346678b520f2c3b686c90ca6192434842b78b52167c1e583c10cce20aa121c17502ee0e2c1c888490cd21f7a0d8c175048204840bd878906de1edc76d83cb02d605dc1e382b7106200741378323127e1f7c456886f0dca11c4121838b109219a443885c10e0a340c04880b901761bdc42186e70e2a1a1c0d8863d02fa0b8a382c32304de00740ba8177078e0f3401e803f026620cc08482310e0a05f438b81b084870c8c137801d0772090c37d871c915b05ec0ba878902d616ac1e686370c1616144338085107e11ac697838d115a3b5a49fc7b7064605ec0ba81210f1209bc00e836f02d616ac1e686e10722090c39783b902661db437d80910b1e11c4341886f0bee18da15bc175048204843db83c70b4a0adc193832110e2210c457c64b0d8119a62d4859f07960f04334882b9d8a1a4a15bc241024205d40bb82b7071a0e2c1c8883f10921f7c410c59f0782184440dc6730dbd16162d583cd0c1a18da15bc241024205ec0ba8789078e16ac2d283cd056e099c138883f10de18dc3068eec856f09040908175056e210c3db817b0f1205ac2c2836f0e4e1c0c1e385a50d82193c3fb886a856f05ac12081210b0a0dbc39387030f6e02ec15b81088fef02f400a81088fcb16ac1e685db0c751d7e00f846f0e43042438ec133012116160ba86e50dc621bc76c8870856f09040ba81210f6e05ec00a878884831edc1e5817b02ea05ac0bb83c70b4a0f340bc87d90ef60e3c360863d0482192c32487ff01ba208c1b58321017e142c45782430fca3b6441482710e4e1c0c3908109056e004c00f817d1c92206a121c01d04de3a6c08442418b4a0f1c0bb86c10c7a05d43ec838f02f61dec3db85ab079a20ac193850f1dd618ec414827108e23bbc120836d06d60d043f687ff04861f9400e85c10d0e24fc3af82c70dd208c401e809084870f2c1e383cd030a08a411881cf006e06740f7424182ee05ec3bd847104e2143c19386e30c7a05d43ec859f02d60f04397872307721d8c3ab87130e3a1bec34381730b7e194c40d86df0bee188c7798243048201ac03687f70b0a2082120c5f702ee090430887f69de705dc0bd877b02ea1f642d485ab02aa023c778c0130811090e2cf83c10ca61b7c2fb817702f61dec13881750fb2090c3fb81d90b0a07fc410806d1149090e743806b001e090a777c5a5078e3bb635586be9dd716941e386bf0d563ba62cf83c10b623b12773c0b5053e19d43a44ee582f605e40164ee38db616d436e4ee182f605d43c1827110ad205e0ba817710b2048c40b47b382f605d43c1847108d6215c305884e8f5b05d40bb81790f5a048c3d94edf914a04cc0824edd9056048443847b782ea) (ReplayFast.packedGroup 6 0x21ac3b48861056e0c8c3ef872f0cce1a5c32486bc826b05d405d81210f6e04d418d8327064221243b48843027719a409cc3c70b4a192c09bc6ab0d7904d60bd8175017604843c4836f0f6e05cc2f085a902d605dc2d586ef0e4a0ee439a8751196a1c1c3738861026a04e409d872d0aa204dc2a7881d021221ac2f6801307ba18a420585bd0fc904ee05d81730bc2162c09d86230c5205ec0ba80bb02421e243db81730bc205dc2f785ed1066219401f8d111d2e10b209dc06502ea02ec090859f0b5617dc228846110cd04e60b580bb06de04d437786e902f605d4090878902e605dc046803f008220cc2f9881c826b05ec0ba80bb02421e240b98177017b11b4238881d0bda18a205dc17302f605d40b58177079a05e442a87bd0f3a04d405d80bd027a1da4371850f02721ab41d987df07361c5445081570b7a04ec303889a827705ac0ba885502f61e740bc87bd027a1da4371850f017a04d40bb817302721ab41d987df07361c54450857508d601b409d826d0bde21fa09dc6ef0e5a1ba409d808c827305e43de813d0ed2143c37180bd026a05ec3ce817510aa05ac09c88a104e211c438a8153029e0e641ca84fd11061d64009801d003e21dc44b85d51d05081e30685dd0c7104e605d817b0f3a05cc0bb813910fe00fc47085ed00c5055e37186870ec617bc397826d10fd04f605e80bb026a05ec3ce81790f7a05cc2f085a9079605ac38e813d11621a542de87e5114233542eb887700660074466413d8e3a02f409a817b0f3a05e43de817510aa05cc0b581770d5a0ecc3ef86e1027a228438a850b0c92227209ec17502ee05cc35683b30bb21f7a05ec1790f7a0c9c1908769111a192c0bc87bd064e1da418d87590b52258205dc1790f7a16a431e80bb06360c9c3ac89610ed102ee0b983c70b4a18f435e817b0f3a04f443f803f04da04d40bc87bd02ea21542f085a90b3e0f2c0b583c106e602e409b80bd0176227444684db09aa0b8c16e866f016a05f460f8769093a1aac10386e30a1e19dc38c86df0e4a17dc308860502ae0e64307888a86e705ec3ce813d10fe09b409a81790f7a05ac1b985950b22143c68887690e221c741dc437382f61e7409e887f007e09b40bc87bd0b5205d40bb85ab0e96225c1b985930aa2153c681881d113a004c00e83dd10ee1754205437382f61e740bc87bd027a21fc3a58897007e09b431e813502ea21542d4816b1a221c043868711003a1c0c43b8105198e053c3b486e3077104f631e8139826a05ec3ce81790f7a05cc1e385a50bde17cc35e88a1113209c423880410aa204e4387813d017202f444e8373017622321b9c5a50b52135426d817b0f3a05e43de817307960f1c17182dd0422061443b86ab0cde173c05a801d1dce18dc3b48ed501be13f209cc17b0f3a11c413881730bc2167c2d586e90ea222943118065089e17dc22f889a826b05cc1da83b706ea04e41b9813510fe22342f788a10fda05ec3ce847102f21ef40b985e10b52024468186fb0a16143c3aa889d0ed2189c2de8ec08fdb05ec3ce8179002a1ef23f2c27108e232ca3d2c17702f61dec409817304da09c43f6876d8bde18a23aec4710eba33ba38fc17502ee05cc356871f017e048c3d681790c92192c06e8851017a1db205fc71f0f5a05cc356817702f2192432580dd101e1fe405f876d8a7223fa38fc1730d5a05d40bb8125024e1db43ef869902ea05e40bb87a70c92192c06e87d50f9202fc47f42b582ea05dc3ec838f0f6e18f40b58345069e192432588230ffe0c8405f87250e3e0ad2314c17502ee20a4090886e8bb31e942d483cb0d2605ec3ce81790f7a05cc31485d90bae21dc019801d11a2233c36288ca8f4b16ac1e686890b6a18e23b6c59f0782199436d47698ed2228a337c3cb0b520f1c5f787490cde307a3b5c21103d11da60ba81771db91d660ba81771126211409188028e9b07dc0c14717880200b2382c5b90b6e1b7a341c17b02ea219c3d2806b110d19c61e683c104be16dc131466384e2188a31bc17510aa0f341e0806500da01ac44d88830c26098a307c27108e21da22e7c0b5183e127418288728a531b14331446f816a32c468e849a8767167c1e08ee2848314cc20841b1889e103a0b9c3c70b4a3bb412081b102e6049c092817702f605d43b786110c1e1f1c04287d300de23c2120c17502ee06c40b98127024a09043ed81790f4e167c1e08eef0dbe19c42d8867301fe1f5c3e580e7121e243430d890a82e705ec0ba85ab079a05cc3c183b308e211bc42b85cf10950ece0d887ad0a52205c28783270e0a05d40bb81730f9a152c0bd87831db605ac2d583cd0e2e1f7c2b586eb0b2e1dac37687090e9a18dc2fb868307661d7c390884b003a1f94417474d83621eb429488170a1e05ac0ba817702e61f342a587050e2e1f7c2b5876c8e2f06c43d68529102e143c193870502ea05dc0b987cd0a9605ec3c1816b0b560f343a685970e2e18dc3ac47178b560f3438b817502e61c140d887ad0a52205c28781770f9a152c0b5874d0edb165c193817b0f061d6677080150e431c2437687208e9b06c40ba81730ace15a4429884f0e8b183c2cf83c10d9b19c436f45dd8b621b7a294c70502ea05cc0d881770d9a177429485670ad6214c15b87de8e0b05d40b981770b560f3437286e110ae1f7c774863a8bbb)) (q (ReplayFast.packedGroup 6 0x5ce05a849882d7158470f41598a4225020abc211031d055619b811a82a70e1c0a8c55d0d7d053e23a83e2827b0d4c75a413b874a09d41308265062e0c441e7803901620d4c14e86cb03d904e6058829a826f07ac01c8120826b15142cc8542824300040858cf519c203e205fc309053502f62ab86bc81770ccc06882dc8123088c0c5408f8bf21892033c6a90af61b7200fc3270d0900560ba8177002a1f7c05d801f024e049403385690fa6159c3a287d680cf02ec00f8125024e05d40bb8067002a1f7c1c587cb071a20843e3406782ea05dc05e80bb003e04940bc81270f4e0c9c287817b0ede1b8c0b985e10b5205ac2d58091017e20cc1b6808f0a92151c3e887d50bda019c3ed408f82d6023c2cb40bf82ee05ec0ba876f02d602fc2cb846d08e21f442f887da817f05d40bb8120812302f405d801f024a05d40bc8177024e1e9c193817b0ede1b8c0b9816b012220cc05f81218a9217cc3e840bf82ee05d405d801f024e05ac05e86e3024a05ec3b781790f4e0c9c0488833002a1f7c28781730bc2167c1e583cd0782023c3a087510bde1f6c138860f0eba04ec39685f70b7a1f0c1b586df0f9206142dc81ce81230db4136872e802b007c1c880bb017a04940ba817902ee049c3d3832702f61dbc37181730bc216a40b585ab002a15242a387d10faa17b42f987db10660db4033c7e50b7a16fc67587ce802b05cc05d801f024a049c04783910ad61a6436180bd02ea05e40bb87a7064e143c0bd876f0dc60f2c0b583c707821ca42cb87670e121b2432986570caa1f2c3eb8091002a041c06f8066812305d40bc81770f4e05ec3b785a90b3e13dc06f8015020d023e0bb817b02ea1dbc23684710fa217b43ed406786261aac237401f817605cc00f86ad0a72256a00fc0bb017e048c3d6812102e602ec04880bf024605dc2a4880d0a8e203c0bd8777003e205405e87ad0bc2019c047412182ee05ec00a8776811f05ec0bb877708e209c4193850f0b52169404786f70df61c0c3aa810919de02e42df84db07ba202a048c17b02ee02ec05f81230eee007c40a847104e215b405e87ad064e143c371816b0b2e1bb400a8121011d007e0bb80bb017e048c2b680bd0f5a143c37181730bc205ac0a781370fc604e42cb87410dda1cd42f787e9026a05ec0bb87770b5216ac1368043012210b4009801f07a2202c2ed840a827302ec05f8123027205ca09bc1730176048c0a7817b02ee1ddc2b680bd0f5a0c9c28786e302d604dc09e414f82ee152409a413d803a09bc09085970dda023a09cc17b02ee1ddc09bc46d026b17b440640bf826e05d405f882f02f61e0c05e80bb02e604e43d6817502f61e0c00e826f02ee1f342a583270a1e1b8c2f0859f02d60f0439087570b2e15a4427813b10ae04d430585dc8277170467740bf82ea05ec3c185ab079a02fc7708267107204dc2e8860d0c7102fe05f8136827311b4238884d0bda215a09bc3c70b4a04da05fc0bb02ea05dc3e6854b02f61e0c05e87ad064e143c37181730bc205ac05f81390b7a17443ae8856827305d40bb87cd02f61e0c2d4816b0b560f3409d88570c721ecc2cb86ed0e121c843af8138827717842cf83cb02d60f341e084710c1e165c2fb87210dbe004c2dc81d0817f05d405d87ad017a05cc2f0859f0782163c2b48567109e214c05f813510ae1b340ba81770f9a05ec3c183270a1e16a42d585f70cc61d543ab86e70e4204e6778884a826b16ac1e6860b0c7102fe0ba858f0bc216f405f86270ba2215a05fc17502ee1f340bd87830f5a0c9c3aa86e70baa212a05ec0bb017a048c0ba812510b21c7c05d80bd024a05d409188590b520f2c2c240bd817604d405f80bd079616a42d88694826b05d40bb8817024e1f7205ec0bb0b520f2c05f8690817702ec3d280bc824305340aa86f9020d02f60bb817b01761dec0ba87d900ce02f40bb80bb102605d43ec838f02f21ec40bd877b02d60f1c2d281210d2e0d1435e83b30fbe1b842ba82b50ed20c9c39186ef0e261ba40ac8007011d04860bb80bb02f21ec40bd877b002a02f40bb80bb102605d43ec838f02f61dec0b985a9079605ac04786fb026a04e43b486910242336c35687ff11660dac1dc413982ee05ec05d877b017a05d43ec81790f6216a42cf83cb078213f406f80e301ca20244128313062e173c27b413582ee05ec05d877b017a023c37a87670df6204c0ba87d9071e05e43d88653026a1da427e80e301ca054440488250d9219d43ef413582ee02ec40981750fb20e3c0b58121026a0ee41b587ff0cca04e209ac17702ea1b8433287de824305e40bb80bb0f620c6c190880902761ffa05ec1770176204c0ba817b0ef602f40b940bb81761edc090813d029e04d412187690a1e05d40bb83910fbe0e3441f838b10920d1c0bd878906de05cc2f0859f02d616ac0a9862908e2055c41985f310ca01042a882070eaa1bec375808d089a0194433861508bd081e0bd81750f1211c42cf83c10cc617dc40d415788e200fc102871b0e321bec3a780910c4e004c00e85bd1d0620c20a9c59f0b560f341e08206829f05ec0ba80bb02421e240b981770dca18a42f685ef10ca018c02088aa827b05ec0ba80bb02421e240b9817704da09c43b68832826b05d405d812106de1edc0b58177078e169409a858d0a0a142c287850d10da) (ReplayFast.packedGroup 6 0x14dc0078bad1a962ea23cec79d175634fc5a848a18a6e2fd45778c39069e02ac6a58b4b187a16e40078ba4913b29a444dc00b162122660058b50912f00144c148938a6e3aaa446c00d1721222e1a78351177520ae0008817042220aa443c8fb158e205c5784883974e249c40b8b6a90d725644358c4490ff16c46254867839202423afc86f10ce16e43af48779b5a2bc23afc0ad01621d7c55c486790ce21bc438c0ad15ed21be253868090d7205c5c2486790ce20c443548678162129c2f584a710cd21b62db8af290d702b40588ab890cf39945aa4865840e29aa430c00f16a52176271852890b31b1434d4857858e3a840c781c519720d6c42ac3031c4d214e1118ca690a3168c712484f84fe029a426c00513b9212e00289d6909314946434845896236d2421c00713b521060008c8b067e2c2c0f6483f867e2b42408c5eb05e6138c408483983e217d2419c809197e0f3a418c5351aa120be29f801490570f041e38d048ba317446a34829869e2f9a412c28d01d204ba02fc00104460244013805e871b0e3416e45cd854217343284823834a0242410c5fb0d41207639e84e69037088c6b348178002084473148158a66326a3b0ce2d031d1cfe60380b116b91a1e0078b288a63000475743d780023ac20b8c1f91931049e1a88d4a821314dc1a88d4701d604ba078c4e31b060bcc2f58c2905120a3425184a10dc60a8c2488531024e001c078817102121c1c38187610e7e0f5c3434811851230a4406c49f101917960d485e4901f0a24406c67b1b3d202e1798cf88fd314dc3f44809841a369a344c6890ca1200e16b86891c951ffe107818e8ff312942f547f7831e054e0a9865089a7194435784d28fe3003453b47ed801a0e3a3f4c34f1a951f960068a548fc71f8c05580b315d91f8e5a480af15711f7e0068a748fb70ac45c147d9801a2a523ebc1a90de91f561a5828d032e07722e1c42b0406170a3e8c37705b91f3e11f885c8f9b2fcc0568aec8f97001c4e647c7800e2682306c4330c191f0e15987bc8aa312c415985508f7b12c4647442989622b621f5c1ad0de90f5e1f5842907ad1ede2278c2e81df0d2c14680ef09191ece21581ff11791ec624481ae8f5b1d6433247a5812601723cecbfb015a2bd23c4c34b18d51e0e33e84e318511dee1f78dea8eef0b946fd476d801e2e423b4c4151179179630d8deb07a617923b3c34f17ad1d8e215820311791d7e0078acc8ebb1d7405680b1156d1d7659a80ab15bd1d662d085a7087a3892319c6350c660a0c140802e8eaf10546b347458eae02cc3a24757965202bc55a47518ea202cc0578abc8eab2cbc0598bde8ea7111c04341698126195a0b0c58d02c205a4355475196ae02ac57d474f894e0f620b7c16f02e2030200fc01f19fe041a3a5cb8901662c4a3a2c0ab15b11cd625286808e5f080c0c1472d8b0e0592392c42b0406012a390c1a914951c7e0ff8c6e8e3b0acc64747198406339a38ac34b1a691c4e21583da8e23050c1bd838503d91c3e0158d1f00611c0625387008e1b129c2528b088e13129c25289fc8e03129456e46f98a3214746d946f78562152a37ac2ad0301173633d85cc8ddb2f241a58bf08dd70ab46be46e9812600aa373cadb01562caa372cb6301562c1236ec34b03b5040e1508180818b040c06246cd96c202ac58046c983522eda228c1ad08a11aa601683e907ad170e2e183d68d0b001c4bc467585620312337c6551691199604986648cd312c462e466786be07b2332cdb302ab055401746638b32168c22c4657823200aa32ac0071389192e5a08007136d1926007898e8c6f12c41ed4629800e273a2e1c5c30bd10dbe00082b306dd189e25284a715e918960f88d668c470eac0b246158a6a20d208cc11902361484017460f80b6017c2b181468c1b10ec2d6404d8a2e144c06b804d0059182e19a86948c0f05dc0bd805a871b0e041bf838d078a0e041bf80a700b5136e28884da8c0b06940c045dd85be0b8c1af8329183d176605a80af05bd175e1d287388ba30d2c077828c8b9f2a542528a8c8b8b0d2c6a645c18b4e13ea1c6c06108fe016a1b9c373071916fe1bd81468b2f1a9c1be86bc8b2b0bcc1444593869632222c8c5990b36136a2c7c5a30b4e136a2c6c57d02c5162e54b867d151d1616196811a8aeb12642ba849c8af705e40bb80d48aeb154c26d4213806e084a2b6c5570d710896112821d079d151e05a85468aa306041ec85c50c89152e1a5828a8a9302b42a3c3070535151618281388a87003c533450d816a0a6a282c35118d513f619f8cb089ef00244bd44d9855e382a26bc00912f111c6275849888df0d7c658446d801225f2235c5250e9111861578da288bf13642d084d688a3060431f85cc885b02bc67943b98a6631e21dbc34d1a990ed619f8c888427084c72143b3855e0e6e1a7828a8733003c531438f801e29921c6ca5709622a821bac0d51976036a1b9c4a5094e29721b7c0c719ce04c40f88060868b06a4547413b865604ea09bc13703d10c9e2b58752864706dc73c4321873e31fa0a7c473029d023e134808e86370cac74542b7849e38da051cebf01450ad61228900803f143c00f40c98a3a0322138c3f91d5909be0588d9c84db00e471940bf816202fa033c3a300cd099e1d38ec28487146c760420780723af20b4c3af02d1)))) (q (q (q (ReplayFast.packedGroup 6 0x79a63fc20918bb07040c54c078abe05124dbc2c7136d257613c895c97df09ec0c544bd897a126a5f3c4a9191d175e19486670bae32da5dac49f01b12e86085822e973f035406c855f0291027e04f81cb07fe00ca5c6c0d102352e2629c8aa4927f095449f4b638a6a14e46124b618a722e325aec2ff060a059259acd9b17092c4e05a849a96130ae417d850c960b0b1c0c44b01816a13c4184810095f70bdc0588afb02712b3e60f8ed319612b2e5678b9f174212a45654acf960238045674b018962129c5da4afb85f22b7e19980f895bb000465b4abd8b4213ea55ac20d03d9276e0d989da8e5b01fc3968082863f0dac18f4aa1890a18e2533c565029129962af8146863f0c7c3914a5d860a068a4edc209031526de720829c8a3f147c34649a1823e03e21c3c5f5070e346a4c7c4c1093110a6252842892fb0b5c0c64445838211124a0c5731a290136288804c8277068409d432387920c8a047c469011d24fe12483ce921f09e41c3822c8edb25043b6890f067e0d2c4be800b127d25f64188bd4927f355449f49618842290a4a0c5b90ed924fe29a8dad152210445bb842113d11db649f876d121d24fe487833f0a6a36b40078ba716ee24462088421141d243e29a812f01d61242486c211194d23d609888f4920300dc6f6476d86961db208ec11d0b42052247fc1c9031923f601c81ec91eb0a8406d48e187060b72468c5b717f1233e00289ac919b10841ed48cb977622ce0588b26915b06dc04848ab8b6e2f42441c2cd1cb921962d98bcc908316dc5c040ef90de03ba41fc28d05ca2046456817e8bcb263405589828b9f2c440558ac682132d4c0558af681df03bc08485e501561a046d686270d5a173a2f2c0ef021221ac29a8c9b0d5a17923cecb2701562b5a2f2cb5101562bd22e7cb4d01562bc215ace551c6a06dc69882090bc903c6150860481df03bc07885b90d02129c418887081e3003c0778b97015a21bc56640ef81de0ad42e78831170a361c5ea40ef8b9e0ad408480ef094a1e7417988110d5a31dc06f8489050a02dc05c80f1179d204663b8bd28f3b2f5462785c50d5a3112077c5eb056a173c0778bd48b9f0ad406f8489050a02dc05c800f021216e45c8834b1b0e2dac2e28c890f3a1ab45d342b5801e037c2448285016e20fc42081090002219425288b31156002c4088b8312aa173c15a88831aa922ce5d688111755219606f8489050a02dc000886511562b44005833f03de3554122824f11e220cc53448ab92b22e1465f82b51cde220e1ae883290cb17ac5d6484183aa16e46d68882907f20fc2da800f0b6e2eb4568800b067e219241fc8ab108216f408488b30b76037c2448285016e02e446586ad01e2002c548883f1aa9232e08486ad1b5a3112459c8b31157003c2dc8735175622ac6d68ba691571ab40844841801e22ac42088b3801e232c4594841821222ac06f8489050a02dc05c88410d5a23342d980f1186d233606f8489050a02dc05c80f1174d21064208bac91970abc29848b39756313c568800b067e355454a48ab8b6216e45d2487190e22ff2445c5b918a5220e4418b9090bb0bcc42e475f85e62f522f2c2b7079d042608485e50ebe2ffc4458b5501562be44558d87170d22be0068a9891570ab42a5488b8212003c5d785b91062314a2f2c10917ae04242f28b55015621bc57c45e582121d7c0078baf00162a645ff8d550b720cfc5688c5282131d7c44981090bca2b8445585b7172d179608485b70bc920ae5938803800e267a3a3c00f16a11796084875f0bca222c44987468fd316d45a945d1800e26b2084c75f0ba217945dd889315c202ac0848b368ba3179444985d101562b5c57987e915ee1f5445745d18bca1d7c44585371056200c2e888b18b722d4a2e8c75f0bca222c29b882b116217445ea48b18bca1d7c44585b91007200c58e85d11721200e69f87d5164d1796449875f0bca16dc4018b9715c222ae05588a5801e2cda401c34f0e8f1d1c0558acd191616d457b47478b6a0d3c29b88a51aa2322c58e45e58e8e224c29b875f0bca22ac5708b7317ee2fe44018bf50c36326c5fd8ca703e2179a401c0ab166e35445fe8c9b091e200c5fd48a596a6003c5d645e58e8e224c29b875f11562b845fb8bf901562cdc6a88bfd11622fd424785e5114922c629b8ae101562cdc6a885b117f922be2dc8acc915b06940d148ab869e221e29b869e90d736b45a648418b6630f2415cd4b1aa22d3a3a3c8930ebe178441587471082221c05588ab0b6a21aa420c74711261d7c4208ae1015622b42da8bfc915b2cdc450c4e31a8d21063a388a1112614dc45680ab0b6a2bdc42085b7159922b62da85b7115a003c6a88bac915b2d4c58e8841835221023a3c75f10561784449874716e6221c5c0834f01561fa45888d3f10d616e44414747912614dc3af874715c202ac59b8d5117fa003c452c5b9172d1d1e4498537069e399425184a1114a02ac47e8af30826104429884650896108409682a90e8d229629b875f114a2ddc540839f115922964528ce9140522b61be8362914b0d3c41248a38b5e2df2450c8a1112614dc4518aef015616d45a58d511879228e2d788a18ebe224c45088a5015616c42d988a3166e20c45fe48ab9b36351a452cae115e616c43f48af6914714dc1a788a316a6352c5a748a3869e) (ReplayFast.packedGroup 6 0x760ba8179047e00fc07c806d00ba066400a83cb078e0f341e080e3051e15ec3d0817b02ea021422383cd0796073400e8913001222fa00ec17703ee010400e88c1117204cc0c987e6803b05ec0bb8179034e23e43b9801d0f5101060bd81770fc21e2c020840e807f01d401f806b11d622dc137800911cd01ae01f806d03320f2c0bd817502ee0f1c1e683c100d607340728921118624540d3808b0f1a1dc4091877e81cb01b40cc8015067e351448e406b807e01d413780e4807f00fc0368075079605ec1e681791dca00ac1fe81cf04de24f201fc03d00da01742d585a5079a0f0421f822704de097c187840b007e111c539817b125e248c4638919046e01aa205c3cd079607342d285ab007a10fc02e88b711ca239c47488ed03ee069c2108874861f0c3c47684210d510c3e11383cd078209bc12f85a50b5600f421f805d0b3e116c01f42278b4a16ac01e843f00da017403a817b125a24e448b88eb0f221084113406f91f604cc46e406d80ba063c0c5823f033200540ba817901f20a3c0cf882e80d7022c0fb878e807f05ec0ba817700da1e1c035887b007e1fca035c06b00de218a0ccc40b02ea038c0bc80b1061e03e4172852502f6328404282330f3205ec0bc802b034a0662205c0e304de249a201c2e5067e307a187c0e3045323c4137840a844f1aa446240e5800a2312071c93d00eb089c0728075016605e40ba80f902f6038a113c075016605d40bc80e501f20b9411380051191089e0bd817511e209b463b893281cb01d40598285079605d41e0817901ca03ea0dfc5a902f616ac0bc81bf080503fe0bb81790986035a072c0f909e20c42071c19f005501d61428075129a00041e5817b02ea0f040bc80e301fe0394188819f034200ac03f87f481cb05e40ba80e301fe167c0bd85ab0b4a0f341e0830f0b6a254c29f84590a6a0204478826510761a0a071c5a90b3e05ec0ba85ab09ea16d44a98459010220ec69540758b52167c0ba817901f203ec33b84f480db05ec0ba80e300da0394022878100ea1e3a072c17b02ea05dc3ba80750edd01b60ba8177008601b402087c481c7038c020822881c705ec0bb8793008a1de202ec05d107a089c71a817d0b3e05ec0ba83c70b560f340bc87bf000200d411685b708b216cc33880850be606840ce83e301f221cc3ca80e31176235448184210f3d038e0ba817901c61eec3da80ed0f81038e071889501ca211a071c0e701c6217a3dfc05d1c8620f23cfc17b02f221e43df801d0f3d220600389068f2b1e544a3483d844e017471a87f59192001447845d58b3e16ac22d83c107960c4c49e88f112b224cc48389530baa0bcc11e88808f0b002c478405d8fea1e1402e8001105f0f2c0ba83c102f203e407d867706211fd6483800f124d1e16113805d124e000449987850f330024464478583e205ec0bc802b030a184e3b2829c8bab20ec4a9405d82f605d402e85d500fe184c74f45ef801e241a2eac8f108170034493422982ea05dc3fa806b0fa50176499822700ba088c2cf85ab08b23a7c4a98e33079a0f04130817b02ee20ec11488e711a608e43fa80410f3108a61e683c104c205ec0bb82290fea1e6402088dc80bb0f1c1e6822d02f605dc02e84150b3e16ac22c8e9f1c6508fe059859f078e16941e080b1105d08a61e583c7079a0f0411f422783e205ec0bb83c7079a08a41138e63081637c402e80350baa19c472485ee847f08f411f89208ce316a42d58e4a8bab05ec0bb805d006a39e42ea86711be216a42cf83cb02ea16ac1e6817907fa00ac22d81cf0b7216dc0cf869301f21ab43c2893711ee257c485823d107620f23c2c5b712a6167c2d5845b0ce223c441d85b9126625544ac823d0e2f19f444445d582f605dc000805c8817251c73183cd078e089c2d4817b02ee16ac0bc805d006a175438b86710b52167c2d5840b0f2a116c3c245ef9c6e23922eac3cd078e089c731817b02ee017401a85d50b5e17bc2928953082620ee22788f08bab05ec0bc802d0baa00aa2f7c3cd078e08a41e5883b0b661ab40e685ef1bcd39e62cf85a50a8220ea731c43d079a0f1c11482270872251a0dfc02b037e1002417c361105d392e2d984088f0b1e144784de78b520f2c2d58de69c93001400688c08f0b05ec0ba87849bcf16c42018de6907700541e383c106c91e86490800911851e5674989508f0b20ec3d0879500ea1e123d0c17b02ea1e82721c59f02f605d42d5807f0102096c22c4e3b878e0f041b08014887b16942d583d1087e10f410b81f1082a24cc0ed833f18f6005271bc8b71bb6239a719c953036223c2354c17b02f21aa2265c10f0996035a70fc4c9099e16b2700c3391bdb09e40e84da387460d926cfc55b09a936760da82b90319366e73586929afb067c14d4d2f89a2194268ec2c70ca1346e28b811a9a2b063471d818e9a231d2458985110afe13ea35dc6bb0d8214ec2ae8b12942313ec2ba4547816a34142a38243058e28440b94d058d26388c28d84989a070ccc28645178a2e147424c4b8d8a3a2e3267fc517020133be0dc818c99d70f9c2004ce184fe02a21d3c5110aba16b216cc3a5073e0ef41dd829f05b1058e1d380fd02c51b6e1c186bc8d4b1a9436d4cdb8a6a14e461a4cd584ee185a668cb9f0285331e23f843e99770e7418b4cb580020a72659c037041e)) (q (ReplayFast.packedGroup 6 0xaf417d829a91830d7407f48bf85ae036a45dc03501261cb245cc1cd090239b2037c06f19c2120c1f148b784ea0e940cd826080db07241fe806c916b0d7c65a8cb691431ab435784428d331a643014623821600b2041c0810c46020a098c0010b49012e02583db02623ada39ec73d15822d142538b5a8e7b1cf455d84b116811cf625484a5156d1bfe39e86fe8be709740434523937203bc4e9433b8a460cec3494429885217cc5ef46a18a661a8244ac2b31b69222609982b1018d147e28f8ead0d192206006897480cf307c33c85b500cd21ee260849a90f30b5c653897d1c021942160c2c11b6121d625d81228e0b0ab475c44f5821603e2205c2c50e09051e1d0840a81af0e040a3404d8216036416a80d719ea03e42c185b9000613d40268a6690e70b2405f486385920a6a028c001194e0b5c262805101b5217e1628857853a097c14d4549858a1522423c2c50a8920f629c8c78907702b400a4839869a076a203c56500c5029e20380a7106711fc2fa482f816a0052413c1c30315205e18b81b301fd201e1df82ff03a10c4e18983bb05b91fd65418a890f6229fa3f9cbcb0fdf2f4c3f3c73517851f8659f800b14f91f1615c817a8f83052c26e81008f7f148428e85a70b420f9421f47bb81fe0c3c72744e58e521cf427247b984ea0f241df82268f6b0f7471247af8496068a2c2cd1b0a3a161468147a988721bf2238c4b908e119b6197866d0ba51e8e056829d0dc31b8406d45d38ba633323d0c1f703b11e7e2278a728f3302c41808359052d1e56404818d031e09e407f4793831a00c45c683e48f2308440e681ed03d61e3e0c78e5f04ea1c323c6c10b0f1700c4015848308010b6e1e283c905b51e1e5bd82af18611e161f789c48f03266c06b477f9c7a2c02370c37d14cd17e619580fe88d30ddc1ce8d0886d71b841b58699199d023e23485f9011e32ac229477d86b61aac1d4829e8ef312ec1f343798012274200ac0151b2108b61bc80ff06ba08b22edc4c519f9120614085db09011dd61418cd487f30fe41f24773983a0d345e14771815631b2188c57d02cd07f618881fd062d15ce2b98cfa8e7311ec091406f88fe01ba352c52306761a421d1c3a30d49080e3b88739179e080c50b477196fe282c0ff8b6e8edf2f345e7861b17a11ce60fc81f714751c361bb839f01fd1c166be818c8e0312dc09146cb935a1aa65fa868387de2fa2338c58309e9183659f8b4b07de2632303c58301f213e22ffc43907cd058e0b18166885310a45e284a915a917ce3808bc68bdf2b9c3868afc8baf0f141e482dc8bab02bc261c4c312e50e16000810b01aa01441c28cd0803b03ec080851d003916262be85830e910ebe2c483af0e0916b630d85fe8b5702ac08580fa837b06ec0de80fe8acb15941c481468b530fd41f145a5898225ca2cfc3c306622e7a2bdc51109e912560068a6e802b00544db445b802a24fa222c0151c3d0e9e00a83a6887b00542eb440b802a34521e7c01510ad0f3600a88328797005430643c7802a205a1e0c0151201089600a82248277005409d413d802a04f21b0c01519710cd600a844486430054737430f802a39fa17ac0151a0109be00a8eb484bf0054720423f802a38a2114c0151a41089e00a8e3e837f00547344199802a0c820bdc0150e7105e600a8dcc82ef005449d4175802a1b2a091c0150b5903fe00a83ce81cb0c2414f406f80ae3afa036c18b031a0f8c1f285f10bbe16c428d864d066a1a42035c21b0502062a021c61910710076196811e802b089c00e85a90b3e0f1c2d283c101ca13ec0218541002a0d8c3a4895912b622844a6405d8f5e201a021c22700861e1401a812300ba181a021c3cb0b5203940df806b04521304348801d01fe089c0ba8177078205e44ac88dd04be01bc4aa812300ba08fc0218317124e0bd43d5404381ca256400e85a90b3e13ec0bd81771c86000424e852500da254433e87ef0efa010c208406d80d60664036423f81ca25642d4801d0b3e13ec11383cb02ea05dc1e081790f5e209c403867d062e16cc4a8422981ca08a20dfc0e50b5200742cf84fb037e125c114c22712b220c44a641bf844e06fc0918784837f03942d4801d0b3e13ec2d2806b19ba08a42d583e5081238c41e5805d000214fc0b983cd037e110c137818f039e390c2db819d047d09be03580ff07960f1c35682dc847f007407285d4845301ac6de806c81cb16e407241bf892a0f9a035c5a50b5606fc21f806b128e08a401a87f4837f06fc4a34045808a04b20dfc0e5044e001c0df8e35119106fe0bd817704be048c02e8063044e001c0df88b5118622fc21081f7047d06fe0bd8179037e00b212fc785044d08fe113817502f21ee2036c06d119108de0fb86dc845308a475140ff815e03fa114c43d0c0d089e00e8906839b08440c5419982f605e41fe802c824705ec0ba826d01cb249c00e85ee81c70abc0c0408b86be0a7a03ac35f183d01b6440801d81c602c4137801d124e341c00688f080d716a40bd85ab02f23b94676802a8083069c0c0403f889e34aa00ec1991c76007402080350451007600e826f11b205e41e683cb00da05ec01f8e94808308fc001401d878e066400a83c106c209bc00e817900da0f2c0bd83cd007f3b9474e802a803b00fc00e823303321e8c00a403f879a0f041e583c70f41) (ReplayFast.packedGroup 6 0x39e627e81829cdf36e41f3492b893e24aa21ec43d01151e8e26885ff0f4500c61fe80308d1307e463e86888a1f02ac683401f8a1e007a669c4d119a60f9a338c0ad18e613d467a8e630a2619c2731c27f1cc539b61208dbf1cc939267248dbc9cd3105437e4e6389ea33d42c180769cc3127c4b94e4f893e36d2725c2a1015637da4d7ccf3135d392624f8e649c8708e45f649af821626bc3114e41806e31ca71fc4210c6d38ee05a80b3062938de2b4808e9c5f14947174e3588422e6a719c41f1c6513f615084fc887b0d7c21e829c9c670f6c2088e31893e14945894e2f89ba1d224c5c4dd19e9035601b810b070a035406c898b03d138a607c8e6101f938966ce830f160909de66482768b9b0f6424f85cd0301387e14e869d867e1a726e4c0390f212b9e16b8ca710b600a406e47998216325c05584d107ce35fc06c838100a500c66e4803102260cd23cac2c50f321e5206ec4d101ba0f9a09ec13d06b22b9a13fc6231b9209fc19581ce862f042c18b4e1b858a379a704c57d0b551e9e0db8d310f4e068a385c1310e15027e05a84eb196a2a0c085809e9c0316444b14de78a1a097c6584817858e36444038305102e0df414e4ceb85963972668c44f1b9d158e1fd8cea83773344288415598da1ebc0de800301fe068c1998078805b055401640538ac6014c0a4409b813606ec0154dcd951e113c61c4dbb92de10844dd4ca5869a32920b1c4391c4903ee0b180fa977f12640b1801c936700244d94829977e0d2c4144bbf977e0d446054db181de26d26d2c8bd1ada37aa6cfc3e907c5299e10888fc8d731294322436784460d9a2b6c6b90ada12ec58943898712299a0a8c37d02a13616292869e86ff0dfc17183c90461161e03f858708b134be05984ef02ba0072380c0b31a0d146628c851302e513562cc859b09a9156e2ad87009a5305dc24b4d2182d6393c35f47679a421d9c5dd4d2190ea0d445ff4d1f86a230d2687cd0f15f1345626084969a1f04cc52147d1831e397c3e84d0988f6100243ac34f06962f5a288c51110e9340e11381eb1c8e0efc1184d0184f2361267ec3f7013200b239cc4c118aa33b439c83e499db12ec6d24ceb87ee048a310c22b1d9e07ba054c083015218841df8e1a99c310bc6684cdd87d237c266ac3e919c9334e20a82408a2b0b9428a868c99a30fdc1f14779886a1de2667c271196a333621785a8997312c43234cb5824605dc277849c8bbb0e0c2ee4c278bea0c3c1d283a90c2d232608588c8977313c463d849c8ddb0a7c1bb829a8cd31bb41a88bb88bdf17bc3348c210952309a334c4a70cd132ae00489d49943209c07f4a7f801a29fa5c6c1b3036a03fa5acc7a315fb02b463646899a521a224d5cb51094a2d22352c2c905391456352851501f922de57f81af15f90cd61f28d9f07c509961958e8304ea0e9445b81cf04ca00e419a470d86b203fa129c0091355091e123825302f61c3447e4b45812e1cb2122c245166b0d4c07f4b018d8a16b228dc51b02e511ce258889488a30fbc2288e8e887f11cc21f4ae786a600e46dd80fe9583003c50140778216188c018827f00ee073c1de816684ef234c5444079806200ac03c82771a3d2aee00689e88d7702d435d83831b611e8e16487a28f5f06ec3d74ab7844e0d646aa487d88e21e3225ec1450ab212f206bc2a11c11033e06780d68adf008c07c405780ae21f2272c56f0a02139255ac32b06621432550c0051389039e073829a8cbf19f432f471f884e1c7a544cdb105360bdc07f4a83858203fc15d82f9053526e60588b72936f2dcc4cdc0b112bd25d6059895f801e2c424adc3510d3d25660058b4892ab003c5ac49538a6a14e46044951800a26124a6c00b164d251e0058b4e927f02ac0058b3e927b001c59f493b83e2231a49cc0b1126f003c59f493383f21b1a497c1ff118d24b659f80b117d1249e12780fe9177000404988bb12470e8403f4921867e1cc206ec05901b9247615789149233000407e463b8882110c31d855b1b7909ce13982770c1d245e01a81ef042609ba42fc0ad10bd0b3e1678114922b06b40c048c58f52231240bc32b102d0c4e19483128d071a0c4d6491381be2cd2485ce2f031d201e1de88068f4713443d144cb8156132a2a3cd9d0a8d039e19880e6919302bc4644471815e11c2483c2d704bd240e1648d2e909f0d4c55a42c1815a0b022cbc5570b2d039605880e4879b276c1e644819be210e41118091090217d2241c483004e213a45cc8b907c5240609c80d101f10eae1d583a501f120ce0fb8c98890b121441948e98102115c474401f85de0bc400f48fb83fe32623edc7db17f6343c5b9428385062a8247cc0a5005923ae2b788ea91ef06bc61648f1963a2eb42718ba28fb71f6c15682af15e91f6e3ed8ac691db05dc24e48eb8a02119c40ec81d0e5123a622a81228f5700ec00147a7873e05ea073c27919a5017602e87ab01da039c3d348e7801e2d22261c0ad098523961fe8dbd11fe072406880328a3b0fec1f2851d0059237618484f10a1a1d240b980670b62090a46cc57709f616842a048d580ea10f423748d3857a0b0c07f48c98592131406c48c7884e22f2462cdf108723a34111809107ee0fec675802700c60e040698a6491870ccc5c6405f9be210e402f418781fe0d840e0818683332ddc0cc8a8085f7))) (q (q (ReplayFast.packedGroup 6 0x15346838bc28a9b027c6368a29106628520e5c09f1a0e072c109809f045631b42a6834b0b26322c3f782030db91fbe2d887eb8d5a313a115cbcb0696322c2d88c32839716bc04f800f128a31b40e5822b0d132fe44198a1c845731b4719891714761a243568ef3147d072e6368bbb142e2c9c3f7842102661f0c0e58bd3097a1ab4101822b08821faa4a2c09f04262f2c6178bf3169208e40e58ef1006a024c6178c9903e207e430786b51859245e4668e3119d11fbe5dd8b2703962b5a344ca1d1406072c4fa454d9c6a285a25acd07013d084e1098689096a378c0048d651e0d12d6109809f0012341c6f1899e84271a2410985af059f0d2c1678c8918d63122167c5c5069631ac3568c4084271a2404f85af0426341c3f742138a6a18f416786ad042625144a48c170826123c2088eff089611242a684b509fe3302109c0091b5a27243b68535169a36ac2478eff0842127c578821314750b3e31e82cf17851a263448917013e2d1e636819314392d0e6368a1c93832d0c3d88b46937731b44fa486b93761ec44e046898b5e245c7378689001221ac7858f1490d7027c0e58edd13951a2604f8e15001e21ac00481cb0e6a27244e687b10d12273a70ac5351c2a003c64d86ad16a138560e58c9b0d5a38520e5c10b0e862a0c0e5809700553c561a1809f1dbb31b476e4f138b622d4a785c00f1bc62cfa737c5af122e3c2c7898e6f013e16c46368edd18821ec46254f138b5e39bc04f8c6d1dba2bcc51e8ef50d5a312276ec1d51db939be2d78e6f1bc630540b88c169cdf16bc0098f131bc239ba789c09f1bc608e464c87a103e228a401a80930d6a183a785cf0b122d3c4600489829e1714d475585351e162bc43d885b115ed3c2e64d86ad15e91e9601a87a4922f027c76d89171e123c2c7864f0f98f22f92786c53519362f4a785c63d059f36b454042138072042c04982cf00561ee41094edb9a0e2eea4d8c0091361245e7848bc31b56002420a8eda8427084c46089169e1300e421e4f078b62273a782cc2f0baa2bca781cc310baa2bd2536ce6302160fa453680d89e033bec1444eff855a1bd40ca8288832707dc525819303b13bee0ca818095032f4c3568bce8c132a0410b86090be9177653a80ad14a9027e04f85dd001a3bec54781a9001e298c0558ee49df7003c53a80b114c5177604f85dd1def003400780b314c5177604f800d0012177454689791bc629f2481c0b11d7d17760778ec08b5733843bc839992e612dc490409f8012027a124ca550baa29f204fc00d12f2003412485dd013e0e6453a8a8f0352003c531810b03020a8415780d9098a2a521ccc249001a0e642ea8a7d097e16ac0858c97006e1e044f4849f1199232668686a70d49027e04f8249001a064454781a9001e298c73188dd11920fa454b8ce51529027e124800d1c7a027c1cc45dd801a092477b85dd1dfe36f453a8a5509820ab454a8289032a2eda2eec249001a3bdc2ee870b14aa2a3c3648a948bbb177448183989def3bdc0068efb1dff29d452a87d7151d3bee77b800d14ea29541568efa9dfb33cc4f44efb8b623be67058a969def003453e800d049238cc76a8a55152a3bce1598cb89dab1ab4548497782060a6a00ec01d0931240e37e836904e2000c49084310075073e0e7870e85b70f1416d8b9e8b5712fc64b8471007624841ff809d0c45027e25f810b0e86027c2d5466d9206218c336885a8d8303944bb80028aaf155c3604e6f982e1bf44e54e639cc6325a3e0c2e50f8109260068a8d1cde00341248cf3152229bc7798ed50fbd3bce00787b114c62a5c072833f1a9939be124800d0a6a39bc7798a7c9cdf10e47374ef399363b9e3568a94933b00244ce42499d82092400689e915223a762138daa9cd3384414e42499d822aec006824914ea1ab454a82af1cd216c464a8a8e9cd329d47738a948493003429a8e691d3a2a4c3568a95106a2954004800f000625e4531803b021609243a18a829d3b2a3c0d488331d3a29ba734cef31b5639a426b4ef39de63af277ac2b317cd3bce0068a8d0a6a326c54a86ad18f22a42124c35f041609240f44ef18f4228da33dc67b0cf1259600489649ddf00144cf4eed801a25e24bbc309024122064f5842b15390cb6004800d12ed0c5e004888085830b0416486a510c62e7c1ad832d062d34de0fc8d369dd700244e34ee98b262fd2773c00d09b22a5a772c6f514a93b8e33982989dc3003c5a64edf801e232a76ec0091db900ce74480329dbb267c41989689db71bf44cf4ed98012267a76bc0ef18d93b5653785c515213b4e0068a909da3267c6b289ce9d9f00244e44ec5815633ca761c0091369135e00684d69d8300345464ebf801a0e6275ec00d14f913de00684f69d73003c5934eb7801a2a3a12bc03904ae07aa3b4c1f10ed13ad6157874c9d5b0abc6da4ea3894e233274fc1f719bd3a761af810305393a6e1198a5c9d3308cc078c54501e2297274bc35f00ea11bc0d082a11d3207a274ac1910b7532d62ea85dc924302cc65a4603847a391466c86030a4a2482749c03918e5177646a846f02621772745c525160636d2265c4391acd014e42d84d10156000c3cc83e708f610242d0810f09961e0409f80529c9f0abc7274e87844a1d5a741c44f1aad1a6611e8cd91c8a113c34c44bf8a7612fa73fc1f703b6) (ReplayFast.packedGroup 6 0x7dc4dd8771098a3b720ebc1a903ad1b9e11b8a208d9b1b3404f86e502061b9a366c6e50d99075e6458d5f03ae381a03fc09700fd1c766838b268dcf341c5e546e5801e040c3f185e58fae0f4e00783d289171c8460043d382063b3c2f283d3013e122c5a181cb0e39122e76d809e87a7027c78481cb07a62d2c59381a9149628821e9c1cb013e064446e83d3091606a439086e511921dc451f8a2514811b961e9848b0e42027c37280091a491b961e9848b0e42237404f8c6d148227d43728a290b560f7c51d46e591ba29047198a3b0d5a11cc51f448b87a6072c04f848b11ba072c61e891718263bac2d583df186d0f4e04f8f090cda027c78481cb179a06a446e8bd503221b9456b88c917a63b641e98bcc8dcb2f340d48009133e3a945e785ab17861f0c54045e58bca1b3608181cb013e30ac0d48a4b04251796081809f17e63c245e54587832628e2081c00f0205152e0a78586820717942a5810300023ac4081853501de3704332454b8a9606a42f281030faa1bd43ce454b8bca040c0e586cd055a152c5e646cd8dce164c2e286e50d5a1b32496cca3010d17960818dc301de24b2160c2170c1d040e04f8d070bca06a4081809f058225b40c98d591e0200241578c6d12dd25b676c82c182061f541608103001e2c9c77f8ad70f3215345e945e58396027c2f28c6d0012268c0c9896c8bcb027c0e581030582003c63682851dfe17944fb8b2b032628124fbc79918763ba45e645e593ee064c56d44b5889613fc40e42c1896a040c04f82c10bca06a44fc8a011ab23c041578c6d145e1ab451949f98bca06a416081030396027c0c88a011e02003c6ac8eff00120a841578c6d13f227f44b7c96f0d5a25c24feca6d140e1ab450449f993fa1ab44fc4a018582027c336cc6d142d179616081cb013e17946368a2c8bcb003c081809f05823c041508eff18da072c0c88a0513ee29b46e245c3894e3a3a160c19317860b040c985c314021a02160c19303962f32081c00f013e341c0e5809f0582040c2f28a3482072eec0e581030583072c04f82c1146a19b24b3c00912cd28d65fa81a912ef31b45258a1c8cdb2eec160c2c112ee19b40e5809f18da14d441a8a350352292c5208a3f07be2d063568a3a946b30f461d83df0d5a30da336c1cb013e19b45a98ab916962d641ef81a916a22d345258ce519ba280a336c1cb013e0644636819313ea290451c866d035228fc512c00919ca25a41f48e6292ef25dc04f8c6d0a6a285c41a8bd30d5a324c5e749f39ada33924bbc1cb03222b5c5938bd5179a19b40d48bd30012267c1e9ccd51cc50b061e982c117d2072c6098b3f03520c244bb42c187a627cc16049ff98da286a4f9cbc30d02027c2548c6d032628d451983df0d5a28ba2f2c193013e28840c981cb013e02fc1508c95091731b451c4103964e2f3405f81a902050f4e43782c185820f4c5f48bc3013e2cfc072833f0a6a076c00481f7136a27fc51443d38582072c04f83d3178600240e5809f18262cfc60d89b503520f7c0858a4b182a28a43568db319aa30621e9cad515ca06a452589f285830b04570809f1776072c5fa8b370e421dc450e42c185820f4c24581930396027c2f28a2198da280a2f2c193017e0a8464a87711471122e0048b27133e042c18480fd10c614d426e848b17a50f4e56b8009013e14d40c989f513fe260a160c0090bca0b0411581cb013e14d46368a21091e104464d81a907a61734512471d8e422fd2160c22b0e3a14d404f8c9b0582273c4e683df0d5a2722160c191058227fe20884150c4b18946af42c1858228fa38ec22b013e14d4593899f142e042c6d98c7907d22f3c6b786ad17a51c262e18bcc8bcb08ac04f871d18da14d44ff83df091e27e43568708845710846d541cb8456072c7378eff0bc91be661780b3169d179600787e2845739bc0e5822b00021be42f280b91bc62d022f2c6f90396378c004800f0bc91be673781cb045600040078eb101de199657180ab167d0b3e37c8664845739bc0e5822b059e02cc0078d651e250b3e0598eb88457072c737822b059e00246f18e14859f03bc2d782cf178539be73781cb001e3b3a021c601082a010a767cecf1da302d40588b489d9f2fcc0598b369cdf003c0e580ef125a00246f1898d016226b25a0ceb11e212cc66368a3c942b001c598464980121922500c4a5150127ce63689f293df003c500471d98da27ba1a1c00f1681084e6368a368397027c68381cb1cde027c1a1871d042628544c7800f001226344d684f11da1084e0e585d50426027c6de8c6d093e13043ed8ecf191e3b7650e8593147d3b3e57085931e051c762ea8bbb15ae3b641568dbd18da127c6478a168687072c73785af0426027c38e8ed91dba0d0a3d0cbb113991c762d78dbd18da1c2c24f8ecf0f423c1451e871d18911e866368239001e1e8450185ab11ae28ea767cdbd093e1c2c2ea8a1715ae1c745e94e6f813e084c6368bcb128b28dc0fb85af193230ba1ffc4bf08e20ffc49047ef897e24821ffc09907fe188a0e5c1cb013e1fbc4a28ec3001238d46798968928b25147614a15801228544d64945928a2c7c0048e158b623b4250ac5931399251650a8009128a137c4e68035192e3bcc4c14a158d5a38cc7674945922e00244b447ef8396084c6fc454d855e3c020e5c1cb013e)) (q (ReplayFast.packedGroup 6 0x1bc619f8c868a03028c1428b8703962dac6eb850516de00e44db800283972dec5c380a303963a0c53441cb96f62e1c299850116de16e45c286c5026a072c06f891309f21b1e38d8d56839700e414281cb0e0e2c42280c53306a2352c46942a598da333a10ac8e3132d028e10a80a314d20a94051850116f21b1c5b78a6919e61e7c50546c7814634245b94501814629a43778215014629a42d98b7d11a6113c5b98ac70a0202cc58882f31a0634cc62a45018b4a2e0c3ed8e8b1c890aae37d852519d1028e10a80a316d62dcc3c486f316dd089e2608c5507ca0fdc1fd8d2909da1ce445040a381462dcc11382ab1aaa094419f835706ba06f40d182e505190aae5638b73014606440328013123e246c5b782ab11a50dc65bf841f18da282c1018c6e85570d2c509828d03ba0ba417682350de20a2c1558726858302cc1b841298d5a2e0a051ca33042a265c56382c111c6265c6aa833f000e2c4470b80a31416052c09981288583265c471821516de089c2d98b7d132e2dcc56382c116fe1ab437b8b82858324bc66a421595ce089c5bd8ca316f214046928ac7007236645bf82150d8e024c16046c78456282a280cae719462b1c5bd8b7916e62dbc28087d516d514065b7850114d208f42278dcf0d8d14060c884a7123e246c009806507b2123c24685010a5e0f6c74286f10b72244a692c03f14d1348611e85e30d8f1b1c5bf4d09940a29a266ec0350ea52db60778d0695cf265c5b68b7b132e2b1c6518b79094e2b9a651cdc316f52b9e7478ae6844f089c4baca6912da2e1a152c0b31135089e6518b73170e33741528b6f044e2dac379c03912ea000a113c03916e62e1c1a78251051a0b940d18e4d0b72089c6aa8b8507420bcc1368b11016615ba152c2a50f122daa152c065158e0a9450585b918da2e140598a1316211bbe0068b6a854b0d34009891f123606440ee828d03b60a2c11d82350b7207ec1528b850dde0bcc3794d039b522e0a66ec99719ba238a67dcc7916fd3376651899716e633545c38539069e321c5634a898a722a2266aca0b1c2e2d62410c8211a91333e6438a0a925724ac7324ca396f62e1c563853718023aac5bc4c0196f639b45c34bed9bc20f9a5b6c00916d52d660038b1095cf16cc5be4a339baa2daa469c5b917091f061de87c0915302d468344c3898602d42a28305183e1bb47408afb0e160b8a2dfc03719da10e410b8b770b7e01822d4c4310b51028e40c826d08f2028a3e0c3c905f2098a3a4c4a50e251c1e63687068e37111c45483af10311c1e3838d5504a204f452e83311af91c1e1288a5d1afa0cc4681467b8cf6190a37dc49d09361ab42ae84da8c3b2c4c72b87488ba71f0409745c38242362a131c8d3053505563858545060a1bb426182e3077a0f24726815504c50dc6278849c85473a6c0ee420589da048a082c3e50ba61942046c4a5119900861f78d5d0b8606b41ec80050942396c7338d97122a172c20b837105461874102871b0df61c1c0468021000e04124c5c4a9131508e611c8a3292bb0b5c4ae4adb884e0902569c26f0d992b16210824095130d346a546c7889e010e3638043081d262e1588db488770b944c540cb830a07a202dc0010126088c7468d6700b610ec0654a3197da065c5184a839d1a063c108803a950314e450ac41300e204ba0e7c1cf0b3e1c3a4e1c009138513f66da84fd03b9269e50a89a694db05dc3be4a359b3a0bfc4b749f78a720d44643475383ba104c1198752803719f430d840d0036171a4ddc9bb055a27da519c2f11bfa06947034a2f8d8a38e245ec41f117924b61198447125928b62588640944b0da40914a09855a0e6a503c34d19b128161a58cd894030b8c1de836493fb14e44ad49f98e9238040b949f785622db24ddcac5055e2b4a2c6ce2b0b1a12724dcc18d1bda063a4aec0db031a25740c749a385ee0bfc428838301fd25be4ed80ff057e0d4c658496d8a723912480c2a11bcd23260d683ef0b99203e2108e5a88d70bcc4078c288807100c26e846b1c89196632c8642902f1084696463b8372205a272c0b3199d11f623384e4872311f431d436b87220daa360c0b10d8109ce1e282728b3f0cdc2cf45ab816616aa2b6c6bb0ad9037606e8ca684cb066c1324245849e0912431c5611a4121466648a888f9f02c4541406780ce1d222c2c0b50b091a96573897c89eb02ac27a4573815a218a2b5c0ad0d49027e0be809e809b02ac026436b8ad60daa0b6c16d0ae51d460b68cfa863b02ac480401f863a007a201c529080633622f2c539024d0f4e37285e507a614d404f8a0b0ea21e766748b788ea3370c1e945e58bca31b238ec0d705391b9e22787ce8dcb027c6eb45e587a603bc04f8dc316f10f4e04f8b7a839726e458841039a122144200409f813e072c08185e507a6003c6158bcd1a0e02cc5a540c589e2388407e849f01891b3601c81ee87a71b3405c85e507a6040c0e5809f0b2600240078751169630ac25f8771138e30ec08584c50f011b362f283d303963bfc57745e58012027c38e86e70d9a1b940d483d30bca12fc6838771133e042c3c08181098a0abc5e945e58dce1794372809f1a0e2b5a38ec6e70dca003c38e809e8dcf1794372800f07a6027c0eb86e70f3a2bdc3b8819314811e7604f83d3001e1b942f286cd0dce0a14710834b03b6) (q (ReplayFast.packedGroup 6 0x2c9a03dc5b9102201ec4188e9f0e3501ee74f8a20806721946648d8b0a8a0d541508033122a267a019c3050b721ebc0de80ff03460ccc57d80fd02ba01ec01948119b160a8e2a2833f054206040d282a2808b03b40848045015a13fe0518840808b2dbc2dc8b8507be2dfc3568b830b6631b45be8a0b0e3a0cfc0ed8535008a36aa076c0ed17e603b45bd8bcb0212171461685930d5a30c2076c0ed09fe1dce0778dc317d11a863568bfa81db03b427f80ef0ae3370c5e140ed89fe03bc0328dc312920d2c29a8c77025a04bc6d58d2b198203b424744ff8b7213fc5f9857109fe2dec0848bcb0d5a1e1c350475183f2327a2b8c4ff02122f2c47b8c3289ff13fc2b88bfb1b862fa425283db08422d0a363c6ad021115c608486ad09fe04245dd8bf70f6216e45fe454f93562cfa27fc1090a6a15c436384ff0d5a2f4c64d8dab091e36fc5e144ff8a6a0d2c356812d1b5634ac660848f0a9e13fc1a5812f0b2607744ab882512811b1e29a86ad1706326c6e08b788ae314d463682030dba2f3c6498a1689f32b5c57883df15ed0e562d98c2a864b365c48e829583ee28fa0a1ca391d6a30ea084c109064a16dc0a184f9015a0e5412880011aaa07ac14a81f1102113e60848bf302120c945bd8143000211961288d5503d60cfc0f8883e864b16dc0848bcb02120c9212dcd4b04b50c9661a8325185d0e560518b8a864b179412dc5b91865049e21c8b748213050c0778109016204d411b8b63024e16dc2dc84f9183a2cfc60b83251835049e0a180ef021208dc5b1813501622de460e8bc3167e0d442808a290b72306c27c84e3024e001c44f8c17136a096c45d432589c61b14363423799b63702084c14301de04245f48109072a050c0778001046e2de42998eb115c602ac59f8d51113908de46981098212072e7368bfe8213072c0a18395064a14cc1a7828b055e08dc08484651aa216e462784d117d911960558b5109a20f9c20a8d2c82130d3c2db80b70b720422192c14300023ac457c80ab19b62d546a8888a846f00041568ea70649072e2db8143039602e42e78cdb046d0e560a180ef00ca370c60e8bc312922fa43b9853318ee3994097812d0822104c66080ed8ae20e542a7846501da13fc3a848d3828603bc60e489d8b72306a3eec5b917a9042606f80ab02122bcc29b8d4a8cb7314c5098b54846f354446941439a0e050c3ee8bcb186a31b41a88d45146d050e2db865b01ce16e411b814311c625d429b891318da22724bac2370286196c2dc8cdb18a6354464d8b5518a20c142b9465b8b6e341c11b814319b61d9c4ba8c6d0cb526de40b8a168cb716e432d8ce9148125d65ff8ce90eda290c3b88b5492272f545e88d4b19360cfc2b58bd291c72e145c08b8716de14dc093465b9a96196c5fc48a9869a351211bc2370b6e039c2dc8dc3183a2f0c60b85e5183522762dc8351113a3514520489d8a02179451e42379a0e16dc11b482d998a0e1211bc7dd18da20b411b8bbb0b720d3c29b889b97a2352c5ea4237846e16e41a88bfd145e2fe211bce65093e34b420a823707ce28a2416cd0717ae1f746368bff0696351452147dd9a0e16e45b78b8706a22d842db8b811a962e123e9c00712d11e764cf8e5b179905fe0bf81a503460b941468bf28f1316cc5fa40e7807209443c485b31aaa07ac72383590e5a09ec07f82f71c9a039c0d147898072094452e8d7d06622ada379c5b71899050e68385b902851b664498be8828716dc0a146a18e9a084a0a1c143185e084c0a18b7b186a2f2c6198aed0d422fcc36281f703060a8470f46a1855a20da0a1c6a10de604d42db8bd70a662f5456b8bd10d8a20d45e98c6d142e04cc643833f053a0a7c16182ff02861b6441646f38d422f5c56b8b6f14122eea350c5b70de61a8466d850106a21c6c6a58b308e3731b452046a18d421bcc6298cdb1aa22d541828545053e1bb4150833f06ca1d340ad8cdd14851a8638d878915e62bdc57086c5069a1a823c4c71b0de614045048b428e371bcc57c8bff055a1bde3b3828a8de716dc0e5458596ba021203fc24b00fd14060fb8d0a8397072c5c042a583f2337a094c2ad157d03a618785f4814717dc0518129016a2b1c28080e900ea11bc46a8f09070600dc5348e3d08ba050c505844f026600343e98b6b029a0c1458840e981d22dac1528dd686e3299458942a5825214040748b6b158e028c5b78dd5016a31b4505800f162223745c282a516f20aac1b842a58b561bca074c129014603a4534889b0b7215142d98b8516fa1bdc72240e98a0217dc0518129016a33242dc8b85054a31b4505871b0f12149429d853d028a05943ce8b11158e02d46368a0b026616e40748499096e161467e88ec8f132b1c2dc8b85016a31b4505871b162204cc24e861d0b3216240a280e916f21bec1b840e989ba2e142d285b3170639ec5be867d1a9e03a43ee471b816a05542a285b316f22df467486f78a4a1bda152c99716b204a405180b50b722e145638d8b0a8a16cc19f8b7d0dee1494152470786621ab417146f785422c4c24f864f1b6a2e0a280c9750252140445480a28a0304a45c38b6f06a22b1c05180b518da282c1e9c539190d04a6280812907a62daa094c501014604a45b7835f1b16355444e46f387be2dfa094c501158e2dec2dc8b8507be2dfc29a88350251) (ReplayFast.packedGroup 6 0x2d02118ccf3147d07ce67989e90b6e28a451e844f19a228ec6a986fa809b013402e81f304622b8c3568c71182908c611882ad191e129c3568c71185908c657686ad10ed07ce3ed8af5183230c42538c8e809b07cc1188a7d0b6e013460b4231847608c4150803d0e5e1ab4136423b94aa0ab43978ed48463108411d82ad0b6e08c211dc421007a12f42db823102661fec3568440846306c457941f3807a01743ed82df15ea306454a8c8f0266108424f849b0a7605143fd8d230ffa16dc2278c4880bb18f416f805d14aa29f467987c313d1017615781f30b6e18f422f805d08ba33cc51b89f5145228f4253844f111d01760f985b700ba00fc3cf8c1083e733cc11881f314aa1f0c53e423193ea28a42d98551147107ce2db804d00bb2bcc3e18c16809b39140d88e350a4a109c37d8c14802301740f9801100ba013203cc07903450046008805d1b8608c2114c2af0c7a00f408582db045108d601f8b4e84632a345508a8d12b200f4085879905b61e1c114c6050e1d004602e8011009a01740f9cbcb0b6e07ca0fdc2d51be507ce53781ad807e2f420bfccf31c09058e002812f9c8a272a026c04d0b6e33cc51e803f13d101366798a368043166426e80fa802301742db85b30042058c008402194fa304401f8c16802301740c88421009a2a3447988ef15262a3c01083db14e6004425184a108961124394404d809a04ba0b1c00b0eda2a32097c79f169d01360268421000a36ac4e2404d82161e7c61785351936123c624849f009a1ddc06c405d8baa01742dc85b70b6638d453e8c1b182e304c72285251a1a126c7278c188253002c342405d8b720172084ca911c8a310202ec5d50b6e16cc02e842d17a22f545e18a6f179a0bac7228bcf0a4a1ab424d8e4f17a501765208a3d145227a451c82eb1c8a28ec29286ad0936393c51f40458b72008e01984890046017405785b70356042476780450b66001c4d6812917d202bc2d98bf515c21544350412997ea02bc5708bfd0ef21ab40b185d917f61f6c28f8a1d071204a2022c0330046017408484891d9e2ff45fb8007135a01141ef8bba825319f40bf4109825200cc011805d0b6e02bc0d5812f02121ab43ed8595059e313c2c98bd4825300cc011805d0b6e02bc0d5812f02121ab40598b510b260b3c5934109806616dc05781ab0166011427c82ad02520a241798109164d050e2ca8628825f00cc02e85b7015e06ac2d9812f0c5200cc02e85b7015e06ac2d9812f14260b3c401412f816612243f1898d07d62d2a094cbd50b8a3112022c001008904261a585c502520a2a022c25103de391c0f5835d008901766838033025e2eec02e89ad168631b407a8b730b4a2fec114810880bb04bc5dd805d0f1104be2db8033004601940978c6d035a07cc50b846517aa16940a18bd30b560abc2ca8b2683e731b4009806503220d2c0ee828d07260a2c0ed8d45055207cc46f88db1482074e17982e900221c8a0d6c01303222dbc5c2891f12362e04505834b1426077414686dd002208ec11a82e903f61c8a097c0330046074c097899f035a2f0c71a866c835b00cc63681430b661ab45e6891d17a5050e50b8203179e109c2ea8c6f09f104be0e9812f139e171411885b3183630f42c983ef035a1734627412f8046074c01983df046231b413685b30d5a050c192812e84db305471a8a3a8463008c019834b18da08c42ea87db051508c62ea86ad10f62bc44248a3a83a700cc4cb8b810b66028c5be8c6d141617544078b78829712fc49080990c4504be2c9834b03b607dc4b84023804616dc5ff8bfd17f214e442c40f59c6a2fa202ecb73035a25da011c033029602cc057812f007209442db82310b663554723833f06c60ef41df82b7073a0e840e9881904da22ec23c80230e2211642bf834701ea343c02e4347825e355412880391c8e0d8c1d08819088e35220a5cd07025f08c40198347015e02cc0978bd515ae356c593412f868e00cc05980010696196c29c812f02961d4a07ac0f516d10d1e2db834717aa2f5c5e88767145d119671a8bc2868f08c4232876703ba35141a385391041119662688a916610d1e6368a42846300cc1098d070b6e2e045c28b8715122dba109c0af09fd06ae0518b8082ff04cc400410995c22ec450e40f595a20a2c1568ac281db001c5ad407f812a183a019c03304a200e40848d5503d603b45bd8cb703e20cfc0bf4045837a068c03f88bb008a08c203fc2fd01ea01fc07f40ed8b7203b4077821303550b3e01c8464842703b407781090066094401c8cb71aaa0cfc2db82131b862fa45688eb10cc9084e5b98b81014602e456885ce81db341c019c033179600cc5bd82cf01da0a1410985b318563b3c3e6834718620acc0c18bb1000e15440f88a37138a132c60843478d8e0b3a109c03316f603b474f8212859f00cc5e58033185a16e461983df021101ee03d82ce863f01ec1f3404584962d12019c0ed021200cc2db80450b720a1418f88710a6a20d43f5431f906203bc0588dc3167d01160768033008a2f445e787dd01de2f0c14288cb0bd6127c1f385b3082a37a45e640458b7200cc02280ef0357370c60d407b899a1ed2022c03301da011403281910b6620c40588b4d1696241448481f91a9a36846ac8183068e00440d5831e806703b42dc8045021201ec5ea80331062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f45a685b30d5a2d2c5a88e451c6213f21bfcb4f0efe312a1b1cc530efe2d52105c00b0022010c1058c1709862d3a1a3ccd917ad0c765aa8403164d082e105831d12da307218ec0430416004400584c305532d5429c83468417010c0088e3d00160aa42dc820b016a306c0aa8b52855300440218e3d001602d410582a9182e05545a742a98086004471e845d0016082c15480b5000a0c743f089b5060a151457d84f50dda0b8c49986ad18290c7611e844f063a307c19f8cd8863b194c05a82f7060a16cc3858b4b1a0a2d440d08716855302d459381551785082e05a807508de0d7c21e83051346068401b8b3f03d217542d2820b06fd06b62ae83050a8a0c7432784da82ab05541828d4315f603e42ea84eb023d010e0d68a8d035a010c1f741ad86c600442dc8a97035a0aa454c85330b6e2a4c6a5889319360cfc52a856b15290aa61f58363035a03bc0088a63060a362c045833f055229ba1f5c5b906c620c454b43638b6e00440058535068e362c19f8a14868f39145a742a99d32077211bc00513c506b60d685b70b722a4c11b8a99152e2a3400885331aa2352c6c68a62846f2a3454b8011046e29bc418881114c508de0088a8d06be362c4188a62846b27cc12041ad8b6e010c0d68c1d182e3a0c60841ad80860d8c11b80438b6e00440d68235185e08f42278043055108d60058811046906b60d68bcb06be362c4ac41ad801606b41af8d8b04690b7e1a5812d11ea0a2a097ca9f155a1cd45424011825e00445c38a6912da2102097c12f14ea00442db8bff0a7239cc20941418bca074a097c12f00222a6429c834f0b6e050454c42298252298a0a0ca931a960b7a097c229025e00440a0834712da14e423288aa87172f4c2d28bc2868f0044114812f02822f5c3b38cd90de505061c5834712da0d3c0058c89085a02bc2db8c49169e1314686810b1afe1e040a08ce2868f10b452186f30f3e0d1a1c5c38b069e2a021c5caf907d616dc626845f183a1f0c521838b19e5117e72281b1082a0f9c24f870487d71bcc628845f183a113c1f580b314e633cc521445f8b4a0e2e05983ea868f175460e412f871600142db8539025d08a622f8229068e2f2c5038bb2868f117c1a3853308cb0d3450a43478452117c74188aa864b120c203422988be11941148347006e0c921a3c5b708f23a0c01b85b7068d08a6008822907df16dc1b1c3ef185d08a62db846506c6117c1148e830b6630e223cce8315e508a62de8e83147a2bcc1148ac5182d08a60058b4f0156014c1148c4886c716dc0088363154214cc0b144659412117e00885b7189a0fbe66d8e4487d7002c5aa439395da03bc57142cf859e30c21c5c01106c700144e84325864a000a1a3cc97128d0d061a785371a8e174c146417f800a2792008c5b702fe004453a8bf91ce6180a16ac4a50d4105fe2db817f14d200446908b8082ff00440bf82d50b8a3b5216ac17f05aa004216fc5b9152d0b562c98a9482ff16dc00882d50d5a05fa16ac34b0b26077411e8c48855330bc4998c2c8477108460a417f8696171466c8c40802300440bf85b714ea39cc695800b1d9d05fe0088bbb02fe29d45f48cf3143a1e7c468417f80222eec0bf8bf30b4a33cc50e823b17ee109c53a840f0b6e39ca11dca1d14ea1de42ea85b70fb60b7c57081451ce6117409987fc82ff004453a803f11a10046008817f14d216dc0d580b90016173a0bfc01102fe29bc1548bc301de08ea154ca6f1b8608ee5e580b3129905fe00885b902fe08ec05780b3055212241a0423b85aa08ea1a0c531055a0c9216ac531055a0b54077832580161f8a16ac93f15c50b3e0778c1884772a340778a7c82ff00442dc823b0baa02cc0bf82a9952e29546ad8a62847708040bfc531055a002c0a6cdc30fc5017602e8a90809b0014005898c802300445b7804d16f233cc4208a0b0f3e29a2026c04d16f6175427f404d94d200fc42040118b6601340088a6f02fe05345e185b717a2391417585250df62f3a0a6c5b917962b5c0bf8bc3055a002c6cc8b27179e1ab40a6417f9b862f2c3ee85a517a616cc5e68e611d5905365ea8ad717862f2c2538bcd05be2f4c22f867d1b521454448410982661c92026c011029a0134084817f14aa25e41f581f282ff16dc00289c5007e272a0a6c011009a04240bf85b30212053452a897907d62a3a0e9c5b71525053601e81d30212053444b41d3826221ec35686b10d4e18840f6414d85be04cc00282ad0b6e11744e5844f03a504266798109029a08066e18a8c829b053451b803f0b6e28f20a6c14d040208ec2db8dc3185e06c421386ad185908ee618803f0b6e3122100c133055a18f42db845d1dea0b7c13681d38aca1ff20a6ca5515da14d4722886c821333cc00981910b4a1f6c16f823b021223cc4778a9513d236a464481830b720e2c1a0820103a62a5a084ccf3047604242db8a3d1c8a14945818704821333cc2d2823b021205346388c42829b16ac44c410999e608ec09985b708ba053438c8c410212113c29287fd180e126a0a6c45d0b4a16cc2d587790b7216340a2851f0f921ff4400814d1b9a19f45a9423b94aa27d42db8af30362002c2138ab90b562bc2026c011009907ce2d98a8e80bb00144e4404d809a01746798a2880bb017402681f3046233cc11d426d8f6e2a3211dca371b5a) (ReplayFast.packedGroup 6 0x6b66fc81558b5e03340c88155070e06b40de81cf07dd06b60668c010b5e05541c3846d0a66064423c81ad039e08d40d4800f03020abc59b41cf8a1e073c64b859d07ee01de03b827f09e911e605c800f029a33ca236cc47187e06a40078ea516aa3b145214387819a02b468383859cda22ba11aca3f15b6310a0d6cc37192628e20aac0091cda2742093c50f07fa1bf40d6847f0c450336066838502a9033623c8235180205546e184cf019a049c23640cd870e03342368771186a12141a6828d19120bbc5ad40cd870e0334236c46d1462122c50f446d98b21c845274387986a28c43f840cd9be217fc21c812709920e1c315840918da03343d24235846a2f2c11a8e6d17ad119613f8670846b11b46008465046a370c28f8721149e1414524423588ca11b460082350a29147e62c8501148914566158721146d08d60aa846508da30043d185b50b0e06a43908a43148208d451f446582aa02b463684651d8111b62678bcb08da3b62267cc0102aa133c6fc87a91289133e26783e11b79133e0aa8c0108ca16bc00489691066272a232c5ff07c3127c66d848e82ab05540be836308c905562678bcb099e055460083e116ea10541208bd687c32f5c2998bbb17a613646ca83e117a905562678bcf1802055426780ad179a06a47528a1709fb31b424a44cf899e30046b0851516ea105427e851e8a2b30042678d610a29147e6018a3118c1145628a8a3117ed1456605859318d1133e60081551ac202b461b8721001a07e65488c6d147505560fc8c01099e0ff442d8dbd093e05542368bbd17be0abc32344cf9db207e60fc8dc3185907e660084cf0b7a1bf420a8d3703f217a420788d71c6e1042267cc011ac2370c65543179cda2aaa0aacc0102aa0c5c26782031bb6267a18bc155062e133e5e5846d9c922f5a18bc0ad18da0c5c0aac5150dfa36f4267846d1a2e055423f83fd082a300401781a51bc6147c6968c608a3f35345258351149d14562368c011ac2080c6ed89c888db300423686fd082a370c6ec8c2c89fb0904623446d815a31b423681f91a6e376c4bc44f9853632ec14e44e5801226a226dcc6d062d11b6006846c870b0e141f788e6870b0e1423c44c385420e6a23ccbd71cda2f2a1c2c38508f112f607f815b09e911e666d8dc108bf361c5f9438588f202ac75d8191058a063c22f82c5070a325a23cc06d1bf211e466d892a88f301b41bc446590be11e423244b9801e2d9a242c505180911e67368bdb1b0e300a232cdc318c10d8e00683631801117e22f818c888b0d3469a436386c6370c21e844488bf167c4dc44459b860d8c552838f1d8a0dfc4f5443d8a1e239a1f5c1c907fa1e4a1f0c2e50d3e124434d828709ba1b0c33d436386c610f442f83eb07c110f61b183ef9cda0e7a1f5c3eb06f50e7e0078b5486c70fbc42f843d06c61dc41cf443d97c60fe66c38c0887df39b442f8a990ee22f5c6c383ee8063072401843ef944e254c64943eb9b0e1a1a1f0c00f16bd0e7e1bd8d8714320dfe2138d2c86f727f45de436394e229dc552834d17121a7a1aac35905390d1e37e8cf100ae2392191c86316e90c760db863a85ef1de4272406780ce143216dcd9d12dd037616b80dc848b02ac6bf424386460042022c0450021008e0118010806700cc00840c581660312112c0b31771035605580d481d703ac5344217886a133c1f3421584063262105c35f1cd1073e008810b015606b416d83fd039d06f601b843916ee085c1f380610abe0dec35e41ad815626ba0aac44507f2048a0a0c5b5019d03c625c878081d7004437740cf8baa06aa021c533106900462db804314d2010c06781ab002202b4021800300162c4418285c2819f010c10a40a381462c52021c5b9019e03ac1058011008638f405a8a63060a2bec60f86ed048a03c2067c0430416055400880eb1c7a050405a8cc914c629f418285451a862bec07c81ad1c6639fc27784eb0a762a444f481770796033c112848500c505060088043041603ac5378a63060a01d2075c011008638f4121820b152e03ac0a08a9881d7010c105801102aa29f42db8e33152216cc5478a9708ba2a4c09486ad152a02d4664871d0cfa0cfc1aa81dd037a08cc0d182e505ee198432f8d0501d617ec4344243808605541058011016a29bc53e8e351df905562db824303aa082c18e8011008638f453180b502a90c7618e834704850c760218011063a1754121820b016a16cc35680df152e2a3c52a8a9505661d346da89e9093e10e41f0431d84860c741a3c20b152e2a4c2f28a98863b082c1218a9707be2a42121c2430416004402184c314c5090e1058a6f0022010c2db80df041602d465a85b3063a2a5c5498a99151e2a5451786c5067e2e5432f406782e6090c0334245873e09141b2431d90f623644c741ad835a350a105c5b704150aa605a82a48547167427d420b80860044151800b06fe004402182a30016082c4b683628547082c00880430552002c18e8b4f17a20c141518c1e863b113c18e8305183e0cfc07882331a7a0d1a154c00b041600440218e3d05520c1457d8c1f048a03c2105c20b0086004471e83eb001638cc2dc80b516a63114182854515f61ab400286ed05c613d44e743eb87a2002c1f58b4f1b16350c35381ac87d73a5c1e883eb1a86391429281ad835a2c4a1f5cb271c66)) (q (ReplayFast.packedGroup 6 0x94c25e853312fa329c13c82d70322073c0778e65093e036419b81d1021633a44f7425386f60a5c16b88ff194e07c41ee883904a62b144b34253852e0b5c47f8029194e07c41bd83dd1072094a1eec29705ae23fc06a89b31b0e0dee14b82d711fe12e416b88ff06ba2b144b2435d85ae23fc1ee429786ba0a5c162818f03e202b43094297899e0a5c1bd83f8899f0d741fc84c9869a35da14bc29706ba0fe440a8a3117f50fe61ae84c901aa0fe2264c35d052e035439a8d87181d0d7642f835d097a13245de84cf052e1324272c4bd107a2f6a264c4bd052e0d742648533099e326c5e044cf89863a32264c53319363c3a25ec0d517ad0a5e25e8297099200a46c384cf17d5132625e82970992133e162818f03e2342a264c4bd0a6600a406a86690d3d12f614b802901aa0d740068a8b15fa361c5f8429780522f1406a8bc90a660d7434f821980520cfc25e80ad058a06340c782970432087c195800f01fe0c0459244bd8052035433444b981aa1392245c0290b91121606a802913850d7642f848517f612141ae8bf3011a2872242c35d01aa122c25c84851462319a242c0d5090a108412080d518a112e61ae848b097203545188c3489730354252808d1cca290a245cbd30e6a2f2a242ca3114a10d76014835d17d111fe014825286bb073c0148c11040a0d3444342058052035460e41cf80522f0a08ec11d06e9052e10288ec81ab035470d80d5097e052c1e088090292120c0c8848b039e118400689e9084200244bc838708fe0d742dd86cf1c25073e0a583c1039e003400780091dda1214531448b81aa052c01484611d7912160e48322890702bc26288be88ff2024675838708b60d74369876b0471118601c8c8c85ab1b4c11c414b81aa02bc014814b17d21f7c71a8b428297361c0a58bbb01aa16bc2da8bd5005200244cf82f1001e0a24593800d0542325c537818f006a20b443e414b85aa118406a80af001a361c53a8b1f1686003c7338b3707d211c40a5446180520ffe6c38be885ab0354014819117a22f0c0078b2705aa16ec160852519d2391450b877114dd0b56593800d14de0ffc76c40d590be0b5406a8bf287df108402542d590be0fbc06a846105aa1a02230c3ef01aa36b45fb43ef90be03540148be887bb00a44ce426986c2062a06ac0d511ce0354134850f1d81035613480d500520f7449b83ef033236b423043ef80520f7449b83ef08f224347704479801e1cd45a844618eda2d321f7c0ef083e2b041f78ca705ae07c402543ef8e921d1a1eec3ef032211841ee846d893e1a02230c50f001a1cd454a43ef8052143c75e43eb805224da116c22d15a50f7605582d71bee21e21d8c0ab021638a409b4387901231fc67580fe86d70d74367823886cf202463f8ceb097909b61878c5d01fd09a66c382690d5a3ae401480d5179a09a45e18bcb17a612940778d831d1e13744cf826d0eee33d2153c30f031509b60c782211d1a042c5cf42699b0e00a45e78bcb1b5a2f0a047c41f001a373c63c856903b2023c2f442398aae1aaa06ac0d5047208440e78cf109ad08e606a8809078235ac11c8ca712fa082411681c915a6135a11cc0d50052073c2d883c11d7a06b41788289054223fc26b41ad989e29046228749186503560d686ad035a25f40e48ed901aa08d600489c90f62271206ac97d0b62072406a41ad9b0e2f2c5e980290fcd05865378bd1019b2f3c6688bc280531754066809f194600a442f814d9b862fca014c0b900520c5c007814d1a0d035600489ce805309b4066819101aa135c46281ad02c200a20d6c4d704da06b40c882351d7e00341918a8d152e29bc54a8a8f11de322c0d28dc105e208e4705865f081a381c153826906d50d8e21c82230122397c2fa806b03a103560c880cd046a09b442f83630782202426b8ceb18fe03fc1ae80d51d7d0d8e0068a8d152e29bc3d88a90835b033418b81cf0359085e10b8480868f370c5e5426d8b6a09b41a383c10902003c1b187711b862d221b1cd87179e2f4453786e717990d1e13681ad0ee2370c473426d8b6a0c5c13687910072135c014c791007200a2136c3170b6a02e4007814d1a0e370c51b8c2d04da35a218bcdc31b0e2f2a0e7c8091ad6073c13780ff06ba1b32018c03107d508d611a831686472e840c5431789a21a9443c431581a6120c031423589a2216c4be82d70a59085e21c83668053085c014416199d61a9442f816080530f1c11a802907c905864048c7f08b603fc1ae86d301aa0c540b083b081ab02ac0858c97075603543878cc303d108d663f81571172338406883dd11f107ae1878ca082bf057c1d8412793d22a441bf8a98805307340148780819b1754066812703d6243419141eb824e03340f580390f22143c0be8363097239b44aa41eb824e05f41b180cd046a07ac61642359012085c35e41eb824e05f41b1800d062d073e1048826835b0d1c26b4155848e07aa093c1271b862dd420a8234824f30046e18155017203340938d0718622fcc230814c824f370c09341559b8603340568d07024f1fb4066850f0322370c0aa84f7024e073a0aac1551b860334287819109ee049c36085ba82ab16bc0aa8b75082a06b411acd2d186906b6669800f00a62d520aac5af019a06440aa81ad046a003c5a481cf992e00dc0e7423582aa03340568d071d81) (ReplayFast.packedGroup 6 0x85c0108055122e27d210bc20f096223342588055042e28e40078a0311ba29044808db4842f015467885af03e2326451e420f816a008402a8a29041e30746ff8ae3001e2cfc0e0871f038a3052107c35100420f4c57141c59bce0ae413641bb80123b0c02a891712d1061e12687750109015605a8cf300aa379c15c82bf016a25cc1c38c6d076238f41f780b50602040427781ba813b085c1b14055905e02d4010838700aa1ffc720820f006e0afc46a860f06e227e41ee809d00c213a42768a2480ab0e1c417802107de237402a80911d1a088c0e282bf07620dc40e0845680ab0e1c1f7805503222f0c0c38bd7107a2f3a0c3c8dd016a37fc0e0843d030e0a3a1f7c0551d71070605a830106b60a7a02ac0b5070e31b402a882f00420fbc1fc80911d1a088c0e081c5057e03fc1b8845706b6307c1808ebe88af02d46368e3d13f20f7427784eb060215bc1e5806287f302d4636882f00420fe40068a91152a142452a428f983e2b3c17c83b0830f0be41478186887b02d46ff829b05720ec21fcc0b518da015475e43ef870e0154417802107f227e41f784e909da024474682230b6a0f2c0e482bf06e2018c1418e2c87f32c2405a83f887df0fbc05a8c6d001a10d654c883d15210fbe58480b5070e31b402a83ef07f337fc75483b087df00344fe8a8a87d714e434f43719d9a0dc21eec3dd11b227e21eecb130b22187203fc03506c201fc07f43ab956236d4554406784ba115c36b861680ab379c15c82bf016a25cc02a838718da0eac1d8830300ce13b40ddc1bb086214421d8c0ff06c231721d5cde7054202d44b9849f105e1f64006838b8b16191202ac0b5070e33c402a86fc870f02d463684d685c307d40108be915c23a8c5f942ab98be1c7c57f4119839233c447f8e53052e3464199811883eb07d400783d11b0e03540108ad7142e2c9c1a380b307160aac5e78c931b52149417882c117a90aae0108ad70b561d9c1e98bd6826b04d41708767102507d60078d87164e361c5e18a17084236ac5e580b3070e0aac5e7871303ea31e2155cbc3004210846d58bcb01660aaa1c3c81717ad0dee68c865686cf370c51b435d991630ca1aac00d1d823a8c52a432d9bbe062a191cbf71ae6287212fc61517e5094e21a84cd07cd045e2608c5507ca11ec45040d98b36144c2a08d1481ab00244d680090faa267a010c0211c36045c06c802917d203540148021183a02bc1298c6d085a29f46528bc284a7094c40480d50052008460e80af001e2cfc08584c3173d094e01481ad9b0e2f0a08bc117004206b40578c6d0fbd06b60d68117804202bc12f8cf301aa008412f80d9015e341c12983230f222a0c15081168647036412f825301aa0c36007839f14060dfc5a6425381aa008440480af1a0e042c1298b9f0542003477c411787360e7a078c11701e1097e6c3825e81e302bc2d080f0852f062c7298d190055097e12f8021015e13f212fc0d5136e2f5a129c2c11c4213c4704896281b3094c06c88a484a703640148be909ae1dc406c81ad81aa2ffc40b8a1c81b3036426b84610041036606a8ed9001228c44e8404b8c6a11742434021835a012c1c38021058a02b41aa40218096008401b8c9701b20faa010c02901b22fa402581ad0042036412f80d50052094a12fc8090156042c1b38777173d008601480d9004229fa129cb3f05de33e460e402181b206b406a802916c60fac24780ab0216127c24880210f0106b602581ad0072036464b848a835b00a406c832c826f113c60b40d981b202b4129804b058a0d541c340d980960f04129804b01aa0e1c63f813704221e444868cf1031e00e471681cf04aa1dac1ce83b101b2239a09bc13704be012a09bc0d904a62fcc06c804b1012003c5a480ab02162e7c15082d7026e0a2417881ac84a7012c129825f81b210f2129c0d909ed08661ac8b34824308240c5827503cd036602580d9058a1ffc07780d9002a0b140258029031e081410887950241047608e8b9e840b0b2c2cf818c81b303640778d0700950486007854f169a1c4c50140d981de012c40484d701b21ffc5cf810b1d7d036602583c105ae0a8426b8ceb00960e1c63f880901aa036410887911c5a33c40e7845b0ed60cfc1ce81210516229206cc0d501b1073e31c85a30db504de1c3810b061a03e41d583a119660c8c0c2813681b30034093408f84be0a72025c2971076023c14b8ca70096088c0f8802901b22fac4bf8c0281b3361c0478029178a0a5c653804b04461392047c0d5052e329c025822303e200a404781db0cd236b4414408f852e329c025808f12fa09e416b8191001e073c07780d9066e07440858b2681b311b406c41cf81aa00a45e48219110d023e06a8297194e012c11181f105ae16f447f81cf040a11fc047853318f226c2047c08f181508160e780d5052e329c025822305ae23fc2de81f110721214004808f13c1073e14b804b05ae23fc1ae80ef09b5012e0e78029040a012c50f881717d5012e14b8ca703e2012c41c82048097073c14b8ca703e20b5c01480b914322f14210800f0e8a012a102c0d5039e0a5c65381f105ae00a46128a4f0842003c5af80ab0095073e0e78297194e07c4102853304a620e46748a1c84a7081414b81cf194e07c4014883917d1081614b80d5040a03bc5218ca703e20b5c1f741cf852e))) (q (q (ReplayFast.packedGroup 6 0x154010819108aa3a840c7800d03fa0cac3fa407b82b2005405882c7031a063c0f8826f004206440068105055611546cd81fd1a3a01ec64c854285570b1c00a80b1031e07c4004800f132a26441f88992820b0564163818d19ae063c137810484ab0154137811305560952195c7590d26134a155c159002a02c4163818f00aa00340c6802103220ee422a8d9b03fa347403d838e820b0154089819104ca11540fe810506c213341ad86d30d56389c29f83a50af2185a132c265022509be0898159058e063c0c6826f079e243a137c2c706e5095661181af1841087e5e3861515a9056608980550042064412a826f043e056422a818f031a07f41b0834306721a1a0acc21f00aa00845e5815915ad087e089825504de064410f82ab08aa063c0c681f103fa0d841ad8343053a0cac077800f1b862702195c11300aa326419a8c62855709540c882aa843f044c12a826f00aa064410f813a8557063c0c689b903e20cac6e381da843f11540c7818d043e07f66bd8d01077607f414c426580aa04ee004813a843f0d8410f8264851f06946d2426f84de0084155828e82b300240ac42ab822609542da826f06a60dfc22a818f03e20d84155437f84aa0dce05f84de84df015412a80bf0d0e044c1a98457031e11541b0826e86a70d6c181829884df16d4137425584aa008411a8dc30a6a11ba1a1c35b099d0ce66e184290d0108d611a82f98e6a2bd2155c021055632645838e9d13f50aae64c8a3d0e3e3102147cad70a6a0fe212ac1c705720afc150811300aa008412a828f07620aac17c8be117be2f6c5ec8bdd0c3619f46da849f08521d6c1f242f98572044c0e382bf051e0ec415582550226015401088b705f2044c02a88f6866b03cc62d42f980aa319462b8c5f18c6142464c8c230da237a2155c35b0d9e3842147c05517960954137c055146e30bc47d8c2c84ab071c15c82bf022616d412a83b104cb0d6c16a425580aa2f2c0898055004209541328d73185909960d78a4684ab0aac52641c78012071a11acdc315c5071e22b8021038e261c39a8dc31301071e22b85351b86185475589be82b318544d2413b846a273a089c113058e09940ac813b04aa08441e38b051d960a740e3870c84ab044c163815911fe0994147813b058e0a741ac835301fe1a2c0a88d1c82b309940898159058e055c63f8455031e08340a980ff087a0d6442a869282b3064408982c704ca055c0c7818d13720ce40a9411384ca044c0ac821118fe1154678818f057e38b413681cf06b209543b5415989ae09940898211078e299c09e82b903120cac14d411382260f041324113822601540ac802104de00341b9868084df00341b9888107b50566132815908aa31fc01c884f01fe09bc272415984ca0f04089805502b1079615c82f9027105661bf800907a236ac6d68dba8237169c08d411384ca0f041c3826500aa044c5b1802100aa07940ac800d1d262a1c41a8a5283cb28ac6498c2082b30d0c247800f0e79044e010805509720714132845518fe044c4a1830d016231cc0f081e5031e039415f84bd01fe0e94080411380aa099401081c509ee12e422a8c7f09d2000418684bd01f6044c19a81590316394c0f1848701fd13a6274826489ef115463f84e90002215c15f80ff06b2085a274c45518fe213c07f84e586b207ba25cc265007231cc1864387897209941e0838689b7053c22c438780120e1a267c0b1090d130e764811f0f7e0f9a25ece890af60f9225cc265078201546168a3719b6324a1bfc00912d627541bf89dc891703fc1ac848786020a7a242c2851dbd11fe0778bc288df3aac41a8c1888db39ac305443d8b421afa1dcc055002a02c432442658772099421e845d81de005221ec37107710f7605888e684cb0ee4132893900290ee61ee826508ba10f439a8c5104820ee420a800d0012310c54a881b1399118601a80930c1d11761ee8265004210f422d8af5102a2be222dc4a71cca25841ed443d80422b8c60c84a91cca30721eec26507ba0154010843d15d9115615c8e5c887b0154618843d0962115422b88ff0542191a22bc0551bf1115602a84550c6e105420f8c2d0446359c760445589620f643c28c2a887b015460843ef8572071c0c643dd804201541328aed00aa30c402a8c110c6e108451b4265850a09941ee8edf00290f761ee826500420fba1fcc83517a50fbe56b8bd700862f4a1eec26500aa2f2a132cdc304c90e1e4e4896915b627421b8c01501620d8e02a88e6851f02c426f426580aa093661a8cdb1a3e1a7a10bc303053d071626a8d1707cd061e3898e3118f101d622a818680ab01d46f382a1016a25cc24f882f00aa00840e28af5191e28fa107ca391b6a29020f5ca430a0a28f20e2c0b507aa25ca0a5cde705720afc05a8973096e12ec75480ff061e01ac2fa842f0295070e6f382b9057e02d44b984b7199a29b40f541c18a72104420a8d0b037707c4485413b8412070c5824075837602d40e28dff06be01d423782c7057204ec0e086ba838b06ec05a8d071d7a02d46838055157610840068d2d153107060e6876b08b6099209dc5af06be01d42d886bb0ed604ec0e641bb804201540dd882f142e2b5c5e18bd312021ef20ddc1bb105e083c60c80b5105e008457a8055147e205c6288dff001e2d440e0871f038a310a107c1bb041e) (ReplayFast.packedGroup 6 0x34b2052c027003e00c450e8be9014a2ffc3568bf71b3231e46ba800f17e6149424f8ecf09350296210803104822fcc0ac80b31735009e00f8135004e055c3c882a1007204ec14586ad069e22ba013c135014a009c00f80091da627244418049188e399424f886307cd04d601881f5003e009c052815504a612240188021143a051429a81330d5a04d20aac03103ea2fda052c01f014a05541e385a503290556013801f185a16940598ee0814b00c40fa80a4815300c40fa40a5803e00c40cb8bf2809300e410440279b8605bc2f0801f004e01240e08df8811319342ef404998aa045c4314027804e01240448c2b185e1b9c5464089803e3bdc2d24049803e178412a8ec0804f007c2f0816f014a08ec213825f004e37e463f888302aa336c208402782de00e421385e1003e169462a84c10166345c1f2847b08b202a40418089004e062c0f8804884bf178400f85b5040e0cfc1ae82558b6a1304089423b946e08b662a84c104760f92104c15504121ee40c541c798fe220c0aac03902aa0834116415582aa063a052c0a5006205320e0cc7f039223fc37e8dbd07fa19341c885de832f04842d2416f806207d40188a1d1ae62eea052c01f0b4a02cc0ac4055806e029200fc01f00422bd400f802100aa05bc39a8ae282df370c02ac01f00aa00840b741899b921f920b7c00f0fc6341c3f240c5866e0622052c7ff1cb20e3200fc1c702de007c0628c3110de306200fc16f018a0154052801f032a087c25488cc832b3724760401f814a05bc0628055032a003c0cb801f1da62db460a4197985a1424608419580622fcc5fb8e031b5502960b780c500aa02943c88039157502960188021014a065c004800f0329065e52385091455065625482b1106a363c6d486450ace0bc417385030cea139c37f810682df03140b78dc3186105be0188055018a008412a82b102de08440e08abb17ce3b020b7c255018a097c6e18196803f12a415888351b1e109c6d486450a4e14bc20782f100120654371850302de19d440e88eb003e187c2e54197985a003c15884271b52321420782f1001a065c0b7833f00aa324c5468c331a0e081c2d886f91856323c22485ad095a0c9a12fc0c506cd095601880c50299071e1e08054818b01541e080c500aa00340078a950e022d42062c1c704aa031210fc00d1b9229f2062c2b105120b9417782f1043e1ef459f80c5183509560e380550062008410582b10512003c17282f1043e323c24f83e507ce08ee23d85610885087e50180c51481085e72f88e0841708440ab8e5f1ca20b720e3c03109120154007800d1d9e341c53a41c18fa223f2089c3e507ce25cc68b847b0aaa02cc2218abd092d01861fe81c919e21bf402b802e80ab044c0108ad7038e008408981c1006201541058e8d0122088c19882dd07021254214803500c210541ed8dab1789082e08981c7004207041058be5178e36645ef420b8416087c5e241c1822600840e08ad6841714245e741fd813a06fa0e3c11300422b5c1a381c18382044c5e9800f1b520ac459382f117aa0f5471041c1822600c45dd41bf8122088c21c83251be1027611184cb0139056601888a48227361c089413b80621f7a089c113006200845fd825f15c1044e6c3811300a9016e02d8c6c824302cc452411380621f7c07ace17114903561e485d7137101ee0188b1e80ab01ec02a8121022600c406a81f501ea2fcc6e182e081eb12240078b371d9e16ac07a412180aa044c01881f5024200c40108ae117f638fc5f44121806207045ff4113806207d450e40e9884e08ea052c9f1143e288c6cc8a1a80ab015403dc03103ea2eea02ac03103ea0c8a018c11300621ab402a406781fe18b40744055822600c40e3805508aa33c4187834300ce01ec23c893680f7044c01881c708aa0154678830f06860d8a02ac06700aa00c40e38113014a01ec74a40a588aa04641ad83030d9e1aac359853f0b3615dc34a867880f700c422a8113004201ec7468223057e09b423083431d7d01ee018811300aa008403d8001016204641df835b0da61aac359853f0b3a166c2be8579080200b42f980a480f700c40898455004201546ff826d06b60d0c14e82a111ce003c5a88ab917ce280a033cdc300f600c40c8806708ae01b42dd4067822600c402a802108ae04641ad86d30d56221429f84d507ce17b40338ec08233115435a826c820b0ae418d829a80f7044c01881c70b621154670807b020a0afc2368291052609b436786ab0cf222140df4105831e0d4c187407b88aa37fc082826c8063044c018835f027601ec163829d1c4e22d400083a5024217e4750407b822600c409d835f0472056408c8e77022601ec018415987520eb456e808a82330d7c09d82390c2222d40f482b90412046209dc2bf041a3b2a08cc2d501fd01ee1af807b0002213c3338cb704720dac3e28ee280f7082c339808a806301ec0188119058e23fc76c4031823201543f9807b023201541f780311db1046603d811300aa046416385b111fe04ea08cc07b022616bc0ac88ff19e20afc0f881fd02320d0c3b28e7683fb01ec0ac8cf103e204643b280e4823311540e480211d7e05a408c415984ca16c403d410586b6085a03dc159002a12140ac807b08ba0dc40ac407b84de095403d810502260024435410580f609bc0ac82c70226)) (q (ReplayFast.packedGroup 6 0x25a44fa8e6502160b245da407f809201fc040809f0499020604f80b5010101fe024805b813e064c02d407b814a01fc6af81f10012003404f807b186231444e68a950eae090203dcd5f03e2002404f807b1936129429983db115e1d5c4e8407b986a3b0401a807a814b01fc04f8d5f03ee28fc51b8815148501fe05a807f013e020663689fd115d01fe04f8e7f00b727f45214049803e00945b980a516f6007c02d8735170601fc024808080b7007c0078b11170e14cc40a8b83158a282c004899719f603bc3e081d500b615cc2b5810b060207ec1b2405b81d6024c01a8b8701de07540d5805b04820c0474340a9827e0d92052c01f004a2dcc00f80b501d631b471a8a0a809321cc0244099801e3b3c5a140898ad60b2405684c50dc100960068031004a29d2018c0251d7a009e0128903004a009c0068200804f003401389e90b4a2a5400f80eb005229541528009152225e45db87a90689009e00f819301d500960128be9004e0094018809f0395009e012802717e500960128027016224dc6e183dc8063007c5b98025003e266a012c025168e007c5b98025804e0094018809f183a02242828c1681133044044809f183a090420a86251d85022651487210b5e304a02dc29f0dda0d9412e89228063007c5bc8025804e00946368dc3013e28dc2808c34804b31b400f80250062016c040cb8507be1ab45bf405b803e00a40404031804e007c014802d0a6a2e0c41a8ac6805b007c5bd40258062016c636809f05f600a40ea801f005a02fc18480e50586368c1b282d90e860e847078101023e13cc01280850b6a136a012c099004a05e2018cc6d0052075400f805b013e00b405f80e506ee2802016c09f001e0e7c2808a02804f00c401680270b4a2fa2013c02d0b4a009a03dc53906a235244968d3a805b01ec01689ff003e2dc404f81d50cd2351203dc02d004f31b40138e9f145100b6016807b18da022400f809f170a0f7c0078b7f0b562c42044c029011202946af81f703d5029601480a5052a357a052cd5f03ee27d42d78bb7035228e2044c01f010302045c389f7141502064fe8ac880f7002401484df1c2e01ec78887a112d101fe00f895e80f7007c4cb402d803e00b404f8b7900bf027c02dc01f005201262da81aa805b01240168be8809316d4024831901ea012600f802903561a2401488dd1582007c0d581f71a160e7a018c0b5024100b646e8936804f007c5bc402181de2fca00fc021004e007c02d80310d5a00b40cc804914622b5a02dc03100b6009c010818880b702a4016403180620f040108027005a361c56b404980422be2018c02700422bc4024802d004e008402d8aed15c6107c010801f006207d412087e51e22071c57c405b8092009c0108ae3083e122400787e31735012602480270042370c5764049845a007a016c03100422b84013c027078200b4024805b0122072476c405b80b6009c1e0804900be2f0c5e78d99001e2f2c0b08e17164d017e00f80270782016c024802d0b52017c76c405b8b5e00b603d801f004e016c1e086ad00922f0c5e7841f0206008409d802d092901ee013805b078201ec1a380499b0e012203dc191003e01ec03f84c107ca31542188ced07f6158c69484ed0b7501fe00f85a50166137a03dc01f0b4a02cc1e08eb9003e17dc2d280b3032200840fe807b01e63b8203dc01f0b6a169405988608093009c0248031003e01ec5f489ed004200244d68cf10392088c0068bf714ea02946d68bf280f700c400f8021032207f42d785a9163e017e67881c911fe36f41fe827d01110126018804917d2007c013805b0042003453a8009135a00b45f98dad0d5a2fda024c031004e016c00489ad0fbe00c40c88021003e0f0401a8049012601ec5f9805f001e2cdc6958273088e09840ad808080f700c407a405f812600d42a58c748093024c28e8035009231542608ced0e7210c4694858311d1016e01383c100b6017c45784c90929016e01383c1004e017c00f802100f601fc09a8cf100b607c411186dd020504d6013805f00f604d40aa8e8d054200c437b41559d8600246fc8d99139104d670b84de80ff01ec013803500be007c010807f012600b409a8e8d04460b4c30741358062055203fc01f0042064426f8e17026a3a3404882d3059a377c1df807e82ab040c0a2c7671aed04ee5e68bc31cb6267a09ac10309920de2081cbcf179636645e1407b80be009c00f8021032207f4081831680b7220c052805b0392040c016405f80622ffc02f8bf30a6600c46e086d880bf00c403d8027003e00843ef8883014a072401e8b43005a017c081c86318a9029670b8168805b385c049805b0eb2040c0164049806a024c001851d016e012418f83e2809300d42188437024605744744027803e04d43568027014a04d40a2802102761084054801f07b600241aa84a7038e2712013c135014a009c2208145027610840c880491736194c17883891c76201209dca3b1b3204ea024c421006207d400f8009001a003c0aa888300923afc1128a9682ab263411289ce828b04d40528027003e00c40fa86ad001a3b0c0e38a7c826b009c05280a9026a0514210815502b2116c0ca4159878e2e6a0aac41107b6149424f8cdb093602cc186414588b604ee51b800d13d200c40fa800f0e02280a09ac031183a07d410f8a2901d2) (ReplayFast.packedGroup 6 0x9441948e4c83130c840bcc357118105be0b08037048606dc0e689db1a6239540f081e301fe068c1d4830b047225f408d4161856a0f04121415986861f3a0aac1770935015e02b86568237195c117811b1a4d053e35a8b8c828f0c6c185830e827f2e341878da681cf00cc0228011016a039a09dc1291691021e1638ea1010e332c3588b8c810f0b1c0c78cf71d4200542d98001050a32f42dc8d9b0fee347409d84c702d6201c1f18e27033a10240a3814f010e04a4767413b997a0c3c0c5818f05a62e3209cc01f013e03ac09c8039027e06ac6468155003e027c34b813b01322dec3568735170504ee00f809f01d600a409d81aa82ab04fc04f801f16fe1a5c0d58029013206ac6d68b7b015e0baa09fc01f013e03ac09dc207067e16d46458b8482731a5c07d41359d4e081a092c1df0f1e062a090cd931a72063a013c0771b86009a08fcdaf0319009e2db8ba300ee16bc0138029005a30ac3eb8aec804f01dc5f983d1023e009c5e5411f97e6003c7608e931691026600f8b79013e3072047c037148101de03b801f0b5e02646158ec116f6027c0d48c350212023c5e5409980ee0264081c7d50049038e00f811f16f902662da80770132038c081411f813e30fa081c0ef001a007c5c28a97013e31b46298ac51481038e04c80ef00ee003400f80e314de03ac679809f13d22b1445740e380ee00340718b6d01f7007c5b7809f17ad038e07785f70a6639941208d570946128420b849109c2114c6548d07126a24c4394409980ee003400f85af16f2304c53e809f035230740848bc3011f2c2c12b40779c1a023c03b853712b501de70685b7173a01dc31e8dad01322e9a047ce0d0b6e2e745c880770b6e18f46d68ba7013216dc40b8d2d141e1054304407780ee38342db8077173a1cd45d54077811e02e42da85af0b6e007c07d8b791826306c60c81a9001e038c59f875d1d86339464b83e900ed03ee07d8103186101de085807704fe181c48c410381f6007c5c1809f18a204245e980ef0a6633a411840fb8e6a023c2d780fb0b6a16dc081410994620092081c01f16f630cc0d48ce5192a003c1f48785055e2d242328bf281f703ec2d78c2a81f7007c2d784a516fa027c7328c3e811f16d42d785b701f6023c081810915ea2bbc00f8ac70352003c071802515722b847208ad68213042461884a7003e2e0c04f8e6518a104260848ef3003e228a084c01f0b6a04245bd801f1dae03aa084c4b1013e047c44a88350a66314a081c5af0b6e16d4047801f0211023e5658b9d17462e945d68bab159a360c47880ef0aa236d44c58b6b0542023c5cb40fb8b6e040c00f8acd0b6e040c00f8bab0b6e040c00f8ba30b6e16bc2da8103020e007c0778d8311e203ec00f8ba5175a023c1508844811f023c09c4107803e2e72081c5af0206041c084cb7918262b8c3648c18820f040c08381090e6a04245bd85b50b5e30ac08fc4b1112a30ca084cc311706027c4498c50820f2b1c04f89f5102e2be2081c5b50b5e16dc5b58b9d174a2eb45d58473159903ee5cb8b9d174a2eb45d58acd0562211207acdb50e6e339205fcb1d0153001c4cc40a58a7a03ea049c04914d5020605285b90101020e3e58b5081032e5c03dcba9014a01ec5ce80e5010202fc58e40818152039203dc0a5010201ec34b8093163a020c05f8ba307b6129404c4093814a020403d8083044a36ac5d140838842283c5bb86ad012501ee07a808300f603966e18ba280f703d404185b1174a2e9c072844f14d600e4646807a81cb186c20784130bfa105429286c318aa1aac049c3b51755020e58e8b9d01ca2e7458e8ba7083e002c53580390b62001c4cc840f088e323456680830212283a041c0930f5a1d64041859d080103d65d389251252194c06f80f5173a02a45d18dab1a561a046608423083212d2054c17d015103d65d3841f044a2e8c07785b1174a1d8c6798a0e8103020405280f5175e2c7405f8e6d174503d65ce8b1d017e03963b68ba2817f002c53580391d5e0a8415682af159a2eac2ed84c50cd61942040cba9014a02045d785331c8a29ac01c8eb1192e2b32040c17d01022e8c054c0b309e20b042ea898f0a4a39144dd80bf14d502065d18b9d01660b040548e350a4a0ab45078e4501022b32052c17d00462e5c0be8023175a05f401180a51752039456680f5163a37945d585d509a223c423540f58a1e29ac722844f0a4a32bc6958ba281cb249449482ad0dea060c1448595051609ac0f8836d05d20bb419f87270e06039447e8a6a81cb39140028125018e03042858106817f00e475740a582fa008c0528b9d159a0ab405f886f174502fe5ce8595163a02cc054ce351d5e00dc50740a5814a05f40118b9d174602bc71a842d141d02960be8023175205f401180a5174e36b45ce40a582fa008c0528b9d015200fc53540a980723abc15780a90ee2283a054c42104820262052cb1d10ba379404ccbab0d5a2eba040c77114d501ee7588acc8093002c58e4025804a0204077807b00922d0c3ef404983260122040c07b0092064c3ef807b013101fe6368a5480f70094024807f010201ec0778489013e07546af81f1014a15cc164856b073a0f8405480da814b027c05288af06f22be46b384a71939029644982411e221d5c3f2408181de01ec04f800908b6003c0c98a031486)))) (q (q (q (ReplayFast.packedGroup 6 0x2d41f28c55017e011423d85b3081205ac69840bf89820f9402b85a101b1017e02b805f175d015e02f85d5017e169462a80b3022604c40088d31036e32f402b413180be02fc089803b0b4a02cc024411389820f941fb83fb1a5216940598131044e13ec08985830afe358a05fcc55082a02fa08bcd71007502fe05f803b036235c435685b7002216e408b83c11882312c0798bd0836302fc0d8803a817f130462a83e5082a11ec05f85b30812144c63d8496817f045c70b80be84932b341568b9680bf092400f809f00be1ab45c28b7f0e162dcc1ef8138849309243858bfe8493175457c84c10492038c6de83788493007c3eb8b86822713043568112847700945cb4209894a0f6a08fc49f07ca0fa4150863f023d07f66a3843b051907ce2318ba883c7113c5d441d586660cc437441d3894a078a0cccd9d05fe2fbc07f41579b3a02c418285450f4e0a7a037ca8d00de004442f8a5480df01bc30a8a94827f067c14c406f80220b1c2a28cf70451005e008806f152a04fc00b815714e9005e0f98017153206640ea81d283e701bc54a8011048e07f20ccc0110332091c0378252833301bc54a801114de32f40cc890d043e081c4f48a5519b61bc20e9c2490021069e6c8831d05fe38920abc015016208a209fc06f152a00440db8d311d4207340f886ad14ea29bc41c8a9881eb08443b0406f8c7a004407a8a55197e16cc54785b9152e1a3c33e806f14ea1774205406f802216e454b806f0452298c67b82a10b2901be2db801100de2a4c055830b027e00ec54c865d0d8a13740808e7107420d3c453413f951a005c1a08a9881eb16cc2dc8a9701ea29d40e98a8d002e12a47328a9881eb2a3c33e82b10c8501be65f830f027e062a00bc5b9151a00440d38a7d002e34c40f9849f1a25005e0088a8d034e29f40888a9712f216cc07a82a102ae063c0c6820914de07c403781a5036a332c6cd8a750d5a2a3c54a867d0f0633940ed8a63002e0a1c185879a81eb2a3454b80110b662a3c07a8a7510be29543568d79152903d60d38a7d0b660a245478a970476069407a8ee684770b9400881cd0316068c59e8a6e834f0f440d381f30b66078a0f9c0110b6633dc35682a10475069e2528ee680ab015400f8a6b14fa25e420f8e5b03e501561238a7512f2015400880eb14d6069c0148ee480ab091c02a825383fa2a5202ac24714ea00ec54c80550493132453740558c7a091c01d85e10baa0154093424783a616cc5358285004a29bc05a8cf304aa091c54a81d304a616cc535801f01d629f44f482491b7a0acc24f8c8e84ab02d471a89e9049b02d46794247849a29ac01d88af016a16941238a7d19e6205c4f4425384a6135c53542538b66074a128cdcb0a361a420e9c25304a229ac00f80eb03a600a405a85a5152a2edc3f2425384a229ac00f834501d509462dc801103a6379c15080b512e6127c126823b87162a520e9c23b14d6093454a803b14fa2a64547825105ca0c1c54b865f0d8a074a128c24d152a00446ce850d183e1e9c162897914aa12c4747424d802202d41238a351b2108ee11d8a7d016a33cc71a8aba84770a1411d4247850a00ec0a88a6b047700945374151816a00442d98d91058e151c17f829d0ca20d9435b815083fb07f400f8a6b016616e4118c03b15322a5c53a880b14c507f653a801f14d616cc01d801f14d6169454c834f07360a8467b81e3093e361424d41bf860a3642088c1bf1d1a02446f8843904460c542ff40d784860b72052cd9d036e33dc69882c50235014619f80d7196100ee110803b002229aa01dc22114d6029402881b71a6204440fe8243023600ec64641fd814a044453780511a6207c42dc8cf70b6606dc2db809103fa17545478a9714c608bc5098a950e1629d20feca7d151e2a4c45e8a908223014469881f1036e0294059800303fa013c015811106c20c2c0d1823303b229ba0fec0b30f55014602880a50452048411480b314fa38d44f441e392f229f47478a8e80a3029411485b9024202cc2d98003047607f425f8051124208c42198091044606942fa861903c507f611485b3014a04840fe86ad152225e453e8def151d07f6114823b014a0484059857509de08c40488223079606cc0538406824302cc001803b016625cc25d85a50b6e120409040a5878205bc11480b303fa02942ea811712e6082c25d8120833b062c3e880c5833a07a2052c16f045208ec1e089db014216cc2dc85b7080a08c410f8211197e031405985b313b60294277824d09361bec12383a6849b029427780b30b66276c0bb82470d5a087c34683bd036a0bf470c833c848f110402540a58166029424e423b8166166c23884eb0a2e2efa118c22901662a441758a7c845f0a8431e8db5093e07644b98233016602d418981a28443007c372420181ce084469882010251087e4ed8179040d053e6ce814f054d08666ce820713b60862104c18d031e08845c6420793b61dac728892681f703ec5c8420184a236020fec35f1b1507ee2d78ba483eb276c1e68179049e1daa0f7c0b3073107ae07c81010cfe031619980c483c72a5c54a840d151d077e0008cff01f1072e0558780839306cc0c540d59372035416e81d11ca5071e17b85ba83830ccc19b818c832f0ca456f4195850a01ea09ec039027a07bc123829c82c306dc0b082b5031a) (ReplayFast.packedGroup 6 0x63407687ff03e206940168c451016311a016c02d12d228e43bd8a3c83132dac5d3818f0ffe07c40168a0e82d30f440578021000205a40c48b6b174e06bc2da8ba90b622e9430d83c10e22283c0038133085626643198441103d06be01081ad8b2a2eb20c4c0af0b6e06ac05185b90287050c010416980422e4409ac5b90b2a2f5203dc08702fa011403d8087172d01ee0b480b3015e0084043800b14d609245c8813500f505a6059834b015e021c124828a824b2dec00f8ba2816702cc0408ba281b3165401040b38b7200cc0438bf3004230cc2ca82a119ee1952055c007004102060078020805b10ac63740218156020405980d9005a008404080b301562e8a06cc0ab004202040598ba301b23bfc05587e281b33b3c055c0ef0042020405580b3010e370c5f48393173a007c04c8a0916f100860b48021010202cc76780d91795008604080b3004204942db81690df230d4767834f19b6096a0b4cdc30041049600080b300661e442db80ab0b720f040768161077a06d465e82fd038a1b7c0d181251c2105864ed818881db00040c7818d04f206d40c44021810e03b45f48081010e02cc01080ed81da03bc04080b3006616cc00080d902c21e440518c2b173230b20b0c0ef010202cc5e540ed81da020405981ad006503b60768080827f185460c40ed816600cc1e080010f22304451480e91b55036604080b31b0e00ca051c00102c1020605180ed010202de6c38b268103020459f80ef0fc6028c00f8b1d0b662d2c4828909000216dc3c886f9169a02d620f8cd1081e35d472d8449089612bc2558dd08147020459f80ed010e03bc58887e3055a3c040228b1c8103021c04080a3016a05a40ea8044816b020459380b7016a021c6c385c5008a2c3205bc0b5010204fc0438b3b165a361c05b40b58146015c2448081027e021c0c8801f02d202d43a58b2d0b262d9205ac0a3003e021c040819102d200046468057016a0d2c2e28ab3190a2c5a05ac0a3003e021c040819102d2015c244875502722c3c1d98b328147021c05a813f169a020459380a301b206bc5a940a3969239b45aa4081827e2d34040801f163a16cc5a585b7169e00046e18b4900ae2d442dc816116a6006c4c640819622021c0408b1d00522cdc77f8ab88103021c0008191006616dc0408c8d014504fe09f8b1d03ce0f1c07341e7810e04fc58e81e703f705f402241e7964e021c09f8b1d03ce361c07641e7806605060a08022827f021c0c881e702d204fc014801f0146027c5a78b551c862c9a0f3c087166e04fc014801f01460f5c55c41d5810e00620bdc619081905a658d8025164504fe000813f0f22007c04385b71636361c58c413f827e2c74013848900ae1fa47678b1109b22d4209fc0870b6a008a09dce551a6206dc1bd40ed810e2cda06cc5b9163901360268228816f011459040b5805202da058ccf7036e07540b440878162021c05a80ef126e370c05ac0b51da1021e05a808701622c7205ac087001e036405a8ba281b3003c0438dc3019102b62d88bac810f021c05a80010066276c6ce884f01fe0d6417f824f056e0a640c281e6810f02b46e18086815b036405a8033010e03bc05880ad058e33dc49e8db0815b021c07780b1167e03642dc808701de306c04384e301b202d407785b3015a12346a384910a4a03b4149813b09520b3a09dcaeb15d22b943988b3881db03b405a80d90066063c0c681f103b60cfc09f40ed81da11fc04340ed9166036405a80330b7216cc6ce8d9b010e02b45ea8ad709c6363c2468bd3093e347206cc1fb01da021c05a853501b103b60fd8087019303bc5ce408783f602d45d180b5050a00cc6ce85b9010e1cfc064818b031a0a440d1817b04b2002c03740c9806606dc4214087816a08bc058808700660b1c67b866e810f16cc043825301da069406480b50b6602c461587850c9503b605a80331b3a02c40c5818d0522068c0bd82590275032605a80ed0191094e05a803319ee34c40db82568193094c2914087816a00cc2d98087019209740d281b704a9097605a80330316063412bc1f105221e5c0d1425581da274c129cce513b103b605880b501da33940038b56819302d40198d9d01620fa41f280c9181a02c405a866e845f02d45e541fb850a009476f41c79b862e7203bc1bd173a122403b8ba901de14d47228c6d14d506f60de81fb004d06f60de81c701c906f62ff849f175e06f47328ba2837b2ebc5d4809d16d617fc24f843900ae320c5d581bd159a2e4434c8a6b06de31b20e3c1fb013a2dac21c8c8300ae2eac2df8b910b262e5c18c8a6b00162c7446e81c683f7015c5d5809d16d610e46418acd056617fc24f85b5175a36d40fd409d813a044205ece7d017a2c4a0cacbab07822dac5cb82af006e065409a8a6b1a820122113cbf5143a2fa43418e66837700144b489cb0f3e26d20d8c60d1406399c59f416b8b663a3c51c41319b6a2e92035c06b0be20cb40c7411385e636a206ccdc11745030e63683d3141d00665dd801900ae2fec00f8b970baa16cc69881b719ee2fd42dc81f1045e2ff200cc5d500ae007c2448b9715c226b45fd85b317ea001c59b8ecf0b72000c4b9812117fa00d424f8db5143a0a84099818d0186069400c8ce4817f10540dd405789820f9c20a8d2d00ad017e4d084fa80af169402f80570982)) (q (ReplayFast.packedGroup 6 0x7602480210b6601a4001814300e2039c02f8037003a07c4050800500aa2a42050c9c9138e25a446389ca811b0bf418580fe803b014c00e8003006e017c0248e5f031e130c01080690fa2062c0a181e90336031a00ec0710039017e00180370042050c0298049036e062c050808c803b012401080690006050c073803701c233dc0c7816f031a08342dc81b5009a032c010804913b603fc185800300a608e41d786d5003a077c02f40e18006012401080e1036a03d672f832903c2068a070c2a1009200842d98069000600dc02982dd0776083472a80f505ca038207ac053028603d4024810d83d6013207ac1670622160c0d640e780a601241088217150503861448226819706ec09340c784d60132060c5b90041028602980490042055c03d814319ee395406b408d8486046a034c2db05fe0d6460f405380f6050c02488090092023405080c1004233bc4ed80ff045e16dc2dc824f0616042c087833b031e05bc108806902a6014c357804b02461b540af406980920234010818f042207c42db8cef00d2031c6e18c2f146e30b44638c2a818f01a4024802101420234117810b0b6e33bc0dd8a95151a074c53e40c18786043411740a18042012465f808d009200844048cf702390236001806900e2008402489db05960b4407f824f058a0b5c01c808d01420304150804900420a24172828b03460cfc06540c19cea254c20940a18042093c02489db02f238440f483a9030a068a034c04910be01a2046c049004216cc4ed808c80d3012400180210b66050c4ed806901420236108890d0b6e2a0c0468e5f043e073a050c049004216cc0a1807113b6175423880c1097e2484077804b88820284202804a8183031c093844f026e28f440b8c4c80e316dc0104069804216dc02485d5004216cc4ed80690c6a08440388d31036101a604680210baa050c2dc82310182031c2278137147a01a45a740c7881e03a46a48a42818301244048205011a00840a184bf01de052408e84831a71023602480210422243407a8e5f03e901c6100802080d3002c01d8817153101260738020808f04f41de83c9057a098c1978db90ca100860238ba700422e8c03d8e9d141d011e02386ad00422e8c5d780030072355c01380ec808f00845d18bab00f6283c04681c680430a7402b8021141e09340ca4021808e01a46f382bf000600e45358d71009231fc0104069853a015c5d58b6b008e24a42ea8acd02660acc65a8baf1a5a14e420d842508260304063812d02560384285834900e205b2023c047028629aa023c29d00ae2eac5cb8d710092011c5d385d50b56082c5d783b316d5011e14e84270822103c2928069195e011c0998acc853b2e7403d829b84ca283a061c08114d5000600080c280bf000402f4299800213e20cbc001032d07ae00081ea852b00044ae41bf800206fa09ec001027905560008154834f00040d341f9800207e203fc00100fd04160008104823b000408e429380022842102c00104090a4600082de803b000400e428f80023a7a131c00104c50a1e00086fa84ff0004152427d8002268a13bc0011cd109ce0008b4284df0004784426d800209da135c0011c5109960008e3484c30004376425f800223b212ec00110a1096e000877c802b000400a4257800225ca12ac0011a35094e0008516847f00046be422f80022e7a114c00106e9084e0008d0483db000411f41e780020da20f2c0011bfd078e00082ea822b000408a41d78002332207ec00101f907560008498835f000424d41ad8002127207cc00101f10406000810081b7000406d419d80020a7a0b7c001192105a6000829c82870004683413b941e10ac5d340a582ae0292077c16f002103b60f18a6a81b33afc04940c99576283a059cca5004902c60eb80248093003402440ad844222ba055c0570ad901be123806e81530a14012408b80023aca044c0010115021e000856b0ae6241c019808918da0042040c00118d9000e000800280f70004679402d811a2eaa010c00103ca122a000c001010e00840778dc3182500860168081000203bc5ce889d000201ec244802109c61e0c2ca8c290bd6203416740a380662daa043c021010216cc05480871b7a127c04085b3000200842f580ac810f16cc04080c9000101ee0438773000100b66e180018042003c059807b010e00045cb8b73005a2eec0518767015626b4057cc811a61028e04380210ba2021c2dc8bfd19ee0a840578ae1005a16cc5fa802101be00645f4800b14ea21140588bfb197a1ab409d402d810e008405185d0800302bc0108001159a2b1c6c38ad70b722bdc405859501da2be2000c02d01b22dac00087910227361c5c840d9805a03646c3821281b3084c0008791004216e45ea82f31b522f4c14686ad10e900b605780d909fe361c01640d9805a361c5b5402d804200b40b48113174e2e7402b8bab056206b45b585b100ae2eac1588001174a03645d685b51752321419f83c1141e24ec0f64113815e00842db81ab014616e40898c1b1016050c60e80ed854203b2089c5b90042015c0ce8c450226310a0cec5b900ae16cc2db80a3015e021c0ce81f102860a84158818d18920a3c61d4169805a00845c88bc300ae2f4c2dc875f1b5100b60108169054200b45c88b6f031333dc401402d815e00840c485b70356028c2dc85b3031e) (ReplayFast.packedGroup 6 0xbe0178265012900be017809f17390256076809f005e02545ce40ed96f2025604a812d01d503060178b6a812b00bc04f80950d5a2eac07a81ad03aa149424f80c101be027c208841d082e1a5c01f8489124a24a45c88bad141e164c11d831908260f6401d844f089a03b423e85af174a19f41f6839681eb0304017809f09d603d404a86ad141e027c0178bab023a03e418c8b96823b137404f802f175600fc01d811d035e14945c88bad0b2608ec71e8e45175216bc5d285511a9e114456682e509ea266208ec433013e00bc5d5858f023a17d4315862f0b7504760f8821d02b2327c05640f584be05541d384ef0183027c06040958d5a0252060c02f01ea03045cb4095812a00bc04f88dd018102560178055813e049c5d5403581ea02b2017c5b90046075c00885b30b6e04bc1e28035005e069411f819f02ea1c1c14082a10592307c2fa84150b2e2c4c24f83db03022de201ac28304f602542fa81e7198d00be01181d7002204bc1258a5d00aa068c1e483c50b6e16cc3968035026600bc0428d110cc615e422c8477087e14942d386ad0bea0a4c0f8811d054204d4674818316f104d60c18a0a82671464200859d08ea1612097c02303ae09b412e827d04c2307c07f82bb0b2e0a1a094c02516dd049e5cb80f9807e164c5c8407d8316394c0c68147034604ac03e8196817700ac14280570006049c0c5818d1ca6095c0a380bb034601f407c41278056046e0db81b3036a175412b8ec7033e1eec0ad80f8821f2e3413440b7835e075429e84fa805703d4093810f023602dc142802b14521f4c068c0570b72175403c8256809f1324521402b816e020409480f5021e06dc00185b319ee34c42dc804f005e00ac0e0825504a603442ea84010546075208dc11b025e049c07a80b7142616e4520412f825e043c07a81b701220204099803b086904ce00580b6825f020409480b6821f049c08780f5002204b60408a0a824f0994093412b8496096407f412781ea043c2db80cf1b0e046a03cc1b7000633dc18988c300f1033e0678b78823700fc07a810f16de02dc08d82a10311046e01f80f5026a02da087c0f5050a07ea086c081148503d607a80fd141e042c14d8b9c8217015c2ea825717562b3424f888881fb020406c40f5801e02de07e8653050a03d458e8023007e02da07ac03f01ea2c9a07ec03f164e22c458e80f5803e2c4404f810916a903be0c58761034a05ea073c5b3036e175443e40e196d600a45bc40db972e007c6c380cb807e2e42062c01500ae16dc06280c7807e2f0c0548b9c818b16dc06280a9009238cc1238ba70d5a2ebc1a88a80818b00fc5c882650086285a060c04901b102b601f80a184762eea047c03f16dd01fe01f8bce80ab16240b24049807e2dac5c883191cfe283a01fc01b00d2027c01f807f009200a405083b315f1012603f805500922b8a02ac069007e01542a6801a80ab006c034809f00aa3064628807b102e28fa02ac0ad098a00fc00d80c105e2099402a8e21011e325a02ac055085a280a060c5db1a1a15dc262803f003601a404f85410ab237ec06d40ad9a1a131403f80550036022400489b500f6042c122855903950286014805715e9022655c8029167d01fe034803f00970ab4780801a807f006c034807f007e2fd40d4804b15c22edc0448bfa809700fc00d8029009501fe03f803f807e006a046c07b1451022602b804b80962fa203fc01b00d2027c5ff85af17f214e47228071828629d2034c01b003e050c075403f828600fa02fc24714e90156007801a8097012c132827280a70204056404b8fbe006a024c01b04ca27d4006807e8087020401fc00d048d00de00d81430fc9008617f819c8037008402489db003632f40608043007e05e401b80c5031500de0a180710042006c02480c1008600fc65e816113b60f0401b85b300a608340f0804d011a068c0c280550ca23b1c07e80f90b060e9c2bd822d0095010e0248021003632f40a1805313b601ec0db8e550316000c08d81e1011a068a01fc0370092008400d8cbd0b66014c4ed8043041a03fc127803f011a068c0c2815300ab387471180fc808700fc010804913b6006c65e818f05a603fc1278053011a07a41d081ea807f050c02640378092008400d8cbd0286014c1088791039a2a0c103821f1a621adc5c684690742043200ec1d511b206ba00dc0490042050c00d821901ce1e4200dc05f003a006c01b803f109a017c00e80710a72104c227884a807f017c01b801b00e2010c01f817e8087012402a80211caa14cc021803700e2391411b4055809200840348cf70ffe0152034c0210092276c001806901fe2e3407a406980a600841de82dd05fe0d640ce4055808600dc00e8071011208da021c0370a6620d4029807100be3a0c4a84037803600842d98071003a014c2dc8a9500de01a401b8aa314ae29dc54d8aa50cfa0ac46d486590cb900de03780370952010c1d582b114f500de52f8a591cda090420f8a7c803700740388049004216cc02983c101de16e401b805501122a5405080c7154625ec54e801b1535031e6e185350d02324c2f740a193d618544f34089889e00140448d6912d1022601f89d480ab01a402a8dc3109501a654a8a9f155e29e4553898b14b5015602a8005025d01564eb89bd130a36644ef4037804201244ed827d0111))) (q (q (ReplayFast.packedGroup 6 0x2dba001c0010322005c00f803f01522dbc0018bcd0352003c063801d04ca285a007c017000202a400f803f16de015c2ea8bd3176e2b5a001c2e5002e0004054803f00060c24593800f0001000e00b8001015200fc2d78bd1032203ec0018bd5005e14a419f84dd196239f40b9402f802e0004054803f17a2064407d800317aa00647178528803b00040218016803300fc44d8bd68003000400c80170a1a32c4001803f05fe0df41b2401987060a8400080170b7200640d38087018a06ac3028017000600fc0a882bd025616e452e8e7d0039006600b80030179000600c80170002283c18c877f01b100060008b6b007e2e440018501175d000600b80191c3623745668003175e00fc5c883510002024a00cc017003216bc5d48bad007e2e440018baf080629ac0178081141d00be00b802f122e031a017cbad007e2e4400b8003175e00642d78ba9080629ac0178e1b00da095c6668271133212ec09180071a5e2c72017cb6b002e00642d78ba900062ebc01f8b9106a20a3c66c8a0f063229aa00ccbad174a00645b5803f1722005c0018baf051e283c18c82470d322ea40628bab00a20faa00ccbad174a000c01f8b91002e00545d580ef00a2320200bc003007e005c0568019003e00bc5d74019802e02b400c8003007e00c45c88b6f178601d403e85b117a901f601f8767191501d6015803f179a06a40c082a1055e0ab45e98ad7098a23247108651133e045410940318062005c056800300ea019c03c8baf069a20dc64482491756361468640798212314c05880e280eb00c400b800300ea2dac0848b8680eb005c056800300ea01e4454872101c501e605688a9175d01d600b80ad000601ac03a8baf010229ac50385b5175101d60018109001a043454c40318b6200c2035ca0f00ab042452140318062005c056800300aa019e5b58b8714c22e1202ac003002e02b40338055175d019e00b80ad0006064c5218a61148100c600b80030b5e00c2031c0eb0ee206aa018c03f01021d9c0ee810303e629aa00bc0450032000c01f801717ae2f0c5dd839b05423a344db40178062018c50e8223010234c4467801680c700c40018bff0032205c5f44031800600fc0a2401980ae00640be8031015a018c01487db1e02018e001803f175e2e440de80559152283a018c1fb003300640a0801900aa000c01880bb002e018c00284c913a1018e01f8eee80ab00642dc8bfd11a2000c5ff803f0bca2eea018c019000600c40158b731d760342018c01900ae0f4403185b7019d0066001803f015a00645d78b6b005f13245c84019815a015c001801f00522e1c04787db106d000e0018019008a00bc047810316d500be01780030032011402b80548033000c01785d5003216e42da807480331ad400c806b07920974033802f00061ad400c806b0792097414283d1007e00c2035c02f00060a141e8803f00d601e4018cb6f00622daa03cc06b00cd01d603381aa80d700bc02b85d500061ad400c83290542022c19f8ab50b6600440d180810466165c0d7849f03ba01ac01f8bd280d700fc10781dd191e2b5a033c09f005e175402b8697007e2eac07d8acd037a2ec4507403582622eb200cc02f00ae1754001801905c603fc658850d05ca019c26e867704ce00d42db85b3002215140d081ab010201ac03a859b0afe0554042849f012e175402b808300f20acc107803f176220aa03ccaef1a9e2bda03ac06b0a22095a035c59d0b81019e01780570b2e06b201ac02f0baa015c00182e30a1a32c400c80ff0ef2094414c85ab03de167421786310bea09e42cb83a3035a03dc01a83f50bbd00d62dd8075022d00661dd83bd03ae0d0c75482e30531000e0178257096e006403380030232338401a4067805e070c00c403582ee096a001c035005e000c00c810503ca095c25b85bb00d6097c217862b07c6019c23a835b184e0672035c02f000600d42dd8019020a079412b849304b60c3c03380ff031610bc2ad806b03da09d42c08616806b00bc0a58019805e000c00f8b97013a042c5074003805e00fc060800300560062001c02f007e0484001811b00f900be0178035018200bc01a885f012a007c03c86ad159a108431b8baa80f300bc01a801f00f200545d5407980f200bc01a885f012a007c56684b11332283c74682a11d2101e601a802f10be007c08c81d7159a00bc01a811903ae007c04a8de7054220bc65c8baa806b00bc01a80d301aa16e40db8cf70d5a0244031807901e21e2c46180b680f300bc01a80d50d5a018c0db809119ee39542dc828705ba01e429d853d06660bd40ea4063836e02440018cf71caa039c03180d681ab036c01740d3806a0254017801f0b66219c47f82a10d5a2eac06983d5035d034e00f85251221018e0db807c806b00bc00f803f006a16dc06a4035806a1ab401780db0b66018c053cbfd17ea2fec113868310463392031c02f0d5a036c0318095005e16cc01f8d87142e10843ce40638056088c7468e170392397c01d80a70d661ad416e8471124210cc03180d3035e14940b140db803e036a06ac113015900d63568095005e16e42d880350446024472f81d101aa0a042fa8433015a00ac23887ee806b03b42108225006903b600f8a0e812b025401780c107fe00fc5e140c183ae053a04ac107005f00bc04a803f0252040c09c40958182) (ReplayFast.packedGroup 6 0x244da81fd1a7e0222017cae30036026400f8b7914120004608801b013214cc571883518322fa40188047005e0232018c191001a29f403d8817019100b600a802c804b00040198455036e008c0ab8e550cae04ac0cc81a2802f0004012801702862f2a00bc143002d00be0748410805700ac5ff8ac5143900ae22d8039195a00da00bc02b004a064405080fb1126005a015c0250ae1008e0008033058a33da010c001174601dc6c4401d84de088200cca371cda290a00bc01d0032005c5e180fb102e000c50b401d80322e4200bc0191b86005a00cc0191b86000401980151b3a2b645ef8549108e0b145f08cf719de06340c7822917b2069402c8d9f19c90066000803300322b6442382c5165233dc3e3401995ae000401980870a92211c1628cf719de269c00e801910622c9200cc4a5003100764188b2e803317ac4c48e8f1655005e0008ad900522e4a007c001004d000e006808114dd00060008003001e088400b803f003229bc0188a988033003400740018006003c0008ed2801f003c01f8b9100022e9c00b80190b8a2e5a00cc00f007e2e440008ba70552005e00e800f000603ac00f8acd002e2e740008ba7003214245d54019801e000c075801f1bea006200bc00301d6005c010801f1bce0a8412b849f0046003c001801f0125008e00780571756000c3bf80348043003c00180eb003e29ac0308d70802f000c00b80ea803b000c0758e1b002f00646c380168033007c00c4003807e008400f802b16de000400e803f0042007c101802b00062f0c02b802917a6339c56b40038056007401f8a170046000c2d787088057008400e800f005e027c015806a80630edc012402f8042007c00e8a0b0057008401287150047008400f800116fe000403f8023003a000451d40238042027c0008c4711520092010c00f00022e9c01180170042003c0244021801e00045d38021004700ac011801880570d2c00c4023801e00740ed81ff141d008600780211bce02b2010c01d0042003c15085d504ae283c24f8c8f159900860078001174e003c00e803f00422e3c6b98a0c8043005c0078187141d007670b800f01f9006600780ca802f02b4007c5b70007000c2d98001007e005c5e880fb17221a5c00f8b6f001e2f5401d80ad003a0b94294800d09ba29bc0d680810a4a080c73c8018803b003c00b803f172203ec34b8bd5007602b45e886c50d3a307a00bc003002e2ea400f80251702027c626834d191621fa00bc001002e00f400e801f004a00ac031800d02e207e200ec01700022e9c2f180c2802f005c0008ba7141e07fc2138ddd03b1005e00f8001007e0852007c5b10007000400180ab001d00460ed833f04ed003e000800300ae00fc0078bbb0ede2f3c5e88bcd17a600445c885b900462f5433e840d0b8e06941f4818b0ed20f8a008c03f003e00a45b787d715ad003e000800300ae003c5fb8c4300222e9c00f854d16fd0046000800f002e2fda007c00300ae00445fc8c39189200740c885b9005e008c6258c4d0cfa003c41b401d9752007c0148b810dd62bca008c011015a361c0018057002202b400e80210ea22eac04f8c508043000c1e880e103550076056805707a220dc3ed83b701c10046001801117ea005e2dc8d870045004630d80450d46179a001c01d0062005c0018bf517f200045fb861b0102017c11e8e750c01000e0018011000238cc62040118086005c018801d00a2017c008885f1b3a336419f8cb1183e008415f830501fe095404d804c80a3020400b40038086005c018801d1826000c040805e800716e460d8c1700023054032823d00222c040018c1c802f00c400e8001002e2fdc5f48a1d17f21ecc5fa4017808600c40008051182e30e46208a3d085609fc72d8b81002e272a028c031000201446098c15125e28a2028c265000238cc51d4043803a00c40128001015a031c5d28ba9174e186c02180511c2e03f2028c001004a2e9c5d485e300bd00c600e803f0062017c4468031007e2f3400e8bbb002200fc2dc8bd51786005442f8bd315ae19f45164031807e00c40408a16806300fc00e8bbb00022f3c0c38bc2803b000401f801d179e078c5e1401d800200740408031182a099451d403180620074040819100ce01440178a3d088a3132033c71514710146142802b0b72008c040819101be24bc46d8a2911be02d46f789f512d203c40db878c806300740158001007e00c45d28ba9174e2e745c8861b1c2e010e507813b03fe17a2018c02b0002007c01886970272027c0718b8100c62dfc4978a0a8063007c00e8031007601e4033403b850a00fc03e8bd4806300ac142803f09e20b0471085530ece0a34172810102ba150200ec01d044200bc01d8001007e0334502803a805f000401f8bd118822ea42dc80f31895007601f801d17a23134549834d005e004400280af139500be0598ba8803b000401f801d17ae1dbc5e68a6f111a00fc5378001179e16e45ea86c5160201cc2fe401d803a0d340008837140e0a8453e8a8f152231ac1db81db1bde29ac07581f11b6e25e200ec001188e178c54c40179b3a000401f81b719ee055c14b82c504a9003e08f8640800736740eb81e5021d000600b8003183e0cfc28682a1000202a400f803f16de003c5e685af0b623bec017400f802e000c28682a1000202a400f803f192a)) (q (ReplayFast.packedGroup 5 0x2fcc50e8be91b321d243898ae1001a2fea007c00f0002006c0028715146d003e005800500123a745148d99083e27d41048a3f18fa0a52006c49f0529002e0058001000a0d9a005cd7300350016000800f001a006c0408a8d000a002c4e28b4902ae117a007c00f001a00a400985b9002a217c00e8af115de2bdc57a8e8d005e19f415086b915c5004e0118029001e007400d801315e22bbc570802f15c63a3c26486270d5a2be2009c0230026003c00d8d87001a00745fb8853005e16e405340238052003c01a800d0046024474681b7058a260a011c9c900462bc2014c00f001a007401485b9002a00dc0188c37139231146218cf70cfa12a415086448063005400685b9003a0244746802f036e0a8401889c7139e27342538db4806f003c00980371d1a00bc1508031094e3a4201bc01301020172014c029006b003c00d8d87001a2fdc45689ac8053003c00e802b17ee00a4017c081022100a65f486a90e9d003e6e18029001e00ba018c00d136a0014040806e805f366409f4029801e006c6e1802f006200a429a8681093e0a42018cdad17d100be6e1800d0b7200bc4238dad1982306c2718b3e805f003c11a402985f22b8a007c00d003a006c014800f010200bc52a85e310d900be06e8b7510b61a9429084310811003e0148015001a0074007802b17ea2fe4570897d034a06dc3658dea8057361c00d40299b86005400d8d871b322fa2006c001003e2e8c0e38001003e2e8c39a800d1755007600f85b30041006e0008009179615c4000800907a21fcc000800900362f3c20f801f17222f2c6cc8ad712fa06dc0dc879c803700040048bcb1e1a00040048bcb0036129c3568ad717ae214c2998ce9142d006e0008009179639943568bd6802f0004051400d80122e4400a8dd28013002401480690036003400b809f003a2ffc7248b1e8053006c0048029006e01a401587d702863adc00d402b801e006c034800d002e027c5ff8bf91d0601c200ec0690096002400d8029006d005e004800d003600740a18384801b000400d800d02862a32004c07b001200bc01a801b002e287400e8a43006200d400d80170056287201ac001003600d404f8cdb19d100d600b801b003e03ac5b9802b803a00aa017c001146e0024000801b0322049404f88171869005e000801b0322005c092894f129628dc04f8c350842399c5398ce91dfe0f6c283856908ce14ac39587410e761ccc25982af192a01041f94017802e006c299800d19d2050c4f44017803601a404f8a4308420f6c77f8f01073e0de424f8e4b15f1002600d8017001200ba00bc01b0132005c0184009800202e46088099069e) (q (ReplayFast.packedGroup 4 0x8ea007c001001a0014019800900160d2c5c8400d800200140198003000e00240058b911a8a005a005c005001600240818b6e8017002c001805a8017000400480050066000c0038bcb01f62b142b840038006002c08480528007002c00480028017000400280330041001e00080050066283c0048a171416027c02a4005800200140038a37001628fc29a8dc3193628a2005c005000e003450e801b009e0034356800a801b00040038005003e283c0068a29001e0062006c001000e001400f8a0f0b72290451b800d13ea211c0438a030ff228fa006c001000a007c0038a0f002225a451b84a702d5001e00080050056001c006801317e6108400889c51cb60e52009c22b000d003600080070056006c00f8ba3005a08ea003c001003e001c0728b9c800f00ac0068005002600444da8007108e24f2003c00118222b8c0038b3f037e04fa009c001001e006c66d8dc31a3e30d464981db1a5a02fc6164011804a0292007c001002a16e46ce801b000a217c0eb81e5004e2e3407f818b03e2086c0e286df002100360068be9084200046d58bf2801b0004015814c801700040058c2d000a28ec0068dc301d10036000800b185a00346e18c14801b00040058c2d0412310c1ed8001185a0014004849f094e0a54578400b80020014004800b001e) (ReplayFast.packedGroup 0 0x400580050066003419f80170006001c0048b9103ee060c150800f02d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30482 : (runProg 6 (evenMask 217) (s30482,get4 s30482 0) p30482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h35 h37 h50 h51 h53 h57 h66 h77 h99 h101 h115 h126
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s30482 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5124,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z6920,Z1107,Z1107⟩,⟨(R Z1865 u99 99),Z7712,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨⟨(R Z348 u67 67),Z5524,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1245 96),Z7131,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2073 112),Z3061⟩,⟨⟨(R Z564 u67 67),Z6238,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1398,Z7278,Z1398,Z1398⟩,(R u48 Z2247 48),Z3433⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6754,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1557 96),(R (R Z7535 u35 35) u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2433 112),Z4769⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z5167,(R (R Z167 u2 2) u132 132),(R (R Z167 u2 2) u132 132)⟩,⟨Z1139,Z6986,Z1139,Z1139⟩,⟨(R u37 Z1931 37),Z7749,(R u37 Z1931 37),(R u37 Z1931 37)⟩,Z2853⟩,⟨⟨Z400,Z5743,Z400,Z400⟩,⟨Z1307,Z7155,Z1307,Z1307⟩,Z2138,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨(R u13 Z621 13),Z6402,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1425 32),Z7327,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2286 112),Z3566⟩,⟨⟨(R u115 Z980 115),Z6822,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1601 96),Z7594,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2477 112),Z4860⟩⟩,⟨⟨⟨Z262,Z5236,Z262,Z262⟩,⟨Z1172,(R (R Z7007 u35 35) u99 99),Z1172,Z1172⟩,⟨(R Z1973 u101 101),(R (R Z7787 u35 35) u99 99),(R Z1973 u101 101),(R Z1973 u101 101)⟩,(R (R (R (R Z2967 u50 50) u57 57) u62 62) u186 186)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5978,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1339,Z7185,Z1339,Z1339⟩,Z2170,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z716,Z6517,Z716,Z716⟩,⟨(R u13 Z1472 13),Z7355,(R u13 Z1472 13),(R u13 Z1472 13)⟩,(R (R Z2345 u77 77) u101 101),Z3759⟩,⟨⟨Z1027,Z6846,Z1027,Z1027⟩,⟨(R u96 Z1646 96),Z7640,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2646,Z5015⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5272,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1196,Z7057,Z1196,Z1196⟩,⟨(R Z2028 u99 99),Z7826,(R Z2028 u99 99),(R Z2028 u99 99)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨(R u3 Z517 3),Z6090,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1358,(R (R Z7239 u35 35) u99 99),Z1358,Z1358⟩,Z2201,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z771 u77 77),Z6713,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1513 u77 77),Z7383,(R Z1513 u77 77),(R Z1513 u77 77)⟩,(R u126 (R u112 Z2388 112) 126),Z3863⟩,⟨⟨Z1071,Z6877,Z1071,Z1071⟩,⟨(R (R Z1760 u66 66) u97 97),Z7671,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2734,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5133,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1122,Z6929,Z1122,Z1122⟩,⟨(R Z1869 u99 99),Z7717,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u115 Z2820 115)⟩,⟨⟨Z353,Z5563,Z353,Z353⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z7135,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2083,Z3080⟩,⟨⟨Z591,(R (R Z6259 u35 35) u99 99),Z591,Z591⟩,⟨Z1402,Z7284,Z1402,Z1402⟩,(R u48 Z2254 48),Z3439⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6767,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u126 (R u96 Z1561 96) 126),Z7547,(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,(R u112 Z2437 112),Z4779⟩⟩,⟨⟨⟨Z187,Z5183,Z187,Z187⟩,⟨Z1143,(R (R Z6992 u35 35) u99 99),Z1143,Z1143⟩,⟨Z1936,Z7763,Z1936,Z1936⟩,Z2867⟩,⟨⟨Z405,Z5856,Z405,Z405⟩,⟨Z1312,Z7162,Z1312,Z1312⟩,Z2146,Z3147⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141),(R (R Z6415 u35 35) u99 99),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141)⟩,⟨(R u96 Z1440 96),Z7336,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u13 Z2302 13),Z3617⟩,⟨⟨Z993,Z6828,Z993,Z993⟩,⟨(R u96 Z1605 96),(R (R Z7601 u35 35) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2483 112),Z4906⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5253,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1178,Z7018,Z1178,Z1178⟩,⟨(R u37 Z1980 37),(R (R Z7791 u35 35) u99 99),(R u37 Z1980 37),(R u37 Z1980 37)⟩,(R u126 Z2984 126)⟩,⟨⟨Z489,(R (R Z5994 u35 35) u99 99),Z489,Z489⟩,⟨Z1343,Z7214,Z1343,Z1343⟩,Z2177,Z3234⟩,⟨⟨(R Z721 u77 77),(R (R Z6535 u35 35) u99 99),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u13 Z1482 13),(R (R Z7363 u35 35) u99 99),(R u13 Z1482 13),(R u13 Z1482 13)⟩,(R u48 Z2350 48),Z3763⟩,⟨⟨Z1031,(R (R Z6851 u35 35) u99 99),Z1031,Z1031⟩,⟨(R u96 Z1652 96),Z7651,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5060⟩⟩,⟨⟨⟨(R u3 Z307 3),Z5289,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u32 Z1210 32),(R (R Z7086 u35 35) u99 99),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z7847,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3032⟩,⟨⟨(R u3 Z529 3),Z6122,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1364,Z7254,Z1364,Z1364⟩,Z2218,Z3335⟩,⟨⟨Z775,(R (R Z6722 u35 35) u99 99),Z775,Z775⟩,⟨(R Z1518 u77 77),Z7397,(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u48 Z2403 48),Z3881⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R (R Z6892 u35 35) u99 99),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1818,(R (R Z7688 u35 35) u99 99),Z1818,Z1818⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5091⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z5142,(R (R u3 Z113 3) u35 35),(R (R u3 Z113 3) u35 35)⟩,⟨Z1128,Z6964,Z1128,Z1128⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R Z7734 u35 35) u99 99),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R u115 Z2831 115)⟩,⟨⟨Z379,Z5635,Z379,Z379⟩,⟨Z1283,(R (R Z7140 u35 35) u99 99),Z1283,Z1283⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z3101 u128 128)⟩,⟨⟨Z599,Z6290,Z599,Z599⟩,⟨Z1408,(R (R Z7311 u35 35) u99 99),Z1408,Z1408⟩,(R u112 Z2269 112),Z3456⟩,⟨⟨Z936,Z6773,Z936,Z936⟩,⟨(R u32 Z1576 32),(R (R Z7569 u35 35) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2461 48),Z4804⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5203,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1147,Z6997,Z1147,Z1147⟩,⟨Z1963,(R (R Z7779 u35 35) u99 99),Z1963,Z1963⟩,Z2882⟩,⟨⟨(R u65 Z446 65),Z5943,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1317,Z7172,Z1317,Z1317⟩,Z2156,(R u126 Z3191 126)⟩,⟨⟨Z671,(R (R Z6457 u35 35) u99 99),Z671,Z671⟩,⟨(R u96 Z1450 96),Z7341,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u13 Z2308 13),Z3652⟩,⟨⟨Z1015,Z6834,Z1015,Z1015⟩,⟨Z1624,Z7612,Z1624,Z1624⟩,(R u115 (R u113 Z2603 113) 115),Z4916⟩⟩,⟨⟨⟨Z281,Z5261,Z281,Z281⟩,⟨Z1186,Z7035,Z1186,Z1186⟩,⟨Z1997,(R (R Z7795 u35 35) u99 99),Z1997,Z1997⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z501,Z6026,Z501,Z501⟩,⟨Z1350,Z7223,Z1350,Z1350⟩,Z2182,Z3251⟩,⟨⟨(R u13 Z737 13),(R (R Z6578 u35 35) u99 99),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u13 Z1486 13),(R (R Z7367 u35 35) u99 99),(R u13 Z1486 13),(R u13 Z1486 13)⟩,(R u48 Z2363 48),Z3829⟩,⟨⟨Z1040,(R (R Z6855 u35 35) u99 99),Z1040,Z1040⟩,⟨Z1712,(R (R Z7656 u35 35) u99 99),Z1712,Z1712⟩,(R u115 Z2661 115),Z5064⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5304,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1221 32),Z7111,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2050 48),(R u115 Z3042 115)⟩,⟨⟨(R (R Z535 u9 9) u139 139),(R (R Z6134 u35 35) u99 99),(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨Z1375,(R (R Z7260 u35 35) u99 99),Z1375,Z1375⟩,Z2231,Z3343⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6728,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1530 32),Z7512,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2408 48),Z4752⟩,⟨⟨Z1095,Z6906,Z1095,Z1095⟩,⟨(R Z1840 u35 35),Z7696,(R Z1840 u35 35),(R Z1840 u35 35)⟩,Z2776,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5147,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1133,Z6975,Z1133,Z1133⟩,⟨(R u37 Z1927 37),(R (R Z7738 u35 35) u99 99),(R u37 Z1927 37),(R u37 Z1927 37)⟩,Z2840⟩,⟨⟨Z386,Z5720,Z386,Z386⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z7144 u35 35) u99 99),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R (R Z2133 u97 97) u121 121),Z3121⟩,⟨⟨Z612,Z6362,Z612,Z612⟩,⟨Z1412,Z7320,Z1412,Z1412⟩,(R u112 Z2279 112),Z3528⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R Z6809 u35 35) u99 99),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1580 32),Z7581,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2472 112),Z4818⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5224,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,(R (R Z7003 u35 35) u99 99),Z1161,Z1161⟩,⟨Z1969,(R (R Z7783 u35 35) u99 99),Z1969,Z1969⟩,(R Z2891 u128 128)⟩,⟨⟨Z459,Z5962,Z459,Z459⟩,⟨Z1335,(R (R Z7179 u35 35) u99 99),Z1335,Z1335⟩,Z2166,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R u13 Z679 13),Z6494,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1457 96),Z7347,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u37 (R u13 Z2315 13) 37),Z3684⟩,⟨⟨Z1019,Z6842,Z1019,Z1019⟩,⟨(R u32 Z1642 32),Z7633,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u115 (R u113 Z2616 113) 115),Z4957⟩⟩,⟨⟨⟨Z293,Z5265,Z293,Z293⟩,⟨Z1191,Z7048,Z1191,Z1191⟩,⟨(R (R Z2024 u99 99) u101 101),Z7822,(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,Z3009⟩,⟨⟨(R Z509 u66 66),Z6050,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1354,Z7231,Z1354,Z1354⟩,Z2187,(R Z3259 u128 128)⟩,⟨⟨Z749,(R (R Z6594 u35 35) u99 99),Z749,Z749⟩,⟨Z1503,Z7378,Z1503,Z1503⟩,(R u112 Z2378 112),Z3858⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6866,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7667,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,Z2672,Z5068⟩⟩,⟨⟨⟨Z329,Z5373,Z329,Z329⟩,⟨(R u96 Z1238 96),Z7124,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2065 112),(R Z3048 u121 121)⟩,⟨⟨(R Z559 u67 67),Z6182,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1389,(R (R Z7264 u35 35) u99 99),Z1389,Z1389⟩,(R Z2239 u99 99),Z3395⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6739 u35 35) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1547 96),(R (R Z7522 u35 35) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2429 112),Z4760⟩,⟨⟨Z1102,Z6912,Z1102,Z1102⟩,⟨Z1858,(R (R Z7701 u35 35) u99 99),Z1858,Z1858⟩,Z2797,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5127,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1114,(R (R Z6923 u35 35) u99 99),Z1114,Z1114⟩,⟨(R Z1866 u99 99),Z7713,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨⟨(R Z349 u67 67),Z5537,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1247 96),Z7132,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2074 112),Z3075⟩,⟨⟨Z565,Z6254,Z565,Z565⟩,⟨Z1399,Z7279,Z1399,Z1399⟩,(R u48 Z2248 48),Z3434⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z6755 u35 35) u99 99),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u126 (R u96 Z1558 96) 126),(R (R Z7536 u35 35) u99 99),(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,(R u112 Z2434 112),Z4773⟩⟩,⟨⟨⟨Z184,Z5173,Z184,Z184⟩,⟨Z1140,Z6987,Z1140,Z1140⟩,⟨(R u37 Z1932 37),Z7752,(R u37 Z1932 37),(R u37 Z1932 37)⟩,Z2864⟩,⟨⟨Z401,Z5744,Z401,Z401⟩,⟨Z1309,Z7156,Z1309,Z1309⟩,Z2141,(R u126 Z3134 126)⟩,⟨⟨(R u13 Z622 13),Z6410,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1430 32),Z7332,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2287 112),Z3614⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6823,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1602 96),(R (R Z7598 u35 35) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2478 112),Z4868⟩⟩,⟨⟨⟨Z263,Z5242,Z263,Z263⟩,⟨Z1173,(R (R Z7008 u35 35) u99 99),Z1173,Z1173⟩,⟨(R Z1974 u101 101),(R (R Z7788 u35 35) u99 99),(R Z1974 u101 101),(R Z1974 u101 101)⟩,(R (R (R (R Z2968 u50 50) u57 57) u62 62) u186 186)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5982,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1340,Z7187,Z1340,Z1340⟩,Z2171,Z3211⟩,⟨⟨(R Z718 u77 77),Z6519,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u13 Z1474 13),Z7357,(R u13 Z1474 13),(R u13 Z1474 13)⟩,(R (R Z2346 u77 77) u101 101),Z3760⟩,⟨⟨Z1028,Z6847,Z1028,Z1028⟩,⟨(R u96 Z1648 96),(R (R Z7643 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2647,Z5057⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5277,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1198,(R (R Z7059 u35 35) u99 99),Z1198,Z1198⟩,⟨(R (R Z2029 u99 99) u101 101),Z7828,(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z518,Z6113,Z518,Z518⟩,⟨Z1359,(R (R Z7248 u35 35) u99 99),Z1359,Z1359⟩,Z2205,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z772 u77 77),Z6714,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1515 u77 77),Z7385,(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u112 Z2389 112),Z3864⟩,⟨⟨Z1076,Z6878,Z1076,Z1076⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7672,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2750,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5138,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1125,(R (R Z6950 u35 35) u99 99),Z1125,Z1125⟩,⟨Z1870,Z7726,Z1870,Z1870⟩,Z2821⟩,⟨⟨Z354,Z5577,Z354,Z354⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z7136,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),Z3093⟩,⟨⟨Z593,Z6270,Z593,Z593⟩,⟨Z1403,Z7287,Z1403,Z1403⟩,(R u48 Z2255 48),Z3452⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6769,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1573 32),Z7548,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2456 48),Z4784⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5184,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1144,Z6994,Z1144,Z1144⟩,⟨Z1943,(R (R Z7776 u35 35) u99 99),Z1943,Z1943⟩,Z2869⟩,⟨⟨(R u65 Z434 65),Z5879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1313,Z7166,Z1313,Z1313⟩,Z2151,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R (R u13 (R (R Z640 u5 5) u9 9) 13) u141 141),Z6422,(R (R u13 (R (R Z640 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z640 u5 5) u9 9) 13) u141 141)⟩,⟨(R u96 Z1444 96),Z7337,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u37 Z2303 37),Z3618⟩,⟨⟨Z1002,Z6829,Z1002,Z1002⟩,⟨(R u96 Z1606 96),(R (R Z7602 u35 35) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2485 112),Z4909⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5258,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1180,Z7019,Z1180,Z1180⟩,⟨(R u37 Z1991 37),(R (R Z7792 u35 35) u99 99),(R u37 Z1991 37),(R u37 Z1991 37)⟩,(R u126 Z2985 126)⟩,⟨⟨Z491,Z6014,Z491,Z491⟩,⟨Z1347,Z7217,Z1347,Z1347⟩,Z2178,Z3235⟩,⟨⟨Z724,(R (R Z6573 u35 35) u99 99),Z724,Z724⟩,⟨(R u13 Z1483 13),(R (R Z7364 u35 35) u99 99),(R u13 Z1483 13),(R u13 Z1483 13)⟩,(R u48 Z2352 48),Z3764⟩,⟨⟨Z1034,(R (R Z6852 u35 35) u99 99),Z1034,Z1034⟩,⟨(R u96 Z1653 96),(R (R Z7653 u35 35) u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5061⟩⟩,⟨⟨⟨Z308,Z5293,Z308,Z308⟩,⟨(R u32 Z1212 32),(R (R Z7098 u35 35) u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2039 48),(R u115 Z3033 115)⟩,⟨⟨(R u3 Z530 3),Z6126,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1370,Z7256,Z1370,Z1370⟩,Z2219,Z3337⟩,⟨⟨Z777,Z6724,Z777,Z777⟩,⟨(R u32 Z1520 32),(R (R Z7492 u35 35) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2404 48),Z3885⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6894,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1830,Z7690,Z1830,Z1830⟩,(R (R (R (R Z2759 u50 50) u53 53) u62 62) u182 182),Z5093⟩⟩⟩,⟨⟨⟨⟨Z141,Z5143,Z141,Z141⟩,⟨Z1129,Z6965,Z1129,Z1129⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R Z7735 u35 35) u99 99),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R u115 Z2832 115)⟩,⟨⟨Z380,Z5658,Z380,Z380⟩,⟨Z1286,(R (R Z7141 u35 35) u99 99),Z1286,Z1286⟩,Z2110,(R Z3103 u128 128)⟩,⟨⟨Z600,Z6350,Z600,Z600⟩,⟨Z1409,Z7315,Z1409,Z1409⟩,(R u112 Z2273 112),Z3460⟩,⟨⟨(R u3 Z942 3),Z6774,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u32 Z1577 32),Z7571,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2462 48),Z4805⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5211,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1148,Z6998,Z1148,Z1148⟩,⟨Z1966,(R (R Z7780 u35 35) u99 99),Z1966,Z1966⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z447 65),Z5951,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z7174,Z1327,Z1327⟩,Z2159,(R u126 Z3192 126)⟩,⟨⟨(R u13 Z676 13),(R (R Z6458 u35 35) u99 99),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1451 96),Z7342,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u37 Z2312 37),Z3656⟩,⟨⟨Z1016,Z6838,Z1016,Z1016⟩,⟨(R u32 Z1629 32),Z7614,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u115 (R u113 Z2605 113) 115),Z4926⟩⟩,⟨⟨⟨Z282,Z5262,Z282,Z282⟩,⟨Z1188,Z7043,Z1188,Z1188⟩,⟨(R Z2002 u35 35),(R (R Z7796 u35 35) u99 99),(R Z2002 u35 35),(R Z2002 u35 35)⟩,Z2999⟩,⟨⟨Z504,Z6030,Z504,Z504⟩,⟨Z1351,Z7224,Z1351,Z1351⟩,Z2184,Z3252⟩,⟨⟨(R u13 Z738 13),(R (R Z6586 u35 35) u99 99),(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1497,(R (R Z7368 u35 35) u99 99),Z1497,Z1497⟩,(R u112 Z2375 112),Z3830⟩,⟨⟨Z1041,Z6863,Z1041,Z1041⟩,⟨Z1723,(R (R Z7657 u35 35) u99 99),Z1723,Z1723⟩,(R u115 Z2662 115),Z5065⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5306,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1229 96),Z7118,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2058 112),(R u115 Z3043 115)⟩,⟨⟨Z548,(R (R Z6135 u35 35) u99 99),Z548,Z548⟩,⟨Z1376,(R (R Z7261 u35 35) u99 99),Z1376,Z1376⟩,Z2234,Z3345⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6731,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1531 32),(R (R Z7513 u35 35) u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2410 48),Z4753⟩,⟨⟨Z1096,Z6907,Z1096,Z1096⟩,⟨(R Z1843 u35 35),(R (R Z7698 u35 35) u99 99),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u126 Z2780 126),Z5106⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z5152,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1134,Z6982,Z1134,Z1134⟩,⟨(R u37 Z1928 37),(R (R Z7739 u35 35) u99 99),(R u37 Z1928 37),(R u37 Z1928 37)⟩,Z2841⟩,⟨⟨Z391,Z5727,Z391,Z391⟩,⟨(R (R Z1304 u81 81) u121 121),Z7152,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R (R Z2134 u97 97) u121 121),(R (R (R (R Z3126 u53 53) u57 57) u62 62) u189 189)⟩,⟨⟨Z614,(R (R Z6365 u35 35) u99 99),Z614,Z614⟩,⟨(R u32 Z1419 32),Z7321,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2280 112),Z3533⟩,⟨⟨Z967,Z6811,Z967,Z967⟩,⟨(R u32 Z1582 32),Z7584,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2473 112),Z4846⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z5225,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1163,(R (R Z7004 u35 35) u99 99),Z1163,Z1163⟩,⟨Z1970,(R (R Z7784 u35 35) u99 99),Z1970,Z1970⟩,(R Z2892 u128 128)⟩,⟨⟨Z471,Z5966,Z471,Z471⟩,⟨Z1336,Z7181,Z1336,Z1336⟩,Z2167,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R u13 Z680 13),(R (R Z6497 u35 35) u99 99),(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1458 96),Z7348,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2327,Z3708⟩,⟨⟨Z1021,Z6843,Z1021,Z1021⟩,⟨(R u96 Z1643 96),(R (R Z7634 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u115 (R Z2626 u99 99) 115),Z4992⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5267,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1193,Z7049,Z1193,Z1193⟩,⟨(R (R Z2025 u99 99) u101 101),Z7823,(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩,Z3018⟩,⟨⟨(R Z510 u66 66),(R (R Z6065 u35 35) u99 99),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1355,Z7232,Z1355,Z1355⟩,Z2188,(R Z3260 u128 128)⟩,⟨⟨Z767,(R (R Z6598 u35 35) u99 99),Z767,Z767⟩,⟨Z1505,Z7380,Z1505,Z1505⟩,(R u112 Z2385 112),Z3860⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6867,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7668,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,Z2673,Z5069⟩⟩,⟨⟨⟨Z334,Z5422,Z334,Z334⟩,⟨(R u96 Z1241 96),Z7127,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2067 112),Z3052⟩,⟨⟨(R Z560 u67 67),(R (R Z6198 u35 35) u99 99),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1390,Z7272,Z1390,Z1390⟩,(R Z2240 u99 99),Z3397⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6741,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1548 96),(R (R Z7532 u35 35) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2430 112),Z4763⟩,⟨⟨Z1103,Z6913,Z1103,Z1103⟩,⟨Z1859,(R (R Z7702 u35 35) u99 99),Z1859,Z1859⟩,Z2807,Z5118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5129,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1119,Z6926,Z1119,Z1119⟩,⟨(R Z1867 u99 99),Z7714,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u115 Z2818 115)⟩,⟨⟨(R Z351 u67 67),Z5543,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1254,Z7133,Z1254,Z1254⟩,(R u112 Z2076 112),Z3077⟩,⟨⟨Z588,(R (R Z6257 u35 35) u99 99),Z588,Z588⟩,⟨Z1400,Z7280,Z1400,Z1400⟩,(R u48 Z2249 48),Z3436⟩,⟨⟨Z920,Z6760,Z920,Z920⟩,⟨(R u96 Z1559 96),(R (R Z7537 u35 35) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2435 112),Z4774⟩⟩,⟨⟨⟨Z185,Z5178,Z185,Z185⟩,⟨Z1141,Z6989,Z1141,Z1141⟩,⟨(R u37 Z1933 37),Z7753,(R u37 Z1933 37),(R u37 Z1933 37)⟩,Z2865⟩,⟨⟨Z403,Z5746,Z403,Z403⟩,⟨Z1310,Z7157,Z1310,Z1310⟩,Z2144,(R u126 Z3135 126)⟩,⟨⟨(R u13 Z628 13),(R (R Z6413 u35 35) u99 99),(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1431 32),Z7333,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2295,Z3615⟩,⟨⟨Z989,Z6826,Z989,Z989⟩,⟨(R u96 Z1603 96),(R (R Z7599 u35 35) u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2480 112),Z4878⟩⟩,⟨⟨⟨Z267,Z5247,Z267,Z267⟩,⟨Z1175,Z7016,Z1175,Z1175⟩,⟨(R Z1975 u101 101),(R (R Z7789 u35 35) u99 99),(R Z1975 u101 101),(R Z1975 u101 101)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5986,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1341,Z7202,Z1341,Z1341⟩,Z2172,Z3222⟩,⟨⟨(R Z719 u77 77),(R (R Z6533 u35 35) u99 99),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u13 Z1476 13),Z7359,(R u13 Z1476 13),(R u13 Z1476 13)⟩,(R (R Z2347 u77 77) u101 101),Z3761⟩,⟨⟨Z1029,(R (R Z6849 u35 35) u99 99),Z1029,Z1029⟩,⟨(R u96 Z1649 96),Z7645,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2648,Z5058⟩⟩,⟨⟨⟨Z300,Z5280,Z300,Z300⟩,⟨Z1199,Z7061,Z1199,Z1199⟩,⟨(R u48 Z2032 48),Z7830,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u115 Z3030 115)⟩,⟨⟨Z519,Z6114,Z519,Z519⟩,⟨Z1360,Z7251,Z1360,Z1360⟩,(R Z2211 u35 35),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z773 u77 77),Z6719,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1516 u77 77),Z7389,(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u126 (R u112 Z2390 112) 126),Z3875⟩,⟨⟨Z1082,Z6880,Z1082,Z1082⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7679,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R (R (R Z2755 u50 50) u53 53) u62 62) u182 182),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5139,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1126,Z6961,Z1126,Z1126⟩,⟨(R u37 Z1873 37),Z7727,(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2822⟩,⟨⟨Z377,Z5603,Z377,Z377⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z7138 u35 35) u99 99),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z3099 u128 128)⟩,⟨⟨Z594,Z6274,Z594,Z594⟩,⟨Z1405,Z7307,Z1405,Z1405⟩,(R u48 Z2260 48),Z3454⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6770 u35 35) u99 99),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1574 32),Z7551,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2457 48),Z4794⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5186,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1145,Z6995,Z1145,Z1145⟩,⟨Z1950,(R (R Z7777 u35 35) u99 99),Z1950,Z1950⟩,Z2870⟩,⟨⟨(R u65 Z440 65),Z5883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,Z7167,Z1315,Z1315⟩,Z2152,(R u126 Z3189 126)⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141),Z6450,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141)⟩,⟨(R u96 Z1445 96),Z7338,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u37 (R u13 Z2304 13) 37),Z3619⟩,⟨⟨Z1005,(R (R Z6830 u35 35) u99 99),Z1005,Z1005⟩,⟨(R u96 Z1607 96),(R (R Z7603 u35 35) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R u112 Z2487 112) u128 128),Z4910⟩⟩,⟨⟨⟨Z275,Z5259,Z275,Z275⟩,⟨Z1184,Z7020,Z1184,Z1184⟩,⟨(R u37 Z1992 37),(R (R Z7793 u35 35) u99 99),(R u37 Z1992 37),(R u37 Z1992 37)⟩,Z2988⟩,⟨⟨Z492,Z6018,Z492,Z492⟩,⟨Z1348,(R (R Z7218 u35 35) u99 99),Z1348,Z1348⟩,Z2179,Z3248⟩,⟨⟨(R u13 Z735 13),(R (R Z6574 u35 35) u99 99),(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1484,(R (R Z7365 u35 35) u99 99),Z1484,Z1484⟩,(R u48 Z2359 48),Z3826⟩,⟨⟨Z1036,(R (R Z6853 u35 35) u99 99),Z1036,Z1036⟩,⟨(R u96 Z1655 96),(R (R Z7654 u35 35) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5062⟩⟩,⟨⟨⟨Z309,Z5298,Z309,Z309⟩,⟨(R u32 Z1215 32),Z7100,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2045 48),(R u115 Z3034 115)⟩,⟨⟨Z531,Z6130,Z531,Z531⟩,⟨Z1373,(R (R Z7258 u35 35) u99 99),Z1373,Z1373⟩,Z2227,Z3339⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6725,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1521 32),Z7498,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2405 48),Z3886⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6895,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1832,Z7691,Z1832,Z1832⟩,(R u126 Z2774 126),Z5097⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5144,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1130,Z6968,Z1130,Z1130⟩,⟨Z1924,(R (R Z7736 u35 35) u99 99),Z1924,Z1924⟩,Z2833⟩,⟨⟨Z382,Z5666,Z382,Z382⟩,⟨Z1292,(R (R Z7142 u35 35) u99 99),Z1292,Z1292⟩,Z2116,(R Z3104 u128 128)⟩,⟨⟨Z605,Z6354,Z605,Z605⟩,⟨Z1410,Z7316,Z1410,Z1410⟩,(R u112 Z2274 112),Z3510⟩,⟨⟨(R u3 Z944 3),Z6775,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u32 Z1578 32),Z7578,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2466 48),Z4816⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5213,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1152,Z6999,Z1152,Z1152⟩,⟨Z1967,(R (R Z7781 u35 35) u99 99),Z1967,Z1967⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z452 65),Z5954,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,Z7176,Z1330,Z1330⟩,Z2162,(R u126 Z3193 126)⟩,⟨⟨(R u13 Z677 13),(R (R Z6459 u35 35) u99 99),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1452 96),Z7343,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u37 (R u13 Z2313 13) 37),Z3675⟩,⟨⟨Z1017,(R (R Z6839 u35 35) u99 99),Z1017,Z1017⟩,⟨(R u32 Z1632 32),Z7615,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u115 (R u113 Z2612 113) 115),Z4927⟩⟩,⟨⟨⟨Z283,Z5263,Z283,Z283⟩,⟨Z1189,(R (R Z7044 u35 35) u99 99),Z1189,Z1189⟩,⟨Z2013,Z7819,Z2013,Z2013⟩,Z3005⟩,⟨⟨(R Z506 u66 66),Z6038,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1352,Z7228,Z1352,Z1352⟩,Z2185,Z3253⟩,⟨⟨(R u13 Z739 13),(R (R Z6590 u35 35) u99 99),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1499,(R (R Z7369 u35 35) u99 99),Z1499,Z1499⟩,(R u112 Z2376 112),Z3831⟩,⟨⟨Z1042,Z6864,Z1042,Z1042⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z7658 u35 35) u99 99),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R u115 Z2664 115),Z5066⟩⟩,⟨⟨⟨Z320,Z5318,Z320,Z320⟩,⟨(R u96 Z1232 96),(R (R Z7119 u35 35) u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2061 112),Z3044⟩,⟨⟨Z550,Z6142,Z550,Z550⟩,⟨Z1380,(R (R Z7262 u35 35) u99 99),Z1380,Z1380⟩,(R Z2236 u99 99),Z3392⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6736,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1533 32),Z7515,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2411 48),Z4754⟩,⟨⟨Z1099,(R (R Z6908 u35 35) u99 99),Z1099,Z1099⟩,⟨Z1856,(R (R Z7699 u35 35) u99 99),Z1856,Z1856⟩,(R (R Z2783 u114 114) u117 117),Z5107⟩⟩⟩,⟨⟨⟨⟨Z158,Z5160,Z158,Z158⟩,⟨Z1137,(R (R Z6983 u35 35) u99 99),Z1137,Z1137⟩,⟨(R u37 Z1929 37),(R (R Z7740 u35 35) u99 99),(R u37 Z1929 37),(R u37 Z1929 37)⟩,Z2847⟩,⟨⟨Z392,Z5733,Z392,Z392⟩,⟨(R (R Z1305 u81 81) u121 121),Z7153,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R (R Z2135 u97 97) u121 121),(R (R (R (R Z3127 u53 53) u57 57) u62 62) u189 189)⟩,⟨⟨Z616,(R (R Z6366 u35 35) u99 99),Z616,Z616⟩,⟨(R u32 Z1420 32),(R (R Z7323 u35 35) u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2281 112),Z3536⟩,⟨⟨(R u115 Z969 115),Z6819,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1599 96),(R (R Z7588 u35 35) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2474 112),Z4854⟩⟩,⟨⟨⟨Z247,Z5227,Z247,Z247⟩,⟨Z1164,(R (R Z7005 u35 35) u99 99),Z1164,Z1164⟩,⟨(R Z1971 u101 101),(R (R Z7785 u35 35) u99 99),(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z2946⟩,⟨⟨Z472,Z5973,Z472,Z472⟩,⟨Z1337,Z7182,Z1337,Z1337⟩,Z2168,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z697,(R (R Z6498 u35 35) u99 99),Z697,Z697⟩,⟨Z1463,Z7349,Z1463,Z1463⟩,Z2333,Z3716⟩,⟨⟨Z1023,Z6844,Z1023,Z1023⟩,⟨(R u96 Z1644 96),Z7636,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2628,Z5007⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5269,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1194,Z7050,Z1194,Z1194⟩,⟨(R (R Z2026 u99 99) u101 101),Z7824,(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨(R Z511 u66 66),(R (R Z6066 u35 35) u99 99),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1356,Z7235,Z1356,Z1356⟩,Z2189,(R Z3261 u128 128)⟩,⟨⟨Z768,Z6630,Z768,Z768⟩,⟨Z1507,Z7381,Z1507,Z1507⟩,(R u126 (R u112 Z2386 112) 126),Z3861⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6868,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1749,Z7669,Z1749,Z1749⟩,Z2674,Z5070⟩⟩,⟨⟨⟨Z340,Z5435,Z340,Z340⟩,⟨(R u96 Z1242 96),(R (R Z7128 u35 35) u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2070 112),Z3054⟩,⟨⟨(R Z562 u67 67),(R (R Z6199 u35 35) u99 99),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1394,Z7273,Z1394,Z1394⟩,(R Z2241 u99 99),Z3399⟩,⟨⟨Z883,Z6743,Z883,Z883⟩,⟨(R u126 (R u96 Z1549 96) 126),(R (R Z7533 u35 35) u99 99),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,(R u112 Z2431 112),Z4765⟩,⟨⟨Z1104,Z6914,Z1104,Z1104⟩,⟨Z1860,(R (R Z7703 u35 35) u99 99),Z1860,Z1860⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5132,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1121,Z6927,Z1121,Z1121⟩,⟨(R Z1868 u99 99),Z7716,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u115 Z2819 115)⟩,⟨⟨(R Z352 u67 67),Z5561,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1255,Z7134,Z1255,Z1255⟩,Z2079,Z3078⟩,⟨⟨Z590,(R (R Z6258 u35 35) u99 99),Z590,Z590⟩,⟨Z1401,Z7283,Z1401,Z1401⟩,(R u48 Z2253 48),Z3437⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6761,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u126 (R u96 Z1560 96) 126),(R (R Z7538 u35 35) u99 99),(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,(R u112 Z2436 112),Z4775⟩⟩,⟨⟨⟨Z186,Z5180,Z186,Z186⟩,⟨Z1142,Z6991,Z1142,Z1142⟩,⟨(R u37 Z1934 37),Z7760,(R u37 Z1934 37),(R u37 Z1934 37)⟩,Z2866⟩,⟨⟨Z404,Z5751,Z404,Z404⟩,⟨Z1311,Z7159,Z1311,Z1311⟩,Z2145,(R u126 Z3141 126)⟩,⟨⟨(R u13 Z634 13),(R (R Z6414 u35 35) u99 99),(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1432 32),(R (R Z7334 u35 35) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u37 Z2300 37),Z3616⟩,⟨⟨Z992,Z6827,Z992,Z992⟩,⟨(R u96 Z1604 96),(R (R Z7600 u35 35) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2481 112),Z4904⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5248,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1177,Z7017,Z1177,Z1177⟩,⟨Z1977,(R (R Z7790 u35 35) u99 99),Z1977,Z1977⟩,(R (R (R (R Z2971 u50 50) u57 57) u62 62) u186 186)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5990,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1342,(R (R Z7206 u35 35) u99 99),Z1342,Z1342⟩,Z2176,Z3229⟩,⟨⟨(R Z720 u77 77),(R (R Z6534 u35 35) u99 99),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u13 Z1480 13),Z7360,(R u13 Z1480 13),(R u13 Z1480 13)⟩,(R u48 Z2349 48),Z3762⟩,⟨⟨Z1030,(R (R Z6850 u35 35) u99 99),Z1030,Z1030⟩,⟨(R u96 Z1650 96),Z7649,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5059⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5287,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1209 32),Z7064,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z7831,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3031⟩,⟨⟨Z522,Z6118,Z522,Z522⟩,⟨Z1362,Z7252,Z1362,Z1362⟩,(R Z2214 u35 35),Z3333⟩,⟨⟨(R Z774 u77 77),Z6720,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1517 u77 77),Z7391,(R Z1517 u77 77),(R Z1517 u77 77)⟩,(R u48 Z2402 48),Z3880⟩,⟨⟨(R Z1089 u81 81),Z6884,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7681,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R (R (R (R Z2756 u50 50) u53 53) u62 62) u182 182),Z5088⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5141,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1127,(R (R Z6962 u35 35) u99 99),Z1127,Z1127⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z7731,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R u115 Z2830 115)⟩,⟨⟨Z378,Z5625,Z378,Z378⟩,⟨Z1281,(R (R Z7139 u35 35) u99 99),Z1281,Z1281⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z3100 u128 128)⟩,⟨⟨Z595,Z6278,Z595,Z595⟩,⟨Z1406,Z7308,Z1406,Z1406⟩,(R u48 Z2261 48),Z3455⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6772,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1575 32),Z7568,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2458 48),Z4799⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5197,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1146,Z6996,Z1146,Z1146⟩,⟨Z1962,(R (R Z7778 u35 35) u99 99),Z1962,Z1962⟩,Z2878⟩,⟨⟨(R u65 Z441 65),Z5887,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,Z7168,Z1316,Z1316⟩,Z2154,(R u126 Z3190 126)⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),Z6454,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141)⟩,⟨(R u96 Z1446 96),Z7340,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u37 Z2306 37),Z3620⟩,⟨⟨Z1009,Z6832,Z1009,Z1009⟩,⟨(R u96 Z1608 96),(R (R Z7604 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u115 (R u113 Z2602 113) 115),Z4915⟩⟩,⟨⟨⟨Z276,Z5260,Z276,Z276⟩,⟨Z1185,Z7021,Z1185,Z1185⟩,⟨(R u37 Z1993 37),(R (R Z7794 u35 35) u99 99),(R u37 Z1993 37),(R u37 Z1993 37)⟩,(R u126 Z2991 126)⟩,⟨⟨Z497,Z6022,Z497,Z497⟩,⟨Z1349,Z7220,Z1349,Z1349⟩,Z2180,Z3250⟩,⟨⟨(R u13 Z736 13),(R (R Z6575 u35 35) u99 99),(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u13 Z1485 13),(R (R Z7366 u35 35) u99 99),(R u13 Z1485 13),(R u13 Z1485 13)⟩,(R u48 Z2361 48),Z3827⟩,⟨⟨Z1037,(R (R Z6854 u35 35) u99 99),Z1037,Z1037⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7655 u35 35) u99 99),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u115 Z2660 115),Z5063⟩⟩,⟨⟨⟨Z310,Z5303,Z310,Z310⟩,⟨(R u32 Z1218 32),(R (R Z7109 u35 35) u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2048 48),Z3035⟩,⟨⟨(R u3 Z532 3),(R (R Z6133 u35 35) u99 99),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1374,(R (R Z7259 u35 35) u99 99),Z1374,Z1374⟩,Z2228,Z3340⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6726,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1522 32),(R (R Z7503 u35 35) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2406 48),Z4751⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6905,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1834,Z7693,Z1834,Z1834⟩,(R u126 Z2775 126),Z5099⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z5145,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1131,(R (R Z6973 u35 35) u99 99),Z1131,Z1131⟩,⟨(R u37 Z1925 37),(R (R Z7737 u35 35) u99 99),(R u37 Z1925 37),(R u37 Z1925 37)⟩,(R Z2837 u117 117)⟩,⟨⟨Z385,Z5712,Z385,Z385⟩,⟨(R Z1301 u81 81),(R (R Z7143 u35 35) u99 99),(R Z1301 u81 81),(R Z1301 u81 81)⟩,(R (R Z2130 u97 97) u121 121),Z3105⟩,⟨⟨Z606,Z6358,Z606,Z606⟩,⟨Z1411,Z7317,Z1411,Z1411⟩,(R u112 Z2275 112),Z3512⟩,⟨⟨(R u3 Z953 3),(R (R Z6797 u35 35) u99 99),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u32 Z1579 32),(R (R Z7579 u35 35) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2471 48),Z4817⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5217,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1160,(R (R Z7002 u35 35) u99 99),Z1160,Z1160⟩,⟨Z1968,(R (R Z7782 u35 35) u99 99),Z1968,Z1968⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z455 u77 77),Z5958,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1333,Z7178,Z1333,Z1333⟩,Z2164,(R u126 Z3202 126)⟩,⟨⟨(R u13 Z678 13),Z6470,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1456 96),(R (R Z7344 u35 35) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u13 Z2314 13),Z3680⟩,⟨⟨Z1018,Z6841,Z1018,Z1018⟩,⟨(R u32 Z1633 32),Z7627,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u115 (R u113 Z2614 113) 115),Z4932⟩⟩,⟨⟨⟨Z289,Z5264,Z289,Z289⟩,⟨Z1190,Z7046,Z1190,Z1190⟩,⟨Z2023,Z7821,Z2023,Z2023⟩,Z3006⟩,⟨⟨(R Z507 u66 66),Z6045,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1353,(R (R Z7229 u35 35) u99 99),Z1353,Z1353⟩,Z2186,Z3257⟩,⟨⟨(R u13 Z740 13),(R (R Z6591 u35 35) u99 99),(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1501,Z7377,Z1501,Z1501⟩,(R u126 (R u112 Z2377 112) 126),Z3832⟩,⟨⟨Z1044,Z6865,Z1044,Z1044⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z7659 u35 35) u99 99),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,Z2671,Z5067⟩⟩,⟨⟨⟨Z328,Z5368,Z328,Z328⟩,⟨(R u96 Z1235 96),Z7121,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2064 112),(R u115 Z3045 115)⟩,⟨⟨Z557,Z6146,Z557,Z557⟩,⟨Z1388,(R (R Z7263 u35 35) u99 99),Z1388,Z1388⟩,Z2238,Z3394⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6738,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1546 96),Z7516,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2428 112),Z4757⟩,⟨⟨Z1101,Z6911,Z1101,Z1101⟩,⟨Z1857,(R (R Z7700 u35 35) u99 99),Z1857,Z1857⟩,Z2787,Z5110⟩⟩⟩,⟨⟨⟨⟨Z159,Z5161,Z159,Z159⟩,⟨Z1138,Z6985,Z1138,Z1138⟩,⟨(R u37 Z1930 37),Z7748,(R u37 Z1930 37),(R u37 Z1930 37)⟩,Z2852⟩,⟨⟨Z398,Z5738,Z398,Z398⟩,⟨(R (R Z1306 u81 81) u121 121),Z7154,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,Z2136,(R (R (R (R Z3130 u53 53) u57 57) u62 62) u189 189)⟩,⟨⟨Z617,(R (R Z6367 u35 35) u99 99),Z617,Z617⟩,⟨(R u32 Z1424 32),Z7325,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2285 112),Z3564⟩,⟨⟨(R u115 Z971 115),(R (R Z6820 u35 35) u99 99),(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1600 96),Z7590,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2476 112),Z4859⟩⟩,⟨⟨⟨Z261,Z5230,Z261,Z261⟩,⟨Z1167,(R (R Z7006 u35 35) u99 99),Z1167,Z1167⟩,⟨(R Z1972 u101 101),(R (R Z7786 u35 35) u99 99),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z2962⟩,⟨⟨Z475,Z5974,Z475,Z475⟩,⟨Z1338,Z7183,Z1338,Z1338⟩,Z2169,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨Z714,Z6510,Z714,Z714⟩,⟨Z1466,(R (R Z7353 u35 35) u99 99),Z1466,Z1466⟩,(R (R Z2343 u77 77) u101 101),Z3758⟩,⟨⟨Z1025,Z6845,Z1025,Z1025⟩,⟨(R u96 Z1645 96),Z7638,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2645,Z5012⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5271,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1195,Z7052,Z1195,Z1195⟩,⟨(R Z2027 u101 101),Z7825,(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z512,(R (R Z6067 u35 35) u99 99),Z512,Z512⟩,⟨Z1357,Z7238,Z1357,Z1357⟩,Z2192,(R Z3262 u128 128)⟩,⟨⟨Z769,Z6658,Z769,Z769⟩,⟨Z1510,Z7382,Z1510,Z1510⟩,(R u112 Z2387 112),Z3862⟩,⟨⟨Z1070,Z6874,Z1070,Z1070⟩,⟨(R (R Z1759 u97 97) u114 114),Z7670,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R Z2680 u114 114),Z5072⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5459,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1244 96),Z7130,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2071 112),Z3060⟩,⟨⟨(R Z563 u67 67),Z6230,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1397,Z7276,Z1397,Z1397⟩,(R u48 Z2243 48),Z3432⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6745,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1556 96),(R (R Z7534 u35 35) u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2432 112),Z4768⟩,⟨⟨Z1105,Z6915,Z1105,Z1105⟩,⟨Z1863,(R (R Z7704 u35 35) u99 99),Z1863,Z1863⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30482 ok30482)
