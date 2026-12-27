import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s15608 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 141303619682412) (lf 2113540) (lf 2113540)) (node (lf 1663051) (lf 1107975676206350372) (lf 1663051) (lf 1663051)) (lf 69827243499579) (lf 9372026939125384740892)) (node (node (lf 119857371906203) (lf 7382384648) (lf 119857371906203) (lf 119857371906203)) (lf 12544308438262711230484) (lf 3522841) (lf 8043618181331607306286)) (node (node (lf 97318390243469) (lf 738675003700232206) (lf 97318390243469) (lf 97318390243469)) (lf 16980353229) (lf 3318163) (lf 9298122896727891165262)) (node (node (lf 4228341811) (lf 111055640870932) (lf 4228341811) (lf 4228341811)) (lf 7315497005) (lf 7822194185559232315408) (lf 738678859909857306))) (node (node (node (lf 42334217805837) (lf 909804095508938760) (lf 42334217805837) (lf 42334217805837)) (node (lf 12249124504285802504204) (lf 7382548518) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 114852675792886373586534460) (lf 8043600158137004769310)) (node (node (lf 52228882915343) (lf 135247849963528) (lf 52228882915343) (lf 52228882915343)) (lf 1108007568621101266) (lf 3326247) (lf 9298239972726016966702)) (node (node (lf 12752126127) (lf 7382286350) (lf 12752126127) (lf 12752126127)) (lf 9371950412022486253726) (lf 3408241) (lf 88521021857818)) (node (node (lf 8389107757) (lf 738675003834531866) (lf 8389107757) (lf 8389107757)) (lf 16846332147) (lf 6862900447727854010392) (lf 1157562554194542628))) (node (node (node (lf 1187857) (lf 2550300680) (lf 1187857) (lf 1187857)) (node (lf 122059751022794) (lf 135247849963558) (lf 122059751022794) (lf 122059751022794)) (lf 1056881) (lf 8043744273325080887326)) (node (node (lf 3020234789) (lf 909804095509004300) (lf 3020234789) (lf 3020234789)) (lf 67626072694811) (lf 3326259) (lf 8855401025763917086774)) (node (node (lf 168229171806259) (lf 111058056986638) (lf 168229171806259) (lf 168229171806259)) (lf 1777825) (lf 3244411) (lf 1157515273583230988)) (node (node (lf 8523341855) (lf 909811794506760218) (lf 8523341855) (lf 8523341855)) (lf 139104664330421) (lf 7822131141761518780444) (lf 17247862834))) (node (node (node (lf 14429905049) (lf 90167201529864) (lf 14429905049) (lf 14429905049)) (node (lf 16174948557) (lf 135247849963570) (lf 16174948557) (lf 16174948557)) (lf 3449251) (lf 8855274919476792344620)) (node (node (lf 31338833174537) (lf 1125976880844161036) (lf 31338833174537) (lf 31338833174537)) (lf 9224371956933029609626) (lf 3195211) (lf 8043744288718243676218)) (node (node (lf 34638307680295) (lf 909817289648668692) (lf 34638307680295) (lf 34638307680295)) (lf 16711753897) (lf 5829873768000938803216) (lf 111061479538702)) (node (node (lf 2105529) (lf 90167201644580) (lf 2105529) (lf 2105529)) (lf 9372063017957968363702) (lf 8043591149838238384156) (lf 141304022384710)))) (node (node (node (node (lf 1409392645) (lf 134151224066158) (lf 1409392645) (lf 1409392645)) (node (lf 120410416455883) (lf 1125990074984284196) (lf 120410416455883) (lf 120410416455883)) (lf 138004481663163) (lf 6862963501421172195358)) (node (node (lf 1286173) (lf 7248330760) (lf 1286173) (lf 1286173)) (lf 16443449557) (lf 3473693) (lf 9371783754641110941742)) (node (node (lf 103365905588364) (lf 90164651393038) (lf 103365905588364) (lf 103365905588364)) (lf 6376087631) (lf 3473761) (lf 9372026966613175435342)) (node (node (lf 8254873627) (lf 7248330772) (lf 8254873627) (lf 8254873627)) (lf 69826572574767) (lf 6715398548333900709904) (lf 141297579507738))) (node (node (node (lf 112711552868493) (lf 1107962482066030600) (lf 112711552868493) (lf 112711552868493)) (node (lf 14027432077) (lf 111057922768934) (lf 14027432077) (lf 14027432077)) (lf 69827243729007) (lf 7822257243650597011486)) (node (node (lf 122608365592731) (lf 738667307118739468) (lf 122608365592731) (lf 122608365592731)) (lf 8120901717) (lf 3162411) (lf 9371765743541136310324)) (node (node (lf 7583703085) (lf 115454224252942) (lf 7583703085) (lf 7583703085)) (lf 729121) (lf 3506545) (lf 10804641800)) (node (node (lf 12685058221) (lf 7748371185964799000602) (lf 12685058221) (lf 12685058221)) (lf 16846315731) (lf 9371765728147973521432) (lf 141300800765990))) (node (node (node (lf 26939175854089) (lf 115454224007176) (lf 26939175854089) (lf 26939175854089)) (node (lf 14899863754) (lf 7248330802) (lf 14899863754) (lf 14899863754)) (lf 2105585) (lf 9371927861033094037534)) (node (node (lf 3557072901) (lf 1125976880844013580) (lf 3557072901) (lf 3557072901)) (lf 138003542139083) (lf 3473729) (lf 9372026953419035902006)) (node (node (lf 64324987412501) (lf 115456103563278) (lf 64324987412501) (lf 64324987412501)) (lf 1925351) (lf 3441021) (lf 88520082178060)) (node (node (lf 516153) (lf 90163309232164) (lf 516153) (lf 516153)) (lf 2023543) (lf 9150296715071022415900) (lf 137449758998578))) (node (node (node (lf 10330573028833030774804) (lf 1125990074983677960) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1728595) (lf 134148204101702) (lf 1728595) (lf 1728595)) (lf 3178765) (lf 8855364991469339918380)) (node (node (lf 101166882300068) (lf 1107962482066341900) (lf 101166882300068) (lf 101166882300068)) (lf 6241869853) (lf 3391821) (lf 9150566947541339553850)) (node (node (lf 3825655833) (lf 1098968476816801812) (lf 3825655833) (lf 3825655833)) (lf 136354878521512) (lf 7822122127965194256400) (lf 10805428238)) (node (node (lf 9445588753034933305504) (lf 1125990074983792676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 9372058511608756486326) (lf 7822257242551085383708) (lf 1098989370558283850)))) (node (node (node (node (lf 40133315338245) (lf 1157560360539963508) (lf 40133315338245) (lf 40133315338245)) (node (lf 1053962173398221003) (lf 111055640870950) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9372081034554964132026) (lf 6862972508620426952734)) (node (node (lf 33537051025421) (lf 137447141326856) (lf 33537051025421) (lf 33537051025421)) (lf 48934106587207) (lf 3440927) (lf 8855364992568851546158)) (node (node (lf 3154436111) (lf 90167335747598) (lf 3154436111) (lf 3154436111)) (lf 8523603999) (lf 3178861) (lf 9298140915524447191126)) (node (node (lf 1126004373065261210) (lf 945866977925742612) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1648386740299874350) (lf 9371783738148436525072) (lf 88521021685786))) (node (node (node (lf 112161729937549) (lf 2550251528) (lf 112161729937549) (lf 112161729937549)) (node (lf 44535523139655) (lf 115456103563302) (lf 44535523139655) (lf 44535523139655)) (lf 140204578889951) (lf 9150422816960100646942)) (node (node (lf 270365) (lf 76973061816332) (lf 270365) (lf 270365)) (lf 8120901657) (lf 3309867) (lf 9372026952319524274228)) (node (node (lf 11879686313) (lf 135247849472014) (lf 11879686313) (lf 11879686313)) (lf 1827025) (lf 3408249) (lf 10804936712)) (node (node (lf 16980091053) (lf 84667093270554) (lf 16980091053) (lf 16980091053)) (lf 68727597867061) (lf 6346391615862070296604) (lf 141303619682342))) (node (node (node (lf 114361021759633) (lf 137447140917256) (lf 114361021759633) (lf 114361021759633)) (node (lf 7583965261) (lf 945866977925742642) (lf 7583965261) (lf 7583965261)) (lf 3227907) (lf 9371765736944066543656)) (node (node (lf 12080971941) (lf 738667308058443788) (lf 12080971941) (lf 12080971941)) (lf 122610245001371) (lf 3211591) (lf 8043681238323460374586)) (node (node (lf 103366442524836) (lf 135247849963534) (lf 103366442524836) (lf 103366442524836)) (lf 958573) (lf 3359103) (lf 88521021014030)) (node (node (lf 1564849) (lf 90167201546276) (lf 1564849) (lf 1564849)) (lf 69826975031351) (lf 8043537106642709839900) (lf 115459526115398))) (node (node (node (lf 1269787) (lf 115454224154632) (lf 1269787) (lf 1269787)) (node (lf 120410953392339) (lf 135247849963628) (lf 120410953392339) (lf 120410953392339)) (lf 3440913) (lf 7600869301964008489006)) (node (node (lf 19998916652) (lf 1107962482066833420) (lf 19998916652) (lf 19998916652)) (lf 8389369933) (lf 3195219) (lf 9298239979323086733370)) (node (node (lf 3825541145) (lf 111055640772628) (lf 3825541145) (lf 3825541145)) (lf 8389533805) (lf 9297861653864642740240) (lf 141304022384654)) (node (node (lf 1736908) (lf 1125990074983956516) (lf 1736908) (lf 1736908)) (lf 13872528070710125068344) (lf 9297996768450533867548) (lf 141301337915474)))) (node (node (node (node (lf 1155085) (lf 738667307118723080) (lf 1155085) (lf 1155085)) (node (lf 128657491869899) (lf 134148203626534) (lf 128657491869899) (lf 128657491869899)) (lf 68727732084845) (lf 9297942726354516951070)) (node (node (lf 990895282853224602) (lf 1107996566926999560) (lf 990895282853224602) (lf 990895282853224602)) (lf 135804653068499) (lf 3211559) (lf 9150548926545760272430)) (node (node (lf 12752126127) (lf 4697931790) (lf 12752126127) (lf 12752126127)) (lf 17114587351) (lf 3285391) (lf 9372026973210245202010)) (node (node (lf 8389107771) (lf 115456103563284) (lf 8389107771) (lf 8389107771)) (lf 13577380161132323012656) (lf 9372080975723843518480) (lf 1125988427864424474))) (node (node (node (lf 43433863553039) (lf 7247872008) (lf 43433863553039) (lf 43433863553039)) (node (lf 61029271330887) (lf 134148204101670) (lf 61029271330887) (lf 61029271330887)) (lf 2105473) (lf 8855364983772758523934)) (node (node (lf 1319069) (lf 738667307118788620) (lf 1319069) (lf 1319069)) (lf 1794139) (lf 3195187) (lf 9371864823832450269238)) (node (node (lf 16174686377) (lf 135247849635854) (lf 16174686377) (lf 16174686377)) (lf 2105565) (lf 3506553) (lf 137449758998536)) (node (node (lf 8523341883) (lf 909811792090644506) (lf 8523341883) (lf 8523341883)) (lf 7852433461) (lf 6862900449926877265948) (lf 10805100594))) (node (node (node (lf 46731190542357) (lf 90163309215752) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583965201) (lf 1098993765584617522) (lf 7583965201) (lf 7583965201)) (lf 3318163) (lf 8855220876281263800364)) (node (node (lf 161631833489447) (lf 9224110704167666089996) (lf 161631833489447) (lf 161631833489447)) (lf 138003407790235) (lf 3342663) (lf 8855364999165921312826)) (node (node (lf 134153036538020) (lf 909811792090447892) (lf 134153036538020) (lf 134153036538020)) (lf 16711999689) (lf 3539327) (lf 10804936718)) (node (node (lf 1548465) (lf 1125990074983694372) (lf 1548465) (lf 1548465)) (lf 140204310421719) (lf 9371720694350722990108) (lf 141303619682374))) (node (node (node (lf 50031738740763) (lf 135247849373704) (lf 50031738740763) (lf 50031738740763)) (lf 133055538446547) (lf 3408153) (lf 8855256906177794457646)) (node (node (lf 3020201997) (lf 115454224007182) (lf 3020201997) (lf 3020201997)) (lf 14832853149) (lf 3342675) (lf 9372026965513663807564)) (node (node (lf 12416622761) (lf 134148203528212) (lf 12416622761) (lf 12416622761)) (lf 68727060930605) (lf 9297870661063897497616) (lf 111061479538708)) (node (node (lf 1646665) (lf 9224281854147646013476) (lf 1646665) (lf 1646665)) (lf 2056315) (lf 8855419025868775440412) (lf 1157560358258262098))))) (node (node (node (node (node (lf 872488965) (lf 141303753916524) (lf 872488965) (lf 872488965)) (node (lf 181424653697099) (lf 1125990074984267812) (lf 181424653697099) (lf 181424653697099)) (lf 1702428837122097210) (lf 6862945487022662680606)) (node (node (lf 981886983952629915) (lf 134148203626504) (lf 981886983952629915) (lf 981886983952629915)) (lf 14564368595) (lf 3244315) (lf 8855274920576303972398)) (node (node (lf 103915460010125) (lf 84669777526798) (lf 103915460010125) (lf 103915460010125)) (lf 14832738461) (lf 3375457) (lf 9371909873022863589454)) (node (node (lf 3959840795) (lf 7248166932) (lf 3959840795) (lf 3959840795)) (lf 68726792233005) (lf 8043555114444149587984) (lf 88521021210650))) (node (node (node (lf 9887652997286160605188) (lf 945832893064773640) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 14027432139) (lf 134148203790374) (lf 14027432139) (lf 14027432139)) (lf 1153060609606779068) (lf 7379535385880762466334)) (node (node (lf 52231030431771) (lf 137447141654536) (lf 52231030431771) (lf 52231030431771)) (lf 5973401685) (lf 3424553) (lf 9372026949020989390894)) (node (node (lf 1556655) (lf 134148203528206) (lf 1556655) (lf 1556655)) (lf 778329) (lf 3441009) (lf 137449759055994)) (node (node (lf 8389107741) (lf 738675004639838234) (lf 8389107741) (lf 8389107741)) (lf 16443662547) (lf 8043492068447412797464) (lf 10805100582))) (node (node (node (lf 9346855575561) (lf 3355607048) (lf 9346855575561) (lf 9346855575561)) (node (lf 13960339658) (lf 137447141654566) (lf 13960339658) (lf 13960339658)) (lf 2105599) (lf 8855419026968287068190)) (node (node (lf 2751766533) (lf 945832893064839180) (lf 2751766533) (lf 2751766533)) (lf 67626072629275) (lf 3350935) (lf 9298122883533751631926)) (node (node (lf 1482805) (lf 1098989367538040846) (lf 1482805) (lf 1482805)) (lf 2105553) (lf 3277179) (lf 141296639721484)) (node (node (lf 17114325175) (lf 9002920919765170602010) (lf 17114325175) (lf 17114325175)) (lf 1135043461982863572) (lf 7895918118056491204636) (lf 17247879218))) (node (node (node (lf 1761439) (lf 90167335747592) (lf 1761439) (lf 1761439)) (node (lf 14027432081) (lf 1108019656671526962) (lf 14027432081) (lf 14027432081)) (lf 3482023) (lf 9297996777246626889772)) (node (node (lf 10920724719606218129416) (lf 76970511974412) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6241869909) (lf 3244363) (lf 9298122885732774887482)) (node (node (lf 65424633258023) (lf 945846087204503572) (lf 65424633258023) (lf 65424633258023)) (lf 136355549855944) (lf 6346382602065745772560) (lf 141300800765966)) (node (node (lf 1450145) (lf 90167335862308) (lf 1450145) (lf 1450145)) (lf 9372063017957968232630) (lf 9371765730346996776988) (lf 141300801044554)))) (node (node (node (node (lf 2483134469) (lf 141303619682414) (lf 2483134469) (lf 2483134469)) (node (lf 129206509478091) (lf 9224471005331995918372) (lf 129206509478091) (lf 129206509478091)) (lf 9372081034555501134042) (lf 8043555122140730982430)) (node (node (lf 15944730714125) (lf 7382548488) (lf 15944730714125) (lf 15944730714125)) (lf 16443482325) (lf 3522845) (lf 9371864819434403758126)) (node (node (lf 103365704188044) (lf 909817289648668686) (lf 103365704188044) (lf 103365704188044)) (lf 8523604059) (lf 3490145) (lf 9372062995410194464846)) (node (node (lf 104466222637210) (lf 7382548500) (lf 104466222637210) (lf 104466222637210)) (lf 62129856700463) (lf 9371765723749927010320) (lf 909815645750247450))) (node (node (node (lf 112711552966797) (lf 1125976880843948040) (lf 112711552966797) (lf 112711552966797)) (node (lf 14832738445) (lf 111058056986662) (lf 14832738445) (lf 14832738445)) (lf 69826975227999) (lf 7896044219945569435678)) (node (node (lf 999903581619609754) (lf 76968364195852) (lf 999903581619609754) (lf 999903581619609754)) (lf 5973385241) (lf 3195179) (lf 7822257255745224917044)) (node (node (lf 3288670225) (lf 7248166926) (lf 3288670225) (lf 3288670225)) (lf 106390194915959185433296928) (lf 3539313) (lf 10804690952)) (node (node (lf 12685058205) (lf 738675008532152346) (lf 12685058205) (lf 12685058205)) (lf 2007157) (lf 8043618169236979400728) (lf 17247862822))) (node (node (node (lf 82209907429036952849072140) (lf 7382138888) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 5436465229) (lf 7382548530) (lf 5436465229) (lf 5436465229)) (lf 3162371) (lf 9298239963929923944478)) (node (node (lf 10773132750418941878276) (lf 6051225687487578062860) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 138003676356819) (lf 3506497) (lf 9298276005921082507318)) (node (node (lf 64324987297813) (lf 7382859790) (lf 64324987297813) (lf 64324987297813)) (lf 1990887) (lf 3473789) (lf 141296640311308)) (node (node (lf 516145) (lf 90164651409444) (lf 516145) (lf 516145)) (lf 69827109511255) (lf 9297870667660967264284) (lf 141304022384690))) (node (node (node (lf 10330573028833030774792) (lf 3355754504) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 185823237144659) (lf 134148204118086) (lf 185823237144659) (lf 185823237144659)) (lf 3211535) (lf 9371873825534146887724)) (node (node (lf 3959808045) (lf 76973062275084) (lf 3959808045) (lf 3959808045)) (lf 6241820749) (lf 3457357) (lf 9298140900131284402234)) (node (node (lf 8120639543) (lf 1107975676205760532) (lf 8120639543) (lf 8120639543)) (lf 136355549610152) (lf 7895909104260166680592) (lf 17247879182)) (node (node (lf 14295867593) (lf 909817289648947236) (lf 14295867593) (lf 14295867593)) (lf 2039929) (lf 8043618171436002656284) (lf 1157559258209747018)))) (node (node (node (node (lf 40134925950981) (lf 1157562559563251828) (lf 40134925950981) (lf 40134925950981)) (node (lf 119860593524939) (lf 115454224252966) (lf 119860593524939) (lf 119860593524939)) (lf 9298289549712696230074) (lf 7600842271570151194654)) (node (node (lf 85837127663781805736280084) (lf 111057922768904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 52232641470535) (lf 3490079) (lf 9150512897748741242926)) (node (node (lf 7449468967) (lf 1098968476816801806) (lf 7449468967) (lf 7449468967)) (lf 14967070935) (lf 3342701) (lf 9371927891819419615318)) (node (node (lf 4094124085) (lf 111057922768916) (lf 4094124085) (lf 4094124085)) (lf 1974385) (lf 8855419019271705673744) (lf 141297579819034))) (node (node (node (lf 112161730035853) (lf 3355557896) (lf 112161730035853) (lf 112161730035853)) (node (lf 61028197556295) (lf 1098993765584617510) (lf 61028197556295) (lf 61028197556295)) (lf 140204578889919) (lf 9297996769550045495326)) (node (node (lf 270361) (lf 76973196034060) (lf 270361) (lf 270361)) (lf 14564384981) (lf 3326251) (lf 8043618185729653817398)) (node (node (lf 11879686289) (lf 137447141163022) (lf 11879686289) (lf 11879686289)) (lf 2105567) (lf 3424633) (lf 10805100552)) (node (node (lf 4228341815) (lf 909811792090546202) (lf 4228341815) (lf 4228341815)) (lf 66528305913909) (lf 6420178592157042720796) (lf 141303753916454))) (node (node (node (lf 936845490254913676) (lf 909811792090447880) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 5436448785) (lf 1107996566926999602) (lf 5436448785) (lf 5436448785)) (lf 3260675) (lf 8043618178033072422952)) (node (node (lf 12081004709) (lf 738667309400621068) (lf 12081004709) (lf 12081004709)) (lf 138003407855819) (lf 3227975) (lf 8855355991966666555450)) (node (node (lf 1098981675520925860) (lf 137447141654542) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 892965) (lf 3383707) (lf 141297579147278)) (node (node (lf 1564833) (lf 90167335764004) (lf 1564833) (lf 1564833)) (lf 140204444672215) (lf 6420241642551826022428) (lf 17247862854))) (node (node (node (lf 32437673631771) (lf 7248068616) (lf 32437673631771) (lf 32437673631771)) (lf 1089990970954121427) (lf 3457297) (lf 6863008546213539004462)) (node (node (lf 19998916654) (lf 90162369560590) (lf 19998916654) (lf 19998916654)) (lf 8389369885) (lf 3227987) (lf 9298276008120105762874)) (node (node (lf 8120639529) (lf 115454224154644) (lf 8120639529) (lf 8120639529)) (lf 7584194637) (lf 9371648630159615164432) (lf 88521021014036)) (node (node (lf 179225630408775) (lf 7748542328248197529636) (lf 179225630408775) (lf 179225630408775)) (lf 16712130805) (lf 9371783744745506291740) (lf 141301337931858)))) (node (node (node (node (lf 24740957921293) (lf 76968364179464) (lf 24740957921293) (lf 24740957921293)) (node (lf 1679437) (lf 135247849472038) (lf 1679437) (lf 1679437)) (lf 68727329366077) (lf 9371729702649489375262)) (node (node (lf 990895282853224588) (lf 115456103563272) (lf 990895282853224588) (lf 990895282853224588)) (lf 14967038163) (lf 3227943) (lf 9371909855430677545006)) (node (node (lf 12752126127) (lf 111055640772622) (lf 12752126127) (lf 12752126127)) (lf 17114587343) (lf 3309935) (lf 9372063014101892137072)) (node (node (lf 4094074909) (lf 7382859796) (lf 4094074909) (lf 4094074909)) (lf 13577380161132188794928) (lf 5829873772398985314328) (lf 1157562553523453978))) (node (node (node (lf 43433863667727) (lf 7382089736) (lf 43433863667727) (lf 43433863667727)) (node (lf 61028197523471) (lf 135247849947174) (lf 61028197523471) (lf 61028197523471)) (lf 1056895) (lf 9298086841542593069086)) (node (node (lf 1319065) (lf 76968364245004) (lf 1319065) (lf 1319065)) (lf 51133398278219) (lf 3227955) (lf 7896134305132256542774)) (node (node (lf 32439284441139) (lf 137447141326862) (lf 32439284441139) (lf 32439284441139)) (lf 1810593) (lf 3539321) (lf 88520081440780)) (node (node (lf 4228309023) (lf 909811792090808346) (lf 4228309023) (lf 4228309023)) (lf 139104933028053) (lf 7379409283991684235292) (lf 111061479538738))) (node (node (node (lf 46732801155093) (lf 90164651393032) (lf 46732801155093) (lf 46732801155093)) (node (lf 14027448525) (lf 7382859826) (lf 14027448525) (lf 14027448525)) (lf 3326211) (lf 9371729710346070769708)) (node (node (lf 161631833538599) (lf 76969169698828) (lf 161631833538599) (lf 161631833538599)) (lf 9224371956933029675210) (lf 3424585) (lf 9298086856935755857978)) (node (node (lf 1098981675520925860) (lf 90162503909396) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16712081609) (lf 5756068777307456864272) (lf 17247387662)) (node (node (lf 1548449) (lf 90164651507748) (lf 1548449) (lf 1548449)) (lf 140204310323415) (lf 6862972507520915324956) (lf 135250735710278))) (node (node (node (lf 1270064576834273307) (lf 137447141064712) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1744981) (lf 3424537) (lf 9150404811357684154414)) (node (node (lf 7315234853) (lf 134148203380750) (lf 7315234853) (lf 7315234853)) (lf 14832804045) (lf 3391829) (lf 9372081008709192351820)) (node (node (lf 16711622837) (lf 135247849373716) (lf 16711622837) (lf 16711622837)) (lf 62129722466349) (lf 6641602564839673528336) (lf 115459526115348)) (node (node (lf 1477229061658451976) (lf 9076743930354720194596) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 69827377979483) (lf 9150566931048665137180) (lf 1157562557281550418))))) (node (node (node (node (node (lf 1409359877) (lf 137449758998636) (lf 1409359877) (lf 1409359877)) (node (lf 181425459003467) (lf 1098968476817408036) (lf 181425459003467) (lf 181425459003467)) (lf 1702429936633724986) (lf 8043537107742221467678)) (node (node (lf 119859250954395) (lf 111055641034760) (lf 119859250954395) (lf 119859250954395)) (lf 14832804051) (lf 3375389) (lf 9150422825756193669166)) (node (node (lf 103365905588388) (lf 90162503909390) (lf 103365905588388) (lf 103365905588388)) (lf 1826911) (lf 3408225) (lf 9298140911126400680014)) (node (node (lf 8254873651) (lf 7382384660) (lf 8254873651) (lf 8254873651)) (lf 13429788193594314162220) (lf 9297933711458680799248) (lf 141297579343898))) (node (node (node (lf 9887797121270329483268) (lf 76973061799944) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 14832738507) (lf 137447141326886) (lf 14832738507) (lf 14832738507)) (lf 1153060609204125884) (lf 7527109338470707314718)) (node (node (lf 10551960982613844549658) (lf 76967156236300) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 8120901719) (lf 3457321) (lf 9372062977818008420398)) (node (node (lf 3288719377) (lf 135247849373710) (lf 3288719377) (lf 3288719377)) (lf 761945) (lf 3457393) (lf 88520081375240)) (node (node (lf 12685107357) (lf 738675005982015514) (lf 12685107357) (lf 12685107357)) (lf 16846348531) (lf 7600842268271616311320) (lf 17247551526))) (node (node (node (lf 26939175854093) (lf 4697784328) (lf 26939175854093) (lf 26939175854093)) (node (lf 122059751022794) (lf 1126034055449444390) (lf 122059751022794) (lf 122059751022794)) (lf 2105597) (lf 9150566932148176764958)) (node (node (lf 3557138469) (lf 76973196083212) (lf 3557138469) (lf 3557138469)) (lf 104576584825608357357895706) (lf 3408193) (lf 9371909859828724056118)) (node (node (lf 29140480991253) (lf 1107996566926999566) (lf 29140480991253) (lf 29140480991253)) (lf 1712289) (lf 3391869) (lf 88520081686540)) (node (node (lf 17114325167) (lf 9076707896060143026202) (lf 17114325167) (lf 17114325167)) (lf 1135043461982863540) (lf 8043492070646436053020) (lf 141303619682354))) (node (node (node (lf 1761463) (lf 1098968476816801800) (lf 1761463) (lf 1761463)) (node (lf 16174948553) (lf 111058056986694) (lf 16174948553) (lf 16174948553)) (lf 3514795) (lf 7600977387255553949740)) (node (node (lf 11879653541) (lf 945832893065084940) (lf 11879653541) (lf 11879653541)) (lf 6241869901) (lf 3293515) (lf 9371909862027747311674)) (node (node (lf 16577454263) (lf 90167201529876) (lf 16577454263) (lf 16577454263)) (lf 136355549855912) (lf 6715317483540607893520) (lf 141301337702414)) (node (node (lf 2105521) (lf 1098968476816916516) (lf 2105521) (lf 2105521)) (lf 9150697582724241866934) (lf 7379535384781250838556) (lf 111061479833674)))) (node (node (node (node (lf 2483200005) (lf 141303753916526) (lf 2483200005) (lf 2483200005)) (node (lf 129207314784459) (lf 9224480012531250675748) (lf 129207314784459) (lf 129207314784459)) (lf 9372081034555501134010) (lf 9297933719155262193694)) (node (node (lf 33537051025429) (lf 134148203790344) (lf 33537051025429) (lf 33537051025429)) (lf 1098999269854716114) (lf 3359007) (lf 7896134300734210031662)) (node (node (lf 846773498580074636) (lf 945846087204503566) (lf 846773498580074636) (lf 846773498580074636)) (lf 6376087583) (lf 3514795) (lf 9372081009808703979598)) (node (node (lf 137451705696443) (lf 134148203790356) (lf 137451705696443) (lf 137451705696443)) (lf 69826438094895) (lf 8043618164838932889616) (lf 945844442769276954))) (node (node (node (lf 94568470151309) (lf 1342291976) (lf 94568470151309) (lf 94568470151309)) (node (lf 990906280989769868) (lf 1098989367538040870) (lf 990906280989769868) (lf 990906280989769868)) (lf 115457138711704186634616894) (lf 8043618172535514284062)) (node (node (lf 1318945) (lf 76969169502220) (lf 1318945) (lf 1318945)) (lf 8120901705) (lf 3244331) (lf 8043618184630142189620)) (node (node (lf 7583703081) (lf 7382384654) (lf 7583703081) (lf 7583703081)) (lf 1827037) (lf 3252619) (lf 17247141896)) (node (node (lf 16980091061) (lf 9076536759274302636058) (lf 16980091061) (lf 16980091061)) (lf 8389599349) (lf 9372026936926361485336) (lf 10805428262))) (node (node (node (lf 82209907429036952849055752) (lf 134148203380744) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7583965263) (lf 134148203790386) (lf 7583965263) (lf 7583965263)) (lf 3195139) (lf 9372026940224896368670)) (node (node (lf 99517413531813) (lf 693631315676971020) (lf 99517413531813) (lf 99517413531813)) (lf 122610245066907) (lf 3522881) (lf 9372062982216054931510)) (node (node (lf 134702591025317) (lf 134148204101646) (lf 134702591025317) (lf 134702591025317)) (lf 1990891) (lf 3506557) (lf 1157562552583929868)) (node (node (lf 499761) (lf 909817289648685092) (lf 499761) (lf 499761)) (lf 69827109511223) (lf 9371657643955939688476) (lf 111061479538758))) (node (node (node (lf 84628054252200188107194376) (lf 4697931784) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 185823505580115) (lf 1126035154961088582) (lf 185823505580115) (lf 185823505580115)) (lf 3244303) (lf 9298140892434703007788)) (node (node (lf 163831125229612) (lf 945832894810177548) (lf 163831125229612) (lf 163831125229612)) (lf 8389369941) (lf 3490125) (lf 9371927876426256826426)) (node (node (lf 3825639449) (lf 1125990074983677972) (lf 3825639449) (lf 3825639449)) (lf 16846250187) (lf 8043483056850111528976) (lf 134151224066062)) (node (node (lf 1671368) (lf 90167201808420) (lf 1671368) (lf 1671368)) (lf 113643749955258445950812216) (lf 8855274910680699322396) (lf 1157560357721391178)))) (node (node (node (node (lf 22541666230281) (lf 1126035157578367094) (lf 22541666230281) (lf 22541666230281)) (node (lf 128656686547147) (lf 7248166950) (lf 128656686547147) (lf 128656686547147)) (lf 9372076526007534436538) (lf 8043564129339985739806)) (node (node (lf 85837127663781805736280076) (lf 111058056986632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 65426781003847) (lf 3522847) (lf 9298086850338686091310)) (node (node (lf 7449468943) (lf 1107975676205760526) (lf 7449468943) (lf 7449468943)) (lf 14967070927) (lf 3211631) (lf 9372026971011221946454)) (node (node (lf 4094124077) (lf 1098989367538040852) (lf 4094124077) (lf 4094124077)) (lf 62129856946257) (lf 9371927853336512643088) (lf 88521021702170))) (node (node (node (lf 25840603766799) (lf 4697735176) (lf 25840603766799) (lf 25840603766799)) (node (lf 43435743043599) (lf 1108000964973576230) (lf 43435743043599) (lf 43435743043599)) (lf 1153061709118423230) (lf 9371783745845017919518)) (node (node (lf 270353) (lf 1107962482066046988) (lf 270353) (lf 270353)) (lf 14564384969) (lf 3391789) (lf 9297996782744185028662)) (node (node (lf 16174686381) (lf 7248330766) (lf 16174686381) (lf 16174686381)) (lf 1826977) (lf 3449251) (lf 115459526115336)) (node (node (lf 4228341807) (lf 84669643407386) (lf 4228341807) (lf 4228341807)) (lf 8389566517) (lf 6641539521041959993372) (lf 137449758998566))) (node (node (node (lf 15944596496389) (lf 84669777526792) (lf 15944596496389) (lf 15944596496389)) (node (lf 7583965257) (lf 115455969345586) (lf 7583965257) (lf 7583965257)) (lf 3285391) (lf 9372026945722454507560)) (node (node (lf 1324087980348211239) (lf 7748371178268217606156) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 120410684874907) (lf 3260743) (lf 9298077849736501100602)) (node (node (lf 134153036562613) (lf 1126035154961088526) (lf 134153036562613) (lf 134153036562613)) (lf 958501) (lf 3441023) (lf 10804838414)) (node (node (lf 2105535) (lf 1098968476816818212) (lf 2105535) (lf 2105535)) (lf 140204444672183) (lf 8043555121041219354652) (lf 10805428294))) (node (node (node (lf 50029859676187) (lf 7382286344) (lf 50029859676187) (lf 50029859676187)) (lf 133055269994707) (lf 3490065) (lf 7600878309163263246382)) (node (node (lf 1417261) (lf 2550300686) (lf 1417261) (lf 1417261)) (lf 14832853205) (lf 3277139) (lf 9372062984415078187066)) (node (node (lf 8120639513) (lf 7248068628) (lf 8120639513) (lf 8120639513)) (lf 7584194605) (lf 6862900443329807499280) (lf 10804936724)) (node (node (lf 179226167279687) (lf 909817292064899108) (lf 179226167279687) (lf 179226167279687)) (lf 16712130777) (lf 8043681221830785957916) (lf 1098993768604794962)))) (node (node (node (node (lf 42333143965709) (lf 76969169485832) (lf 42333143965709) (lf 42333143965709)) (node (lf 59928551710733) (lf 111055641034790) (lf 59928551710733) (lf 59928551710733)) (lf 114852675792889672658288700) (lf 6862999530218191224862)) (node (node (lf 1302559) (lf 7382859784) (lf 1302559) (lf 1302559)) (lf 16577650899) (lf 3260711) (lf 9298140893534214635566)) (node (node (lf 1441967) (lf 115454224154638) (lf 1441967) (lf 1441967)) (lf 14966972575) (lf 3342703) (lf 9372081028500401651824)) (node (node (lf 8389107765) (lf 134148204118036) (lf 8389107765) (lf 8389107765)) (lf 140753663295664) (lf 6862891440528599253016) (lf 90170758578212))) (node (node (node (lf 1216014783430656015) (lf 137447140868104) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 100949364644900102929465358) (lf 137447141638182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1056893) (lf 9371873817837565493278)) (node (node (lf 1319057) (lf 76969169551372) (lf 1319057) (lf 1319057)) (lf 67626072694859) (lf 3277107) (lf 9150512902146787754038)) (node (node (lf 168228903354419) (lf 945866977925742606) (lf 168228903354419) (lf 168228903354419)) (lf 1777873) (lf 3187075) (lf 725164211797442572)) (node (node (lf 8523341879) (lf 7748542322750639390746) (lf 8523341879) (lf 8523341879)) (lf 139104933028021) (lf 7526983236581629083676) (lf 141300800766002))) (node (node (node (lf 46732801122309) (lf 909817289648668680) (lf 46732801122309) (lf 46732801122309)) (node (lf 14027448521) (lf 134148204101682) (lf 14027448521) (lf 14027448521)) (lf 3350935) (lf 9371765739143089799212)) (node (node (lf 1384489) (lf 76973062012940) (lf 1384489) (lf 1384489)) (lf 8191345281055680184474) (lf 3457353) (lf 9371873833230728282170)) (node (node (lf 1499191) (lf 90163309215764) (lf 1499191) (lf 1499191)) (lf 16712081577) (lf 6346364587667236257808) (lf 10805100558)) (node (node (lf 2105533) (lf 909817289648783396) (lf 2105533) (lf 2105533)) (lf 140204310192311) (lf 7600842270470639566876) (lf 141303753916486))) (node (node (node (lf 120409073885339) (lf 4698030088) (lf 120409073885339) (lf 120409073885339)) (lf 64327135158293) (lf 3473689) (lf 7527109347266800336942)) (node (node (lf 7315234829) (lf 135247849226254) (lf 7315234829) (lf 7315234829)) (lf 16980353237) (lf 3424597) (lf 8855401038958056620110)) (node (node (lf 1531963) (lf 137447141064724) (lf 1531963) (lf 1531963)) (lf 8389501005) (lf 6862963493724590800912) (lf 10805411860)) (node (node (lf 1712329) (lf 9224317882944665042980) (lf 1712329) (lf 1712329)) (lf 69827377979451) (lf 9298140883638609985564) (lf 17247879276))))) (node (node (node (node (node (lf 2483101701) (lf 141304022384748) (lf 2483101701) (lf 2483101701)) (node (lf 181425459019851) (lf 1107975676206366756) (lf 181425459019851) (lf 181425459019851)) (lf 140204713140459) (lf 6420241643651337650206)) (node (node (lf 119859250970779) (lf 115454224416776) (lf 119859250970779) (lf 119859250970779)) (lf 16443416787) (lf 3391773) (lf 9297996778346138517550)) (node (node (lf 96768634421388) (lf 90163309215758) (lf 96768634421388) (lf 96768634421388)) (lf 6376087639) (lf 3440993) (lf 9371927887421373104206)) (node (node (lf 67623924949019) (lf 111055641034772) (lf 67623924949019) (lf 67623924949019)) (lf 69826572574799) (lf 9371720687753653223440) (lf 88521021374490))) (node (node (node (lf 9887797121271134789636) (lf 76973196017672) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 13758980237) (lf 945866977925742630) (lf 13758980237) (lf 13758980237)) (lf 2089087) (lf 7600896314765679738910)) (node (node (lf 10551960982613844549646) (lf 693631310173945868) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 5973401625) (lf 3506473) (lf 9372080992216517935150)) (node (node (lf 3288702993) (lf 137447141064718) (lf 3288702993) (lf 3288702993)) (lf 1056857) (lf 3482023) (lf 141296639508488)) (node (node (lf 16980091067) (lf 7453223280784909303834) (lf 16980091067) (lf 16980091067)) (lf 16577880275) (lf 6862999526919656341528) (lf 111061479538726))) (node (node (node (lf 44531361898509) (lf 111055640625160) (lf 44531361898509) (lf 44531361898509)) (node (lf 14899871951) (lf 115454224416818) (lf 14899871951) (lf 14899871951)) (lf 2105593) (lf 9298140884738121613342)) (node (node (lf 3020201989) (lf 1107962482066096140) (lf 3020201989) (lf 3020201989)) (lf 138003542139091) (lf 3440961) (lf 9150666024534118629430)) (node (node (lf 64324987412517) (lf 115455969345550) (lf 64324987412517) (lf 64324987412517)) (lf 9445732885817342951584) (lf 3416479) (lf 141296640294924)) (node (node (lf 17114325151) (lf 1107970178648227866) (lf 17114325151) (lf 17114325151)) (lf 1117027414004367540) (lf 8855148809891132719132) (lf 141303753916466))) (node (node (node (lf 117659959279768) (lf 1107975676205760520) (lf 117659959279768) (lf 117659959279768)) (node (lf 14027399313) (lf 7382859846) (lf 14027399313) (lf 14027399313)) (lf 3547567) (lf 7896134299634698403884)) (node (node (lf 12416524453) (lf 76973062111244) (lf 12416524453) (lf 12416524453)) (lf 8389369947) (lf 3342667) (lf 8855419042361449857082)) (node (node (lf 135252682408119) (lf 90167335747604) (lf 135252682408119) (lf 135252682408119)) (lf 131956832010408) (lf 6862891436130552741904) (lf 17247862798)) (node (node (lf 2105505) (lf 1107975676205875236) (lf 2105505) (lf 2105505)) (lf 9372063017957162926262) (lf 7527109337371195686940) (lf 141300801060938)))) (node (node (node (node (lf 22541129293829) (lf 141304022384750) (lf 22541129293829) (lf 22541129293829)) (node (lf 129207314800843) (lf 4698030118) (lf 129207314800843) (lf 129207314800843)) (lf 9372081034555501002938) (lf 6715398556030482104350)) (node (node (lf 51129237069845) (lf 135247849635848) (lf 51129237069845) (lf 51129237069845)) (lf 1761367) (lf 3408159) (lf 8043708253324154880046)) (node (node (lf 3288719399) (lf 90167201529870) (lf 3288719399) (lf 3288719399)) (lf 8523604055) (lf 3539297) (lf 9372026969911710318676)) (node (node (lf 1126004373065261210) (lf 135247849635860) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1648379043718479918) (lf 9297996761853464100880) (lf 1157540563290570778))) (node (node (node (lf 112160656195725) (lf 90162369511432) (lf 112160656195725) (lf 112160656195725)) (node (lf 1695823) (lf 115455969345574) (lf 1695823) (lf 1695823)) (lf 115457138711704186097745982) (lf 8855274911780210950174)) (node (node (lf 270367) (lf 76970511679500) (lf 270367) (lf 270367)) (lf 5973286937) (lf 3260715) (lf 9150422829054728552500)) (node (node (lf 7583703057) (lf 134148203626510) (lf 7583703057) (lf 7583703057)) (lf 1827033) (lf 3375481) (lf 88521021014024)) (node (node (lf 12684992669) (lf 9224110711864247484442) (lf 12684992669) (lf 12684992669)) (lf 68727597867093) (lf 6198817663272125448220) (lf 17247879206))) (node (node (node (lf 936845490254913676) (lf 135247849226248) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 5436465169) (lf 137447141326898) (lf 5436465169) (lf 5436465169)) (lf 3219847) (lf 9372080983420424912926)) (node (node (lf 11544101029) (lf 738667307253137420) (lf 11544101029) (lf 11544101029)) (lf 138003676356811) (lf 3547567) (lf 9372080996614564446262)) (node (node (lf 134702859460773) (lf 134148204118030) (lf 134702859460773) (lf 134702859460773)) (lf 16242262246) (lf 3539325) (lf 10804690958)) (node (node (lf 96718788214909369626001440) (lf 945846087204519972) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 66528440148023) (lf 6862945485923151052828) (lf 141300800766022))) (node (node (node (lf 118759605141657) (lf 111055640772616) (lf 118759605141657) (lf 118759605141657)) (node (lf 185823505596499) (lf 111058057265226) (lf 185823505596499) (lf 185823505596499)) (lf 3293455) (lf 9372026947921477763116)) (node (node (lf 19998818348) (lf 1107962482066817036) (lf 19998818348) (lf 19998818348)) (lf 6241820701) (lf 3359055) (lf 9150666026733141884986)) (node (node (lf 8120639541) (lf 4697931796) (lf 8120639541) (lf 8120639541)) (lf 16779141322) (lf 8855139796094808195088) (lf 141303753916430)) (node (node (lf 1736904) (lf 90167336026148) (lf 1736904) (lf 1736904)) (lf 13872528070710259286072) (lf 9150422815860589019164) (lf 1157562556744679498)))) (node (node (node (node (lf 40133852274697) (lf 1157562559697469558) (lf 40133852274697) (lf 40133852274697)) (node (lf 128657491853515) (lf 7382384678) (lf 128657491853515) (lf 128657491853515)) (lf 2072701) (lf 8855220868584682405918)) (node (node (lf 85837127663781805736230924) (lf 1098989367538040840) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16577667287) (lf 3309861) (lf 9371873826633658515502)) (node (node (lf 61026049777679) (lf 3355754510) (lf 61026049777679) (lf 61026049777679)) (lf 14967038159) (lf 3244399) (lf 9298239996915272777818)) (node (node (lf 4094124061) (lf 1107996566926999572) (lf 4094124061) (lf 4094124061)) (lf 62129856946225) (lf 9372026932528314974224) (lf 141297579835418))) (node (node (node (lf 43432789811215) (lf 115454223958024) (lf 43432789811215) (lf 43432789811215)) (node (lf 61028197556239) (lf 7382859814) (lf 61028197556239) (lf 61028197556239)) (lf 1153061708849987774) (lf 8043681222930297585694)) (node (node (lf 1319071) (lf 693631310173995020) (lf 1319071) (lf 1319071)) (lf 14564368585) (lf 3506477) (lf 9371846809433940754486)) (node (node (lf 11879653521) (lf 7382548494) (lf 11879653521) (lf 11879653521)) (lf 1810641) (lf 3473785) (lf 10805428232)) (node (node (lf 4228341791) (lf 1098962979258679322) (lf 4228341791) (lf 4228341791)) (lf 68727329169461) (lf 6715326497336932417564) (lf 141304022384678))) (node (node (node (lf 29139004497941) (lf 90162503909384) (lf 29139004497941) (lf 29139004497941)) (node (lf 5436416017) (lf 115456103563314) (lf 5436416017) (lf 5436416017)) (lf 3293443) (lf 7600842279266732589100)) (node (node (lf 161631296618535) (lf 9076536751577721241612) (lf 161631296618535) (lf 161631296618535)) (lf 138003407855771) (lf 3293511) (lf 8043708259921224646714)) (node (node (lf 134152768102564) (lf 738675003700232212) (lf 134152768102564) (lf 134152768102564)) (lf 2023655) (lf 3506559) (lf 17247289358)) (node (node (lf 1548473) (lf 1107975676205776932) (lf 1548473) (lf 1548473)) (lf 136905775308983) (lf 9297933718055750565916) (lf 17247879238))) (node (node (node (lf 50031738724379) (lf 134148203528200) (lf 50031738724379) (lf 50031738724379)) (lf 133055538430163) (lf 3522833) (lf 7896026214343152943150)) (node (node (lf 7315267629) (lf 4697784334) (lf 7315267629) (lf 7315267629)) (lf 14832853197) (lf 3293523) (lf 9372026963314640552008)) (node (node (lf 16711622839) (lf 7382286356) (lf 16711622839) (lf 16711622839)) (lf 68727060930637) (lf 8043492064049366286352) (lf 10805100564)) (node (node (lf 179226167328839) (lf 9076707901557701165092) (lf 179226167328839) (lf 179226167328839)) (lf 9445854497302812229816) (lf 8043735265026314502172) (lf 1157559258746617938)))) (node (node (node (node (lf 42334217707533) (lf 76970511663112) (lf 42334217707533) (lf 42334217707533)) (node (lf 12249052440094493458444) (lf 7248330790) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 114852675792889672121417788) (lf 8043591150937750011934)) (node (node (lf 34636696870927) (lf 134148204118024) (lf 34636696870927) (lf 34636696870927)) (lf 16577716439) (lf 3309863) (lf 9371927869829187059758)) (node (node (lf 12752126127) (lf 7248068622) (lf 12752126127) (lf 12752126127)) (lf 17114587295) (lf 3375473) (lf 10805583892)) (node (node (lf 4094009373) (lf 135247849963540) (lf 4094009373) (lf 4094009373)) (lf 16577896691) (lf 8043483061248158040088) (lf 1125990077601628196))) (node (node (node (lf 1216014783430770703) (lf 90162369560584) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 122059751022794) (lf 134148204118054) (lf 122059751022794) (lf 122059751022794)) (lf 1056889) (lf 8043735266125826129950)) (node (node (lf 1351717) (lf 76970511728652) (lf 1351717) (lf 1351717)) (lf 50033349713947) (lf 3309875) (lf 9371900852629469298742)) (node (node (lf 168229171789875) (lf 111057922768910) (lf 168229171789875) (lf 168229171789875)) (lf 2105561) (lf 3219847) (lf 738678858970333196)) (node (node (lf 4228243487) (lf 909811794372542490) (lf 4228243487) (lf 4228243487)) (lf 136905641074869) (lf 7600770212876601507868) (lf 10805411890))) (node (node (node (lf 14429708441) (lf 945846087204503560) (lf 14429708441) (lf 14429708441)) (node (lf 14027432137) (lf 135247849947186) (lf 14027432137) (lf 14027432137)) (lf 3416479) (lf 8043618180232095678508)) (node (node (lf 22542605918217) (lf 1098955282677284876) (lf 22542605918217) (lf 22542605918217)) (lf 9224371956933029675162) (lf 3162443) (lf 8043735281518988918842)) (node (node (lf 31339772796967) (lf 90164651393044) (lf 31339772796967) (lf 31339772796967)) (lf 16174882985) (lf 6862873421732043227152) (lf 17247551502)) (node (node (lf 1515681) (lf 945846087204618276) (lf 1515681) (lf 1515681)) (lf 9372063017957968363734) (lf 6862999529118679597084) (lf 137449758998598))) (node (node (node (lf 102265185861787) (lf 111055640870920) (lf 102265185861787) (lf 102265185861787)) (lf 102762974726248130400632852) (lf 3490073) (lf 7600896323561772761134)) (node (node (lf 90673421238059478307602444) (lf 137447140917262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14832803997) (lf 3539291) (lf 9150548944137946316878)) (node (node (lf 4094124083) (lf 4698030100) (lf 4094124083) (lf 4094124083)) (lf 8389500973) (lf 7527046280379342618640) (lf 137449758998548)) (node (node (lf 1777865) (lf 90167336337444) (lf 1777865) (lf 1777865)) (lf 68727731871803) (lf 9371927859933582409756) (lf 134151224066156))))))
set_option maxRecDepth 524288 in
private def p15608 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11cc3b18463044e14240d082f106551376059806d009a11ec29a8470896b0b0c38c424f888611241a181e503ce01442cb8333049e094c38481a1044e0902246c1150f5d11fe286847e88ef1e9408987d6812f068c04b439b87622b8a1b5c47b0a6a141a176c46308e50ab62a9848c84ab111c2228443073e0f7c1f083c5051e05740a1826b154204f2094c7c1100607840ea812884a30cac1f887410a0d0886224844706d5073623384768343110c22286fb08921be40f281d502361a2c1b88ad4825b10e429883f082531eac0b38163005103fe2318524805707840ee83ab02b500a62248447088a110c21c86cf0d921b3401586b704aa0ab4014865d02520de41cd852308c2136c0fd80ff0032110c56c85a900561adc1a181e703ca005c029858a81ff110c22486c900561adc12a84470d9a111436780290cba0de421c81290736148422f84b5025a20041d886a9034207840ee80ff02a302fc0ad4029888604b422386cd0056111436781e103ba00a41d886a902b6112422380cd06d500a622184470d9a2b642d48175025a1124364802b0d6e0ab412a84450d9e10e440083f106ee14dc35c846309ba07ec2218ad90b5200ac35b80170052162a096c44308921b2422386cd00561adc1568255088a1b3c21c833f03ce07841d5812d0cba04a41bc839b0a4611842998adf07e104b62238445089200ac1b1834b078a0dac0f081dd02a100ae22184490d9200ac35c8251088a1b3c1bb82f1088e1b3421c81e103ba0bb400c822109d213ac22f84630a42152c1cd81cd025204b4210865d0ca20eac1d886a9019a056a176c44300561ae41a181e703ca014c2f1858a805700ac176880103d6110c2238445067e0ccc1e1839f0746200c3f887d305420a5436242ed8886111c36684450d9e0ebc0f586be8057110c22486c9088a1b3c1bc865d15ce111c3668439067e0ce40f381e103ba07ac35f83af05520bb41f8853108be13ec140806f0b52016401545e38886112436484450d9e0ddc3a3801d15ae178a573c443088e1b3419f81e703c22b7e0ba8ade95cb04bc12c839a95c70674210402b8bc600ac04d4ae183460bcc1f884210a62151e2a3854495bf01bc2d440298686079c0f2802900a51206233848095bb03341b24adb902606143e24ad9867e079c0f0806e95af0ce40f381dd01352a661d48a9895ab1ff408987aa89eb000427a851908a52a66222844308160b5c1d944a189422a640fa4ad3857a09b2568c44306360d1a567c131019a03a2566c333048d02ae0ea83330155026605c80988f430cac3d0850695970cac21685510a052b2626881f482a303340a84ac7856e0a32562c2f505ee07c2561c3a507c12b0626281ce896712cc54c81f2957f044406b43e7873e0f821f1c3e306960f9a55ec3a507bd2aee233850e8f430fbc3a0c4610a65142e2a384fa88cb1194285832a89db068425bc2f1070603fc11084b70a1a13b22a8c5530aa11cfe3a0873f03d11e7e3cf87a103d106a61d2834e82a703340d48152957328641a88a14956f0d445014ab58a3212ba4b0c00512c11e4e101879301e12ace01f84d3156314b4236444f83e6134422784e1040515062a38486899311041cc81cf0a4a149c264453d874e09e2279c4f30a3f14b42a044ef8a3e154c27745118a7a1442557c79304092aa6113802e951f044454780ee954f07940ea811a89af140426b4483822203ca03dc00900f60004542848288bb117425944598962115e000845908ad2a96103879301e52a7622e84a0953712840fb8a9988ba1362235c53f08d52a5e54c80da951b058c54b87d8950f1124223836306ca07e406e81f301ae135c280849e8ecf134429f84f089c714b427143b3888a110c3b383b3151a10423ecc16302810ece1d98767154a0e843ec4a7f844e07c23ecc7c506a21f021d9c767088a110c1d9834b153501ee045807a8d8f0ec41d786c3827e2a8413646c18a0213da1d9ca9d154e0e841d283b314fd1156224844708861b3436383870d790ece55483b3100207540f0816710221124222833f06660a843ec82950d820dc436143b3955207540f081670572112422383b308aa12745434aad81ba0362555c11301dd0ece2238445097a13d409e83b304d92aa60b1881106a2200a553c767154b11142218a9a954709bc0a08aa189ee140425f4a9f822e036a54ec767088a110c1d48a9b951a1032365c80d04661f721d9c3b3076e1b2a54cc499089e12e40a04a9781b629e425c4a95827a12e4227849901b111a629e84689527146425e4a8b8002138c542c52d08a11fae1ab880c8d4b0f44352470b879e1c2a3c9c4b109cb14042724767888a110c1a6836d151a103c3f582b9150a1e4c3fe8767040e139422c84b11516060c3e04767846e1d9a548c1f715061382542c7eb06720ccc16e81d503ca046c1a68447088a2a141a88a9110152a1615c834902262a4c22784990892111c54280d6952712ac27080ef040a1124222837b07061a823f5c33906660b741a687e3088e11141a887eb15230a1c1e14a819502202a547c4ab089e126406b4a8d83ba07540c54a8b94ea1ff2544c4b101e52a1e06c8a8581ba0d92541c53f09a112b629684ac95030d443fe4a7f8fee0d443f84a7d83ea07e41b14a7b895629e629f849894ef08cc0fb4a75822603ca539c11301b5) (q (ReplayFast.packedGroup 6 0x7840ea82a102ce091c090848d079e1f743d987c70ff2203411d868d0cea1a5c34982910526057c0b0807d07de0fe4299842d0a6a15522c3c7e10b0e205a2a4c449088a1bf438083790ccd06463d2823b0f5d05ae2c585490fad01f622281e702221a54223869308861a5c2248691087207740ea881707fa0fec33f84830d1e064403e84ab0bba14fc24c8a9f075a05ac1b88ae08b531124222869106f21a52246c1110919165e0fb8a830955162e11b823b0f9d161e14a87fa8aa71f5c14a87f28a9308d43f3452d88921114015871707fa1b9a262c4450886131425286e507f61b8a28bc52d0a2d151654582068a4b10a4291c03909e70dc401544c5888a110c26286e089d70d443fb44e98a5a145c1c844b788ae127a0f3c35703cd12d635d83cd0dfd115600080f3095a1142202c3cd1545079e221834b069211140f3840b057210340be81e503c2075408c87570ede0ecc54c82d90eca1d8c25a81670eb61dac0b18aa3022613a41e58454843f1014279826e83cf0d5c275852303ba07540c681e502361dc43b581e102ce11ec0f387c7030a12dc29241e7867e0ccc21483cf043e079a29bc38b0892110c36c83890db914c60fb85278002134429f844c896f07540f081670892111422186890d0e1a0c33983fb0d02082433e8377096d14962248447088619fc34486850d0619cc1e683871019148e0ee81d50322110c0f287710ed6047c3a9835703121d5c3b7811308521a22290c53f159113ae3b1835709d5145634183fd0d41118622284430d2e1a541fe83fb15490f3e223844308c20f3c1e683cb0ced0f3e221844708c200a41e7869a89fb14fc28a44fb9536036a275c1e503aa1dc425a876b0ede047c214847b09d3110c2438696898f204423187f8898b1c441fe8712896f1eac40181630f81129620083ff007111e6161870707fa1c12161c44508861b5c36e83fb0db5079e22180390d3e0ffc34440ab8cb20e1c32b405f888619ac1a18201067208b422486650cd2195c1c484a4807707940ea811f04020ce419981dd03220b8402f803b0cfe1b5c08a82c28077080419c833305c2079c0558237058618b401d868080bf080419c833305c2079c05584450886123c08a823708f21a5c34a868f07fa017a25ac34306660912252c74b043a1ff2250c65f07fa19b224acaaf01e10e2e1c6838b00550b0e3cb82c3101d123e3cb8189101d121e119875e88f7044c3ab44798892110c31e86390712184a236c03f00022a142364475816201640b8806c88cf0e3c10184e50a35118633d86a50d31117e0b1818501b60ebe53d80ec84bf097c17b8346873311041cc417b888a05ec1de83f6813702e404d439b8346107a1b5c2b5062e09741a342a982ea0ac4195836b00d10a961d2840c84ab08b40f64221894203620e5c3a7039505ce0b980e2843f0b5415040398442110c22282390b321c3410f8aa7088a110c38686a700721daa129c50d08e9087e222844300562a9c10f422186862b32025c12f04b2012a10fc38b0d4d072e223844306ae0f7a074c0e906c904b61cf812586ae0d3a035c39f04aa09ec1e14021804217fc2f980790b990086010863500ea1bb2030c1eb0785013e027818903061f2a02fc0790f35014e2338494809f1e6c0c28784804301dc0398648803f007c2b980210b0d007e00e801f0bb100ae22484430672079c0ee81250056026c300404983c207740aa40458a92118427e8280805701240928449088607940f081dd03aa0434337802b008a03ec39f40458056110c224812503ba0794024810d01fa19ba015c44308920124022845f0a8a111438e81a305e6111c38d84390736108401586b080931124221804508be013c387848700c20124221844903ce078419f806f0b5a015c358834303ca049402985970dee088402f80cd003619ba030c44308920d0c0f281e7024a014c2cb84450e3a0bcc0588097003a06840f586f7088611241a181e503ce04940298597067e0784037872d002e16b2027c443089213ec222871d05e6111c38d83af05520a042248443067e079c0f08059009d017e2218449068607940f3812500a6165c19f81e10e4e005c027c06f0b5901262218449068607940f3812500a6165c022845f09d2121c222871d03460bcc0588339066607ac0d0801d04a602543a1821f00e20ecc100874d05c212d2022c4450886112438e81a301620494223871b0686079c0f284790a6201143588ad90b5a0ac40ba806b00d20164029870f0b2e005400b86550dee012405f80cd0cde006c09381eb0342094c25b4049887207840ee815b07560fc2022c4c5091e11e4222844308921c740d180b1024a111c38d84390686079c0f2816f08f616b40968323054a1c5402f80610c9a00a40dd81cf009e165c02484490886072c02280a700be1932024c4430892111c38d812d054a1c54191847908f616b40b784c5091e111438e81a30162049421c805f00c2193401481bb039e029c0248726825b110c22484470e3605bc222871d076204b223dc16f01620ac402b806888e7149c25243e7888e110c1f34463888e111414383a307850bc629a847a849f131c0e74125824a08e61a181e703ca0142092c343049e2b3422184490b2e111c38d8ad90b5a0ac40598019088a1c7421c8709154e1a8c01c81250ed61d7c02582390466) (ReplayFast.packedGroup 6 0x121c3b540e980fa112422381e503c203a211cc3cf0f661f7436585428157035c3d7405f86860ccc120802903ca0754055811f0ed605ac11c805f0dca00c2014c7a90fc6112422281e503ba07543b18119022200a43f7818d0f7a061434183710d0d00a612487bd0f521d8c08881e503aa04641a1833303c20d343f382450052059c3e7858b091d09263de87630f5204440f281d502320d0c19981e10fce0914014815d02ce09240be82a4805301f4223844300522b0c3f640298892058c2998029070e19e237dc6eb00e617f234ec185049102ae1a1833303ca0754122811f01551a5601c8449088a1a7434a46f980560ddc01c46f785aa085a31ac3fb0c69121e29b84868ddb089c10a437b86f60de436a46e584361dac246841087df0ccc19f82a107de131440746e3891a1daa370c429101513ee0b184fa8dbb000c22c45218a422a2232cc0dd0cb1104620882028a0307740ea82a50a02062a28cc3a90a31145622484450a2919fe222852d071219fc34046a18a8e116a33fc3890cfd1a761c386a08cff0ff434e466b8f6e205c0b187ca890f19fc2248443090e1a22334c7f908521fea243c3870d050ee61d283a70772203a23bc237090d118623b847b08c2150c3db447b822a11ea23bc47708c21f82055c449088602aa1c5c00308ad02ae1c580ab0cb50e2e1c58449088619a41c4866a85c30bd417046d9835e042236bc3a905ae09da293c52703e51b3e0fc83668d9b08cc10146c9822608cc1c046c5819e034407a81430d251afe0c18a8c8d7b0c6c11f40d58226035235dc2370d7304541c046b7883a1ac62a38ac08cf7057433d451781d604fa233c51709c612b411b811508ce03ba354c45901e11a9e07e80090d351a9614782d70cf9180607a86008d471e3c3c681e889df13bc1cc469f87420f04209424381ba090a24ec163027903560b180d5093612742568a9301de141c09e469b88b203ba121c0d1019e050c07a813d048603ba09ac135073919660a180d08bff19642ff4699852a07d20a6c0e7029a0342286c4b1097e1432165ca8b0a4e0b2a208c41109cd119e101837b071d0e06233837307020e3c077845d0a390b2e1198a770596081a34bca9308a5069e20a840b034e10920bbc17707ed141611a85048d2703c4347c243027d1a36102821b03e119be139828f0cdd141628281f28d17060c3ec42cb85720a3c33e42c7858e0b2c1a34685850e07c233ec3a904f119ee0a1813c8cef0d444894673889a13e4135827b089a1364337c1f503f207ba336c4f504d5119e101846709ce0dd4208c45d01dd103e208834d081d199e1198a7709a6138c32c82028ccb045407745f384660a5432c85f28cbb124c0e746598436178a06dc11101b5195e1a889d48cab07bc0f682b305f60d1a328c1f904f607ba31ec2b90409184e08880ee8c03037406745ff846a17ce54882028bc707b40f881f904f617660fa876704d5155622b84bf027914fe22684e7040514d6002844c84c7098c028422b845607c2290c00508ad009602180248a1f060c268450d8306142609f80f10a0f050c07a80d28a0b080c267c1f9043607b2261c521015d0aa610e8202816702cc1544475855611d21cdc43d0735025e058809687e310fc1f8409581620252049c0b1012510b621d842c885f10ec21743ed887e0fb2026c0b5009901b6059806c80d302cc034441d887a1072210c43d0841107e21e841e8917133c24544938a1a124a226c4c30899130626184c089b714d426d432b8a1e0caa281c5090655132e283832a88b71414195444b8a060caa0e7c4cb039d00062258000889b116c00040af889a0002052c0af0149029e05780a68a030db42aa404b816a012a27bc44115c905e60bc8ace82a705e40a94051817a01421cec449073901be05d806e884b11142124437888610da1fbc44707ed10d622184348847111421143e780fa0f9a251c535094513460a0824301e113360e7832b1576133225ec1cf099e1332124c14101e6090e55a84bc824709241988242823b04740e8812286970ccc1a18247101a1dac0b5834a89330d2c1c583ce887317643d743b980fa112422387af0f861fcc3f382bd07720a3c13784f10a7e134453e43b980fa1124223844307be0f8c1cf815d06ca202c06e80d9093e1264280853f09ee12e413683b902790d2e1a58447088610e223cc16b04661d8a229c45300010a96222844305490b0e16184a5088a110c23c45d98f86058c40645ad808600f22aac44508860b641d2840a8aa705f454b454380fa2a1a247c07d088e110c1f083df08df057414784fa83cf1404237407d80fa079a1a5c44708860d2c385802886970f2c1e886bc80fb01f41a58349088a110c0ee81d5081a102c16b818a83cf079c24683330686091c0f281d5023201f41a48445088607840ee818d091e150c0b586970d2a19fc1fe83570aa6205a247c1dd03aa06340f3848d06660d0c12381e5023211242238443009e19fc34186850d12123c1c383cd0fd5123e0f3848d0322036c24c853f0956123c3f0823b101d123e2aa848f031208ec3c44555891a03ca228c4510001154e0b385328a870b5410c45338cea111c2218697079a1a4a28cc44508860b4c20544b58a32150a1d9c2d9076510e625a870287df154c406407d86ae079c223844308720d0c19f833303ca))) (q (q (ReplayFast.packedGroup 6 0x6ba011c0b1016a008a1a5c115071d0d1e144828b00c50d0e10b825b04310cfe11b854486730d3413c41e9844e084a0d3c36d034d056612d83a902b20ea433e81e904ed0cce14181ee865302f405c802e862f0a8403343158fa20b543c3431381260bde05282ad09090bd6178824e85b7068c20e410b87e60da2083c10703b2042a16bc2350a610b1e097825907310b0e01a81bf014d0ade0ba83ec856b089c0f641018202040c01c42a5881e10541d0842484bf07c410b81ed056e0c5417a825d00c504a61898128849b1a8420e42498606026a11ec2bd04dd08e60d580d2841f0c6c21a420985a619f2094c2b5025106360c6807e83d30acc18b806283c30b4c10b41af835e02620eec325064e0ca41fe81b90d6d075e14e83a704e905be0b783b107d907560d8842282b30bdc17d8276826700cc017813300a100a6014865482af00a416341298052097a055c02906d5018e0148346807300a40f4402b82b2075c0ab4029805600e41d080630f8a00a41b685011022202c22284430f620ecc08981630aa6103a031c351005600a41b685010a320cfc19981e103aa200c56a8aa702ce0a841e7405f87a20e4201cc02900560db4222844303ba0754205840d05b2062a015c0ab007200ac1b8806300be02ac1cf812880bf07740ea818d00bd079615c822f0431017e05580390056017c1b8880080bf017c05580390412079420c81850f81082612687fc83cb02ac22181e503aa082408d87b102261a22104c447088602ac37a83ad007102ae02f8449088a07940ee81d5031a082411c87c1030a092411c805f00c602ac3e08185041e0e7c40081dd03aa063422381e107f61b1c1da81550d5d08e60ee81d5031a017c11e823907fa00a422481e503ba0dfc1be86610da6089c084423d86e208e603180ab04720e7c1a88ada84730a94104c06301560e7c54040ab8156203410483cd079608e4107826900be07740ea818d047a2a8c15c83ee841308e410480ab0ffa111c22281dd03aa06341b886f28473017c0558238841302ac02f8209047306143e1420981562034107805f0892111c0ee81d504120fec0c6823d0dde0f2c2024209889211140ee81d5047102ae02f8029089207740ea84291006063411e818505860fec1b8852d015614dc104837d0da502ae0f281d500be10a440182c306e207740c6811b01550b0e02f823d030a0a960ee81d5031a112422281e504931bc41c4811b0d0d083e031805f054a083c1d183a7058609243fe842910050b0e370881084930a94031820f074e017c11e81850832092211ec23d0f8509260ee81d500c6083c0c683a7054a112422281e503c21bc408d81670d0e1ad41c48438841f0a9403187f10492083a152c06300be00e4152839f074e1fdc20c87f0854b148c094424d8832202a124c39f09d508f621487c6841f19a43f9420b8df6191a076c0750be101f630080ec80c701f403187fd00be07940ee81d50f8206340c2811b090d01f6031805f03ba07543e0818d030a01f207bc6870d120fec340407d8ffa00a403e8445088607940ea811b15aa1a2434383fb069e083c33f406380be018c0ee81d5031a03dc03e8449088e11140f287c3030a082c20c880b078a08f4330824195ba041211ec3710417018c02f87c3030a07740ea818d01ee11140f286630212111402f818508921bc41208227005103de0148449088a09243e1818501ee0a94378837b0416083416186eb0612111422486f1049a00a41008aa70d0e1234277823c854b00a42248379070600ac36983fb041a14b2124c07d069d018e03e834f00be018c12483fb09e5092601c805f00c612940148449088a07740ea818d0de20e1c36d820b04830dcc36a4239831a1bc2031c35100be01f42238445088608e41ef824107860f1413d814300c61f1c0c286c3098d018e03e8443088e0f7c01481e503c20754214806302ce046c24c820b069d08e611c852300be0cfc1998429098e09a4150424180be14944084239888e01f4221806507c102ae28a802a80bf201c05587e100fa1124223836303f2118c11c87fb0f96127c02f84d70b0e07d211cc447089201f41b280dd0f6e03640ae83e70cd5072e07e80ee83430c440e08aca83230e1c1c4841082d70b5c04041198b62182c03b860881d300dc01a841081570d44409406b812a012c176848880c71be40d0405f80fa111c222806a809f062407940498466113a01dc28f02ba0882014c03b01ea00a403e8449088e0d0c19981e503aa0464120804901de12ac5418a7906ca0d8c06e81f901561a5423b804f03e61f4a027c41106ee1a4201dc1e503aa046402f834306660904024803b0fa61d7c0b585a8807707940ea811906860ccc120803b051e00a403e84470886013c1ef83a5077211e4230404f83ca075408c804900760a3c01481e102ce08e201dc0e9019e037401d404988f61b8a01dc1d506860ccc120807d0892111c221833903ba0d8c0fc803b0092013c1f183df039605741d28221031a0b6c26287e0809f112403e844706c607e4014804f02ba0364110849b0fa61d7c23387d6809f07940ea811900520d2c089823880931eac3ab81910a9100ee19f81e503aa0464069833300760a8423180488077018c032834306660904014807d088e110c19c81dd03aa0f8414e83a505b60634043803b009e) (ReplayFast.packedGroup 6 0x159c1e585ed04b204bc05b8069004210ec025830d06fe03dc05680ed081e0b9c4028017070605d415884cd08ca106c29c83f0802f02f405c85670e72005c00a85e506c2173a034c0b9003601d41a281e300d20e742f64069803601d405c806d0bb602f42b3830d06fe0cd40ed833b03a610dc1da83c907060ac403482e70be210941d582b70a5e0ab4161406d83c602d2034c01b06fe02f405c80750ace0964186837a809702e400d8075037e0d342ed401b80360d140f180730176006c2d5806d0dd20ac40ba8127017217ac05e858d016e18b405681db0676078c097825900961bec2118425011e01a40cd819f011a0244356865f09ba005432980cd0209023e05b862d017207041e6802080d3027c12c812f099a073c047847f00d1027e097809e809704bc15881750346012c04fc0a30142073c129847f06e5012e0d182f304b204bc1588175099a0cac04f81cd0096022c059406d824e006c05d85ab017217ac05e858d016e18b407b834103be02b40ed833b02a601b40b8816902da194c35986ad06ba06d4373802104b20c440a8842507ee0d8437d83c90da20bcc15781a082a302ec2d580b90bd602dc31680ad07560efc1de86df0df60bbc155824c824f006c1a281e3088201ce1ce86e680db006c0b9815300da02ec2d580b90bd602f42c680b70c5a03dc05681db0676078c0e78ac1049e094c23f81270a8e128c36881510ca6005423a86df00e6109437d835b05e60e6c07186e7017e09641bc804d0cbe00640864151803605cc0a9806d02a105ce05b862d017207040dd8021036a1aca0a9c0b9003617ac05b862d03b60cec0cd81a30d5a05ec37d4151817616ac05c85eb017a163405681cf024e0d84368412788fe094c15783ce80e70eac1dd86fb05e61072036c0bd0b1a04ac097865306ba1b9a00dc0f7017a02dc05680b905f2049c03981970aee006c1918327064a0aac15382af056218fc32086370c8a01b407f802102a2054c25e812b025e18141af864282a702dc0b883610c0905461a081df016e15642a7842d07920fdc1d583bb076103fe19a81d307a610da036c0b7017206cc0dc8621036a008200dc0b7024e01cc05e8577032e0be40ef80ad0172076c07f8605002a04ac0b8815300420f2c321844104b206540d98621036a191400d84dd009a015c238861f0e82128c1f881730756054200dc1710256005405b80b903b6078c00c801b01160464036810d08fa02fc2398172832b05c40958015039e090412982f482a70be40b880bd016e01cc2bb812b002a065c056834503c610ec0dc8241039e022c129804d04b20bc207fc0b7024e01cc05e857705f203dc05680b903b60cec0ca8153039205a40ba816d0c42191430f835d0c8609640da802101fe0f241eb8641061e10b42ab846506d605ee1de842481ff02dc05c8073036a008405e857704b2065c1a080ad02f605dc1b58647081e0eac40a841d0a96153407f846508560b1a0dac33503a60f5421b4153824e01cc05b8153036a0d3430a437186e220121f1c3cd0849054e0938073017a02dc2bb834503c6054c09782f1873a190a0a9c12700e6065405e80b70aee065c17c80ad049e073c1788253079e18dc0a983610c890ec620e864682a7049c03980b705f202f42bb80ad032a065c12782f1039e094c1e7863706be190c25e854f0a76076c19d8153084a0eac1f84153824e065c03980f7016e02e41b58647073610741d883790756187c0a98118879f005c12b806d05eb022c0264195816e110421f864306ba1912093c2f9017a02dc05680b903b60cec2e2856d036e049c2fe8425032a0ef41dd85e10bee064c0b6805b05561c7c12085d106ba17e4097824f05e201b400b83610be9090600a812b05ea01b20cac0b9024e17f417c85fb02ea0ac405c85fb087e0cec0ed8423084a0e841d580b70b8a06dc05e856d015a0d140f183f1073a14ec2fc812f097a06540c985d50bc20f3420a834904810f3619a81d3080e0ee60968436824f02dc05c85c5036e02f42b682f9068a06641dc85fb024e0ac40ba843d0172077c05681db097a14ec1f883ab076205542f043cb868a078c1ce4127824e04bc2ea81350bf10ee620b82f9076a103c07b80b9017a15b439c8017002a17d41b085d0876b0cd40e98437016e02ec1ea83d300cd0ece19a81d308690eb605e80b70aea04bc3174383816e02e431880750bdd03b605b80b901d90dfe05b80b90176167403a85a086f702b410543738096022c03440f787f20cd40e9843501ed0dae03982f30c8d0be605b80b90176168c039859e841710fc0ba82b10f4103de19d81db07f2108c05e80b701720d14010820b05f2163407b836b024e04bc25081350dcd0dae05c85eb0676076c1fc84230dd60bcc0d180b70c5a0c440e080bb0b5602f42c6843b015a0dac25e853b06e61b9c1bd86e906b61b4412b82af09990dee19d81db07f2108c37580bb0b560ac41d683f086e702b425e852b017a0b1c2c6436b816e18b418880bb0b5602f42c6843b015a05c40ba86530dd20d74373825906c20e643688529055e119207bc33b03b60fe421180b70172008410582f9068a078c1ce86e7071203dc1a6c1e303a6046a053c1690cba029a105c0b7017210041fe820a85f302dc05c83fb01db03b431941c58f161cf410e8790816b071409040b185f2)) (q (ReplayFast.packedGroup 6 0x1ac1bb80738ea201b611b8115082101ae19a80bd016e076c1a281e30c8e15e430682e9021200640358237048a18ea034c0b703c6074c1bc80eb023e186202dc017016e18b417480bd0aea012c010801b0172020c00a8791066a0d1419d81d30f2a10dc026836d080e1e2c31981a306ee0de43128793045a08dc00c806a809b0e940ed833b00b5012e05b80b90106005400d80210f2a076c19d82a506da078c0e9804b023e02dc30d81150ea1012e3c587910f2a0e241c383808043005405b80b901060cd40e98799004210d402583ff07fa1922025c6350c59008605b80b9010600543cc833b03b6108c19a81d30c8e18cc20084350c9d006e00a80b70172020c0ed83450676078c00d84230f320e74317864307fe192a00dc04b003602dc19a834503c6074c1ce84370c720e94010841708260db435e404b803602dc19a81db068a0cec0f182a5073a0db411f86388037005405b80b901060d140f181d3003600841ce87950c9a0e3408f861680430d140f1839d016e076c19d83e30c95006e00a80b70172020c19a81d3082e103c3ca8437074a104c1b680210f15005e05b80b9068a078c00b839d0b8d005e05b80b90b8a16e40418015066a074c3ca80170b960ffc3cc840f086e0e94209836d0f16006c010c2370ea1006e05b80b9068a1af42df4017816e02e404180150f221e540ed833b084610941e685cd054a0e241c3836d07021e2a00ac33503a601a41a48015077200541d580690692012c05c801b002e01e405e80b700ee15841e585c704b204bc22080bb0b3603dc05681db0676008415281b90846172c1738199083a15342a78465097a1ed43ef82a7055e05c40b48220802b01a402580b90036005c03c80bd016e01dc2b083cb0b8e096409784410176166c07b834103be076c19d8425002a172c01082e7033206e402682b106ae0fdc2e44069809602e400d801700f202f405b80770ac20f2c2e38259025e110405d859b01ee076c19d8069084a172c1738199002a008420781b9100a0ddc2de804d05560abc2e081eb0b75013605b80bb0172166c1a080ad089613342a8816902ea10b42db85c9079205da00ac0b90036005c03c80b700ee01b42da833b03b610942e5819905ce012c05e85610796171c12c812f088202ec2cd80f7066a02b41a281e303a610dc21a8073074a104c22d850306da151c176841f06ee0de42de8119045a041400c80cd009a00542d7406d802e02dc00d807900ee02e419d81db084a172c0cc82e7009602f42b083cb0b8e096409784410176166c19a80ad03a605b40368437079201cc26584cd0e8206cc0b785b7036a1722039c0b9016e02ec2cd82a70562170c07f85c880db006c00b8079016e02e403b833b03b610942e583cb0b8e03dc207837080d3012c05c801b002e01e405e80b700ee15841e585c704b204bc22080bb0b3603dc05683ab00d2172c1738199083a153423282ab054e0ac42e085c30b920efc07f85b5004205b40ee40698756012c05c801b002e01e405e80b700ee15841e585c704b2110405d859b015a01a41de83c10b9217040ba82b105c60942034c04b0172006c00b8079017a02dc03b85610796171c09784410176166c07b80ad03c6074c2da819302da01a401081b9097a15642178389023e16ca034c33b03b6108c1d08407069d012e00d801700f202e405b8077066a074c183830b0612170c01080730b7d005e05e80b7068a078c00b8575009609641ce862e80970d140f1839d00360dfc0258383056202b405b80b9002e16e4174806d00d2008418584650a5214e40ba80bd0aea18bc1f8835109ed01a600d837f00960e0c05b80b9002e16e41748335015a074c03484370792082a039c437086a0f6c1ec807306da0d3a039c335068a08fa034c017016e006c1848627060e18ac19a81db068a0cec0e98437086a0f6435e836d00b704b42128412809701b405b8017003602e402d806900960c1c185862b01fe0082036c0b7002e03dc05c81db067610ec21e872300420f8c3194069816e005c05c801b06fe0aac15382af0c5218ac31180ff004201a41ad83ad016e18bc02d80bd0aea078c0e983610c06005402682530a520e641c4811b0c2101a605b80bd0aea02e42dc801d03d6189202dc0b7017a15d412c82570c5e0d6c311404b803602dc05c80170b720ba405e857506fe02b4232845b0656153425385410a160734240804b0c5e0d741ad86030c4604ac0b883ce8097006c05b80b9002e16e417480bd0aea0dfc07b834103be076c19d8393025e012c1d5842507ee03b41ab839b06ee0de4312811900b618a4034861d02da0f3c0f5862280d302dc05e857503be076c0348019009a00540ad80cd0c0501a60ed81e3021a03340f5836680b702dc05e8575017216e40ed81e300b20edc04b861d0032043405f80cd0c0600540b880e2809702dc05c85b903b60cec16d8633084a0eec31480590501005e00d837f017a02dc05680b903b60cec03a830d0ace01a4010843b079617b412c80170846109415283ab06da012c1c183bb077a17a42ef82e30556016c22d87790a160afc13f404b8172006c03a83cb061a02dc034802108760cec0ed8017084a0eac21182a506fe05d4158834907d602f405c85670bda0964056836307e214e423282e505c6179c0f585e8802f02f405c801b00ea) (ReplayFast.packedGroup 6 0x75203ac15b040201d405383510ef9029e0a480a682b706340f0820106ae056c3f487ff10121aec3b64213874a083e1b6812483c30d0419a80b70176078410780b7017201fc040818d081204b2105c20b0e51083e03a8200841708ec39b41e183c20c5a03ac35700ea056c0bb420186820cd40ef80b703a602ec15081f782ce019a0f2c36d025907860ef81d302cd077654f87d4814f02dc05c827d00fe02040be80a683ab1a5c09f40598f1a02e40ed81d30176062c0c185a70d5601642ef418d80ea02dc05c81db03a6063203ac33500e9073614e87da8393024c226800500121c9208dc11b0f9a07543ea411b846a08ec3f2406d8c2629ec06d405583c6074c08d80f5017a02e40ed8109005e086c02a87d50fca07243b44055866a0d1411f805500da07343ae4055817202ec3e687a70ec208ec08b80ad0bba169402a8778806f19d42c480370c1d05de19a81db0676074c0bb416b816e02e40ed81d302d606320eac233046e1d720e7c271002905de0c58176839b07243b48755022608cc20841c9846a01b420881110f59071e0c58014838b246c4908233123107060c481851345026e04d824905fe07c2098c1310db1028e0c1868f014506fe08980d68377060c25884bf0146031409f41b9874609da094c12903dd06de1a18ad1043104a60f8812904ed06d60888115146106ce55885ac80b70db402d41b182fa0274043419581a60654067413584ca04d20cbc183090506460c88196835f058c06d41a989aa13645498a9d02f712740bd87d8832f2a0c53c81f3032e035a08cc36d023102d61b680b483470d5c0d44091852a024413584f109f229e4260817b09390686089807c82f7050c09d817a81230a5404887d880fb06840a1813f097212ec53c84ad00fa035a0d0c0d101a6037407a83af01ad04e61308138833f0da409cc1390739066e1cf83f3078504de09b805083331a5c345419781ba1b3a0cac14301ba2a520c9c1c7086d06461c9838e831f058c54f417b955a03420b7c457093e12fc0b7417785ba0052079c11501e505d615e8185154904ae0c2812a80eb074c19d81db031e01d20b9c2bd067d05c607d850e81ff03fc1ef416f81b2196424e416d85f60bfc0994169822a11520a9c39f02a5014e029855881df044c22b849f096203ba0adc36d0351054e1f983c682a3044c077c0ef0c02035a097c3f307bd01361f980d3078e01341e2412b88b2120a093c1490279047e07d80ee82330b6410b40ad88ae02b2086c1150d3504160c18a7481ff0f940e1820e81ef08d42a240ed830a03ca075c4e70d9903a607e80f081c72acc0f940b585b20862059c4b101e102b62588612814f0ae436140a3830603c203cc4d909f201e2050c1130d35027e14a81f6812f00b401883030131025601682630065024e05c80bd00590246550826a811f06bc018408d846624fa03cc1f703ca09ba02dc2d300b6056410c4077884e0fa203ac2df002901ce12f8214803f096c00f402580060092025c357009500861ab802080d70bcc16d406983fe0cca02dc36d03c1015e18081d4809b06c417e8422803f09740f6401d852a178a00bc11308bd005605c801f017a005407a802c802b007c00a821b065100560ed801d002a02dc05c8083017a0cec00b84230f3201341d9805707fe0fec2c840578b1e10042cc404d802a02dc05c80830f32007405e858d030a1e0a00bc01700ae016c19a81d306da013421b405b816e02e404180150f1601cc3ca4057803a005405b80b9010602f40ed83450676078c1528595073a1e541b6806b0b25005e0ed801d016e02e404180150f22005c05e833b00b6159c078805700d212a40d182a50b2214441c2879506da01ae0c8878a80d302f405c856703b60cec02b81a307c6163a02bc0bd0172159c17480bb0abe0c343c180f1095e2a4c09f84d100ae06ec189405b802e0c3400f8019003a005405c80bd017606dc034805b0ab501a600f8015016e02e404180bd00d22aa43c5406983b6078c00e8015016e02e404181df017a0cec0e9806900ea01ac17382e3057615c42b486a3050e109203ac17f0f0501ae0348017061a005c0db801d002a02dc05c80830f221c8419a80bd015a0d140f181d300d60ab41ce87950ade01b40c88395072e029c2b9844b0aca10dc15383dd0ad501ae00a80a5002d01a600b81b7061a007c00c801500b70ba40cb82f70129007e00e8015016e02e40418791017a076c1a2833b03c61cf408480fd003e08b40e2857e803f02dc05c8083002a00740f181db02121e4439e80fd017a15f42c1801f07f2158c0cb82e9002e0c3405d855d03be08041b682c509fe122c049805700b215ec2c0869f02a9007e05e81db0676108c3cc83ff0b09007600a80b70172020c02d80690f16086c0ed833b03a6085c109836d08461e6410783290f2202f405c81db03c61cf4084801d01fa007c2ea83fb0bad01a610d80bd0172080401781c480b702dc05c8083002a1e4405e805b01ea03f4016873c80b7005405b80b90106005c02d878b01d21d4202dc05b017a02e4554405b816e02e404180150ea2005405b80b901061cf4021872e80970fcc1b1402187e60d9200dc29509f5005e010804b002e0cec0ed83e2802f005c02d81970096008400d80b70172020c00a8791066a074c3ca8437074a104c1b6878b00d2)))) (q (q (ReplayFast.packedGroup 6 0x19dc487407f820a007c03f88a901430024479407f814201fc082801f0426235c004896a820b028400f84570962041448881970141085e0d18914834b08bc01e41718396280205ec1c91032001445c40a181ee028400f836d13be23440d189e702aa1134004895c8163234c004895e8143276c00fc0a106da01c411386ed003e085c05e80b1013b04cc0d2805080cf027403340a186da08840d180a1115a22d40b18171116102861b682210016068c050422386a624aa110c36d0346081410c807f043f0d4c477421986a6239a10ac23b0b2e2aaa0d3c319034d08461a988b082ab13e426c86990ca20552050c457096208440cc80a112590846498810512a1077647881dd14e103de1b680f68417001c1a98824840b002c100420386aa0d4c53441f7801607da100c0f9015907de1a988ea818302b4060803683d70d4c49a41e386a6251a0dfc39f069e2af42188407012e0f0a050c0af014229e406081be83c313d456940eb889a03aa0c8c4fd0321077e00688b683530a5433940ab90a602ac4ac80051366270425b81be815703744df81df03520d5c05580cf00420fcc09a836883bf0d444e141a9938a077c0554091835202420efc9b91366077c0f180dd02ee127c26b81e083c726cc0ef80d10286127425c8a8303c326ec048c0910ca21a620b7c16302dd077e0ef89c306a226fa0efc0b71379077608881ca80930a1c34281ef043607e402441db830a07520ecc1851431075e1448a7e835b0ce437b407584ba01d2045c32d065e0a32032c08b00c9015e02b8423035a034a0b3c2b302cd074e03d82b48317018c0b6c2850455036e0b682850316036c0f6416d844a05b20e7c3a900c6022c14d8278839b0624160821e839300240058003107d053e1a988ec8073053c01c41c78476165c07941bd852a09f43364037822200da0ddc2950bb106e611d852682730da409c8362833f067c1b1415986ae05620d9c331036504be1cf812e82530ea4094411b837a046a0c9c31f0325054e1f9839f078606b40a9415b87ca0c641f0413784ce04da025c1ed06ae056c02583f30662067a0dbc35312950236046894a836b060c22a41b3867a059415041a583b202620c6c4570375062e1b682d30421061e16881e882ef058c06c416d8446018a043c36d0dda0ad453f825d010d05ae14381b882cf0a1403140b1805e02c4018415b83de012c130809682b30e7c1f983e5052e0a7c0314157866e05b20aac29504d5052e11a86b8829322241a8888c828f135c2728504825f0d5c097408786da025c0f582cf042d02060438081034a09220a0c665047612ca09ec6a513f104a6169827682370c3c08d40bd86da02f2093c1630aa904862ab84930149046e1e8842c821304244f680fd11a5042607d80f911d504060da891c81ef089c03940db84ba018a029c1810622060c0c280a500a610b205ec2c9042d02ee05d885910ca052441f40bb8176220c0a588428177051c0a2884c817307f40f640b787460a1c00a402983da08a401440ab937e0d4c4d3401584ea005409440a7802a06da02dc01500b5025e00a8346812b00540804093802a0562039c01500e500a600a8028811700540ab407b802a02aa03ac01515a1018e00a80628073005401c4065875209ca02cc2bd0409015611b8202809f06cc228400f801e035a01bc4b701ad00d600580f90d51009600280ee802b009400a80b70172076c0e98081031500b622c804e804b00dc01a80590f76015405e80b9005a1d1403287bf01fa0092032c21d0f7d009615c820509be11a43ac80250e61016616a82d9031900d605e80b900b205dc55480370e8a01d401b874503b6078c08480370f061dd404580b7017216c405e85630eb20d3401a85d280b300dc15c87b900b21d1403287bb0eea002407b875880eb03f43df4065806e1e0c16987c903121e0c15c807b0ee9016605e80b915520154049403780ea1e8c04a809700b21d743d18335017a02dc1a281e303a61f540908247022e00da02cc07500b21d743d1809504d2077c0e9806502ce08241d387df04f20c540c38141097229e40ee409780ea1e8c04a87330eee00142aa8143028a0154069879c812b01d402c80b7017605740b181cd00cd01fe08886be80eb016403a80b70176025c04a812704e2019c0ae81eb017a02e401781db03be0a1c0aa81f9066a078c0b580db05c20424069807f097212fc5418457014e07ca06dc2b903f20b4c08d81f309a613642718a9d040e036c3d3412780b2076c0e9801502d6062a04ac05903ae0d1403a81f903be02e419d81e303a6059c0f8812700aa02541164127816e02ec033828f017a02e40ed81e3155204240fa84d90392113409e872a812f016403a81f90e521d3c0028097050e1db434b814900b202dc05d8127027e05740be81cf00cd025e02c81df016e074c05d81d7089a13640fa828f03ed01d60ad8075017a076c0e38055012d071e1a2833b04a9056e02c815b053a0e9c13c83a703da0834092415b80ea01640ef80b703b6074c05d816700ce071c13881ee827b000c39d40a7841608ec001874880ff04f40a0817d002a0b4c03f81450efe061c3b9407f83be076c0f181d30f3e061c3c0407582d6016603a81e10fea0d040ef81db06760a340aa877b029201640f080750fea1dec0a480b701721cd4002807f02fa) (q (ReplayFast.packedGroup 6 0x27614282d30412069c06d408f813a023c0994053815e11ac226851d09b208ec08a8169013e0e44029803e8163089c16a813502da074c0f44081801e27ba03cc069031501561d18160807b003c01e89ee80832b1c0f8403d80f2003c4ed800f10b62424040803d0362269201ec44d08ae02bc27384b108d6199407a8115016227ac11b8055003600f410d804111a502c608c8227021102ae115819b02a6108a03cc00f00f202064af800510b501e600789db13e2272c095890880ef0a1c075868480270e9c00a8283002614f4166818b005308a405c40138532004c014404f83fe0d5c1fa81388093046416c8080803f08ec08a801a802707f40b3400f8026218c00f89f513a60124488811100f602c40a3803d093e003a024c013003e27d411a891080270124009895d0466035c03d4049803e004c4ee4011802207ca015c0050191004e00f8013009e0124091811d005608cc03b88f312b604543388147093e12c4539813b01e501de01582330192031c0028115017619c2027c01f0026242c42e804f015625840d8404f90ba242c11d8961035e04f4298401b8006013a009c01b139e007c4f9885f121a044c119814700f6127c258851b157e063c07983910026014c071401b803601e40a589d1029608cc08a8175140617cc333828f028e280424f851b14e60e440ae8357074a01da03cc9050d92243a00dc01f139a2174089890b0476006c4fb835700f2258405740b1956211ac26984e10a090046008803c80f7149c267853e80eb19ec0ad40438dba03a2016c0fd030a0e2c059401f805a274c4f1801f1412259c431800502562442016c1cd005a27244ad89d10086276404388cf0d4e0454482404390ae00140d78904805b073400f802d13d2280c089801f12da1a9c46c8227056a29fc342886903f207f413d89fd000a025c0dc85e3036a283414789af06ae0e7c1f980ff030d00b60e680b1030a044c0218075044e0ad453f868503f207f413d828b005a2a5c0ae815880eb061408981a50226232c05e81b48087061408981cd034a2a5c0b5816300860ad453f81fd0516025c0c3807b00ea04bc0b841a5839211520b5c0bd035e22a2058c9e10226257405881c1034a1152058c11302d6277c35388d1056a29fc0fc827b0376279c0588906839b077c0ee8117003e073455b8113030a0d444b2852110c10736089801f141625a40c2852110c9045e4f2835113c102c61cf823b022e07cc05884d3084e13a20b5c2d502d500b60e6811303d606ec4b589ad005a219a0f5c9631352217c016c005005907364d089cf039a275a0dcc1bb13f905c64eb896b140e044c0b888d7056a219c0fc8005037224520b8c00908ae12c40b8409f8476027a0f1c23b0695073614a8429039906f600481bc83bf27fc1a88a0483bb195c4e84041808200c20dfc2bd04f61a3206ac11301a906de0ee895081ab058c12180d48363060c0b441af830a05a20ccc199000a002441341ad835a0014004881c835b210c00188bc834b035c421800712b9035e00680d683332314001884a832f22ec0018840817b02f40e4820a832b058c03680f5032901f6088818500f9031e0cb80c7105d065e003800511e506460bb88290012213a0bbc003000a231a0a8c163032904c624f84b102a1049e4cd8351133902b6093865902ed00de0568601006d0346068813101a505861b7834e829f12fc25881850a11036e14180da809b0e7c02640578602015a09ac2d50359048611281f0823f0d4c51e411b86a625d206fc3531429035e00288588147028c0c640cb89ae139411986cd099e07ca03fc3f303f207f4261828f037d008603f81350041031606f800708ae125c24f84b1097e035c06c80cb018a04ec07840cb8a2e032a085c3531071041e14386d681f30d4c1aa8a5c81630d5c05840eb843618f433740c9846603ac2678526818f003441640c392860d4449f40a3818e032405140b187e604bc23783e0814b031c0618a8e81431134049c4d909ce141203fc357021501e611d81170321016e1a983551299007e02d801e808f08ec298404383fe0ad200fc0f7008e007c46a890d00f2217c001804300fe084c4fd407f8222007c0238199035e26a424f80b503ce069203cc01f008e277a00fc0f7008e007c05a811905b2024c0f18047003e0b6405a8119012608140a7401f803e01e40fb88a680f3007c0fb811e808f03dc05880f900fe0db402388a91196044405a822f11a2006c0cb4047816203e41b681b7016a08bc02380a10a620a5410b4047836e02d411782d9016203e403f836d022206c400188590036041c4ff80fd039601b4255845d02c22a0c235807903e600f401f82930522011c05281fb09b61242083c1110232041c05a825b07f20474123830506360c740ef80fd00da085432d860702c2048408d41df86da068c50041b781f201fc0db800912ad06de03f80f91202044422b84b1039626aa058c0f911a603e448480f90162044422b84b1039627b20d8c11108aa06c411040f983d603e40db80b5045e08641b681a30422044400d821e836f03e403f88a7023f077c08884570962047c46640f98016115c25880f904022aac0db41f7801603e4100845709622aac48141eb83ee07ac08480ad115d07ae10081ea84430444236407f84d201fa0cbc1a311ad01fe07b807e820b) (ReplayFast.packedGroup 6 0x21cc003818d136a247c0298013145d010e1a88922807728b40b98a44806f0d541a98a38804f0d4c50f4025804e000401240278002088c01e4025807a006605280c0802f02dc07c81170003009402b8027009e000401c81d10032021c113802900a200c407a80370076058c0368937002e24ea01dca6d00fa24e201bc001009e00641138a7f051601fc01c81d10052014401880f5012e061c18d82d101520ad40fc8087017a134c26a84d9095a2a4c54e8613019606840bd818512a9009602b8027006e00944bf4037809e000401c81d10032089c53f82b503ae00a4145808f04f607e40318051030e00c411780f503e6134c2568613126206ec4944027809e0064096802106da013406680010032006e11382b5026e00c200cc04f000200e400d8019130e260402b89910122265c096802706dd006600d803b1312000401b8057003100ee00080370036015c00c898b0d7623da00cc04f007200ec0488019004e02ec4cf4027809e009c06e80208033006405788ff009e0eac05f80590a0e011201dc0bb133100de00d897f0176261200dc01b0076006c021805500ae00dc0b1815101ea01b406340378086015402b801b1132001401b80c680ab006c0218a5300ae29440aa853510fd010e00d80430077221400280ef14c9009e02783f306ae0e7c219802700760f840fc81b3033d010e02780010042037401c839f024a012c0fc836f00770fcc1ab839f0866009c01d83e0804300840674027886604ba00dc01b00aa010c0008065004e001444580d5111d0196027803907420d5c1f9843302ca0f8200dc00100aa006c0214039829a025406d80d301ca00e200dc0bb00ca006c013800511360244450401b815e02ec027801b000a20ea032c0bb009e00a4143810700e601a403c84c10a6a019442a82990d16228202ac055004b292c012887c80ab010c05d88810176013c0028535003601cc53081a900ed010e035800100aa013c05b804f0052010c448893b000a02cc22b839f06ae0fcc055804d097e01d404b4043817e053c07186c1000a010c443406b80aa015c035800501c101ae05f80af107a053c41b806b01c5015602a887d149e015c0418a4680af02dc027405580aa015c01b89291066020c4994057800a02bc4194055809e0e8c342828700ae07bc1e1835900a901de05d8a5680e7139c26c804f074601da027c04f000202241138a7f00e60104045809b066e091c0f440898002013c113809f016201fe014808e809f013c061808900fd01ae3608042809f013c03580bb024d013e056800501de00dc046804f14d502b60a480bb015902d60028009103d02b644e8351113d00be017813703d9029e4228003117d026e1068ac5008301040f640898112001401b4089912e0d444494083800a14d40f084e7037d01fe03f899480bb03440d5809a809f250c05d894e8087002402c82bd00ba09b2011c1d50a0e1aa2000c001004606b422b81311101008e0118001008602dc04e804f103e208405d8826809f02dc04e804f001221140418846809f02dc04e804f08ae04c444a404f806e20d4165883a8087008c00080431046207c0488829074a209c05d820f1041010e0218009109200244228009012206441d281990176083c42340438086115c098884a8087115c098883b02221a9c44e40238002008c021800901d620aa021c0eb10a1008e22b814f0262228a000c001008602240d6804f013a0db40d180b9089a008c05383511306297c0de8a54814f298c0aa8a5881130004021804f011202761d4809d025102261098089000a115c24f84b1026202b40db40898112029c0b18151012203d403688f8814f064401b88fc811323dc0ca898e809f0004044804f0006230445280af117d013e046804e81130004002845702620224046c457026200dc1a8894a811300dc4a7408381760662035c06b131901fe1a8899280d70d444c4404f932a23ec057898c808700040768043035a115c09880d6808706b401b892e802b0a1400a402788ae05bc01b813112a1000600081ad006e115c098892c8047238c47281a911d1000600080ec80370d5c03f804a800302dc0008005000622fc46180910322066405d81e511810006011845702de04c4000850d0426271a000c45702620db41d0801b01d20464112821b05b20004234836d01fa010c013817d0112105404180a7009e064a00dc0b5045e0db41d0894b0222006c07440238756115c0988023006e22ca011c457026212c424f800108d2113428984e7011a03f402181cb006e008c0c0817f021e0fe449b80d900d62502046ca6f14ce00dc046807a80c3015c03040ed81c2001400188c901d706140d0819881c300dc22b814f0262254a06cc15f01c20362035c21d0552009c11884c9070a10f4358806a81d30494074819901aa05da074c45702de04c447840e388a611440c28a93095a1422022c2bd030a03c43498495096212bc36084b504da08f420182eb05460df40ce80450841016615e8185027e1a4c25f84bb09ca12b428f8059040e03b4201824b021e13b206dc095019d035e1a88a5a815f024c54e845d015e2afa033c15d00cd032e4a880911291031e49e8091128902f60fa81f3051e08bc19040b98172292205dc0cb026102e61a88a4c816729b40ca8a4e815f1804309405b80b6041204fc2850241))) (q (q (ReplayFast.packedGroup 5 0x2e0088001146a0044518802d089a0404023823b0a3a017c2aa400781be001c021800b06aa00cc051835311ba26d401a817d030a00241b683a105b201240d181930829002e08d800d06aa05140198087002d001e030800b00ae037c011802d000e0d4c16b8295002628ea003c007001a2102005c02301be002c1a98a3700a600b2011c0290046009c4e54023804600040218001143e00b435d8a208047012c017802b000221b44d880050002038c0118a2502fa03dc012402f800225ba015c04b030601c4362802300a2089c53f801b005e055c08180988053000401e8353003224d2012c2d900ba021200bc1db0011004605b8017004a004455c4017804a004400b4025804a288400080630101009605b80250002018c01e4025943e0d440154015804a285a008c011002a02dc02d40158022003c00c8011006e003a008c001016e01a4008809d002a00a40fe804f03da086c02180310a7d004600080690012053c0c284d703ce1b14073802d08ae00fc002897704760454008403f830a21d411d8115038e00fc34e828f00de019a031c0b70405016602c809280c30d541a98033016e28ba004ca250012010c031802c801328f403088e112fa002407e803b1485018608f89d9044e07b40fc8a43147a2894016806102820dd425584fd03c500c601881c4808b0e7c022406b8002010a032c0c50049018e050897d000a21ea030c02d022a05040e580f511c2006c0674059809e113202bc35311b901560648a30806f02dc01b404f809e065a028c0b5014d013e0028009103500561d48015039d012e0128a0e806728fc015c04b144621dc019802b008603dc46f8055000600ee086802c805700ac4bc4033805a00ec519804f0066010a027ca23047625e4027807a807721dc028810d007603d4067801b00a9014600289788097012c51c4033813e291451c805711be089c05889b70312014435480f501f600cc4ea82390131015e51c8a4512f2002407e81d90d51015646f80fd147101464bc804f800a21da025c35313a9010e0218a27142221bc027804a8087010c514404f800a25c2025c02d1456014c50e4043816e010a022c3f306ae0f940e1812e80870d4451640318062287411b8a20806308ec11a8a2a805b23d44188005005a246c48c81c500f500b648b8045009e0144493891f06a600f44188043124a0e7c1f980210096013409b806102f200c401640439062246448b8043123a0144493801d044e00b601688aa80a3014407b88aa80a301541b6805080ab000c41840519232010c48e81a903462492027c05b0002248a021c0b70086247a022c351123d004e0138353146e) (ReplayFast.packedGroup 3 0xb4011800900b201aa002c011007a00044388011007a0004011800900d6002c00280548017002c01e400d807a0004439853512e900260068023007a00040168003009e003c0718008801f00f4000801511b6007c435400d802200f400180f7044e29fc0ab8041009a00840bc801a8013084c00440038006008a005c011000225ca001c011001e0004005800310e200144b940038002000c43c8875003a17cc0358227009d000e0008003000a25ec000801d12ee17cc03582271175002e00880010016284c0d48a1a80170044000800b0286034c07a800d007628c2006c0010019002e000800b001b00b402981a91481)) (q (ReplayFast.packedGroup 1 0x2001c0070003008c002803d001201ac0008003005a002c0068351006600e4022828f0bfd003601e8001005a008c004806b001a024a005c03d0002) (ReplayFast.packedGroup 0 0x6000400c80650216)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15608 : (runProg 6 (evenMask 217) (s15608,get4 s15608 0) p15608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h67 h74 h75 h85 h89 h98 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s15608 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z6680 u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1871,(R Z7559 u118 118),Z1871,Z1871⟩,Z3121,Z5189⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z6835 u68 68) u89 89) u119 119),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R Z2162 u34 34),Z3439,Z5537⟩,⟨⟨Z1133,(R Z7068 u71 71),Z1133,Z1133⟩,(R u112 Z2388 112),Z3756,Z5826⟩,⟨⟨(R u21 Z1477 21),(R (R Z7240 u74 74) u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u50 Z2753 50),Z4806,Z6294⟩⟩,⟨⟨⟨Z267,(R Z6723 u68 68),Z267,Z267⟩,⟨(R Z1950 u34 34),(R (R (R Z7601 u83 83) u99 99) u119 119),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3184,Z5253⟩,⟨⟨Z739,(R (R Z6879 u68 68) u119 119),Z739,Z739⟩,(R Z2236 u99 99),Z3506,Z5582⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z7103 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,Z2453,Z3827,Z5895⟩,⟨⟨(R u32 Z1534 32),(R Z7398 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2924 113),Z4926,Z6400⟩⟩,⟨⟨⟨Z353,(R (R (R Z6751 u68 68) u74 74) u83 83),Z353,Z353⟩,⟨(R (R Z2025 u71 71) u99 99),(R (R Z7628 u83 83) u119 119),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,(R u48 (R u32 Z3284 32) 48),Z5298⟩,⟨⟨(R u50 Z896 50),(R Z6909 u74 74),(R u50 Z896 50),(R u50 Z896 50)⟩,Z2314,Z3561,Z5694⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7148 u71 71) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2483 112),Z3869,Z6048⟩,⟨⟨(R u32 Z1582 32),(R Z7464 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2991,Z5066,(R (R Z6516 u89 89) u118 118)⟩⟩,⟨⟨⟨(R u75 Z548 75),(R (R Z6801 u68 68) u118 118),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u112 Z2070 112),(R (R Z7728 u89 89) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3333,Z5460⟩,⟨⟨Z997,(R Z6970 u83 83),Z997,Z997⟩,Z2345,Z3663,Z5738⟩,⟨⟨Z1371,(R Z7207 u74 74),Z1371,Z1371⟩,(R u116 Z2674 116),Z4751,(R Z6138 u71 71)⟩,⟨⟨(R u96 Z1654 96),(R (R Z7517 u89 89) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3047,Z5122,(R Z6600 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6690 u119 119),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1899,(R Z7563 u119 119),Z1899,Z1899⟩,Z3151,Z5211⟩,⟨⟨Z671,(R (R (R Z6851 u68 68) u99 99) u118 118),Z671,Z671⟩,(R u98 Z2176 98),Z3455,Z5541⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z7086 u71 71) u99 99),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u48 Z2403 48),Z3761,Z5834⟩,⟨⟨(R u21 Z1486 21),(R (R (R Z7260 u74 74) u99 99) u118 118),(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2796,Z4814,(R Z6316 u99 99)⟩⟩,⟨⟨⟨Z289,(R Z6729 u68 68),Z289,Z289⟩,⟨(R u98 Z1963 98),(R (R Z7607 u83 83) u118 118),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3222,Z5261⟩,⟨⟨Z766,(R Z6887 u71 71),Z766,Z766⟩,(R u48 Z2254 48),Z3517,Z5597⟩,⟨⟨(R u32 Z1216 32),(R (R Z7121 u71 71) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2467 48),Z3831,(R (R Z5958 u68 68) u71 71)⟩,⟨⟨(R u96 Z1556 96),Z7404,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2936 113),Z5001,(R Z6420 u83 83)⟩⟩,⟨⟨⟨Z359,(R (R Z6757 u68 68) u74 74),Z359,Z359⟩,⟨(R (R (R Z2029 u71 71) u99 99) u119 119),(R (R (R Z7700 u89 89) u99 99) u118 118),(R (R (R Z2029 u71 71) u99 99) u119 119),(R (R (R Z2029 u71 71) u99 99) u119 119)⟩,(R u112 (R u96 Z3310 96) 112),Z5306⟩,⟨⟨(R u50 Z903 50),(R Z6916 u74 74),(R u50 Z903 50),(R u50 Z903 50)⟩,Z2329,Z3617,Z5704⟩,⟨⟨Z1317,(R (R Z7154 u71 71) u119 119),Z1317,Z1317⟩,(R u113 Z2511 113),Z3876,(R Z6086 u119 119)⟩,⟨⟨(R u32 Z1628 32),(R (R Z7490 u83 83) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2999,Z5070,(R Z6530 u89 89)⟩⟩,⟨⟨⟨(R Z588 u11 11),(R Z6805 u68 68),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z2083,(R (R Z7788 u99 99) u118 118),Z2083,Z2083⟩,Z3372,Z5484⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R Z6990 u89 89),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,(R u48 Z2352 48),Z3672,Z5744⟩,⟨⟨(R u32 Z1419 32),(R Z7212 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u116 (R Z2678 u114 114) 116),Z4761,(R (R Z6154 u71 71) u119 119)⟩,⟨⟨(R u96 Z1658 96),(R Z7521 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3051,Z5141,Z6618⟩⟩⟩,⟨⟨⟨⟨Z154,Z6704,Z154,Z154⟩,⟨(R Z1918 u97 97),(R (R Z7580 u83 83) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3155,Z5224⟩,⟨⟨Z679,(R (R Z6855 u68 68) u99 99),Z679,Z679⟩,Z2191,Z3463,Z5562⟩,⟨⟨(R u21 Z1160 21),(R (R Z7091 u71 71) u119 119),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2411 48),Z3810,Z5855⟩,⟨⟨(R Z1516 u85 85),(R Z7265 u74 74),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R (R Z2813 u51 51) u53 53),Z4858,(R Z6330 u118 118)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z6735 u68 68) u71 71) u83 83),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1978,(R (R Z7614 u83 83) u119 119),Z1978,Z1978⟩,Z3249,Z5265⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6896 u71 71) u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2261 48),Z3524,Z5649⟩,⟨⟨(R u96 Z1238 96),(R (R Z7126 u71 71) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2474 112),Z3859,(R (R Z5986 u68 68) u89 89)⟩,⟨⟨(R u96 Z1560 96),(R (R Z7414 u83 83) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2959,Z5058,(R Z6440 u83 83)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R (R Z6763 u68 68) u74 74),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u48 Z2044 48),(R Z7705 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3321,Z5362⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6948 u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2336,Z3644,Z5712⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7168 u71 71) u119 119),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u50 (R u49 Z2527 49) 50),Z3880,(R Z6110 u71 71)⟩,⟨⟨(R u96 Z1645 96),(R (R Z7496 u83 83) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3018,Z5083,(R Z6574 u99 99)⟩⟩,⟨⟨⟨Z618,(R (R Z6811 u68 68) u83 83),Z618,Z618⟩,⟨Z2110,(R (R Z7844 u118 118) u119 119),Z2110,Z2110⟩,Z3394,Z5513⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7032 u119 119),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R u48 Z2362 48),Z3699,Z5748⟩,⟨⟨(R u32 Z1430 32),(R (R Z7219 u74 74) u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u50 Z2745 50),Z4766,(R Z6168 u71 71)⟩,⟨⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7538 u99 99),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R Z3078 u52 52),Z5146,(R Z6636 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z6717 u68 68),Z247,Z247⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7585 u83 83) u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z3163,Z5233⟩,⟨⟨(R Z720 u74 74),(R Z6861 u68 68),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2227,Z3500,Z5574⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z7098 u71 71) u83 83) u99 99),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R u112 Z2433 112),Z3823,Z5865⟩,⟨⟨(R u32 Z1523 32),(R (R Z7274 u74 74) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R Z2865 u52 52),Z4903,Z6346⟩⟩,⟨⟨⟨Z310,(R (R (R Z6743 u68 68) u71 71) u118 118),Z310,Z310⟩,⟨Z1994,(R (R Z7624 u83 83) u118 118),Z1994,Z1994⟩,Z3264,Z5288⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6903 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2295,Z3555,Z5679⟩,⟨⟨(R u96 Z1245 96),(R (R Z7143 u71 71) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2479 112),Z3863,(R Z6026 u68 68)⟩,⟨⟨(R u32 Z1576 32),(R Z7436 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u50 Z2966 50),Z5062,(R (R Z6498 u89 89) u99 99)⟩⟩,⟨⟨⟨Z472,(R (R Z6795 u68 68) u89 89),Z472,Z472⟩,⟨(R u48 Z2050 48),(R Z7715 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3326,Z5427⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6958,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2341,Z3651,Z5728⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z7194 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u116 Z2662 116),Z3886,(R (R Z6126 u71 71) u89 89)⟩,⟨⟨(R u96 Z1649 96),(R Z7500 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3037,Z5101,(R Z6592 u99 99)⟩⟩,⟨⟨⟨Z634,(R (R Z6816 u68 68) u83 83),Z634,Z634⟩,(R (R Z2135 u73 73) u97 97),Z3433,Z5528⟩,⟨⟨(R u21 Z1101 21),(R (R Z7046 u71 71) u74 74),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u112 Z2378 112),Z3706,Z5813⟩,⟨⟨(R u96 Z1450 96),(R (R Z7224 u74 74) u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2749,Z4782,(R Z6202 u74 74)⟩,⟨⟨Z1818,Z7545,Z1818,Z1818⟩,Z3105,Z5183,Z6648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6684 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7560 u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R Z3130 u53 53) u57 57),Z5197⟩,⟨⟨(R Z668 u69 69),(R (R Z6836 u68 68) u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u98 Z2164 98),Z3445,Z5538⟩,⟨⟨Z1138,(R (R Z7078 u71 71) u119 119),Z1138,Z1138⟩,(R u112 Z2389 112),Z3758,Z5827⟩,⟨⟨(R u21 Z1483 21),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2754,Z4808,(R Z6306 u89 89)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6724 u68 68),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u98 Z1951 98),(R (R Z7602 u83 83) u99 99),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R Z3208 u118 118),Z5258⟩,⟨⟨Z740,(R (R Z6880 u68 68) u119 119),Z740,Z740⟩,(R u48 Z2243 48),Z3510,Z5583⟩,⟨⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R Z7104 u71 71) u83 83),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119)⟩,(R u48 Z2457 48),Z3828,Z5951⟩,⟨⟨(R u32 Z1535 32),(R Z7400 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2927 113),Z4932,(R (R Z6414 u83 83) u99 99)⟩⟩,⟨⟨⟨Z354,(R (R (R Z6753 u68 68) u74 74) u89 89),Z354,Z354⟩,⟨(R (R (R Z2026 u71 71) u99 99) u119 119),(R (R Z7629 u83 83) u119 119),(R (R (R Z2026 u71 71) u99 99) u119 119),(R (R (R Z2026 u71 71) u99 99) u119 119)⟩,(R u112 (R u96 Z3300 96) 112),Z5303⟩,⟨⟨(R u50 Z899 50),(R Z6910 u74 74),(R u50 Z899 50),(R u50 Z899 50)⟩,Z2315,Z3613,Z5696⟩,⟨⟨Z1307,(R Z7149 u71 71),Z1307,Z1307⟩,(R u112 Z2484 112),Z3870,(R Z6052 u83 83)⟩,⟨⟨(R u96 Z1605 96),Z7465,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2993 u114 114),Z5067,(R (R Z6520 u89 89) u119 119)⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),(R (R Z6802 u68 68) u119 119),(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨(R u112 Z2071 112),(R Z7730 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3335,Z5462⟩,⟨⟨(R Z1015 u52 52),(R (R Z6983 u89 89) u99 99),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u48 Z2349 48),Z3665,Z5741⟩,⟨⟨Z1375,(R Z7208 u74 74),Z1375,Z1375⟩,(R u116 (R Z2675 u114 114) 116),Z4753,(R Z6140 u71 71)⟩,⟨⟨(R u96 Z1655 96),(R (R Z7518 u89 89) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3048,Z5137,(R Z6612 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6692 u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1900,Z7565,Z1900,Z1900⟩,Z3152,Z5217⟩,⟨⟨Z676,(R (R (R Z6852 u68 68) u99 99) u119 119),Z676,Z676⟩,(R u98 Z2179 98),Z3458,Z5558⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7087 u71 71),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u48 Z2404 48),Z3762,Z5836⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z7261 u74 74) u99 99) u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2797,Z4848,Z6318⟩⟩,⟨⟨⟨Z293,(R Z6730 u68 68),Z293,Z293⟩,⟨(R u98 Z1968 98),(R (R Z7608 u83 83) u119 119),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3228,Z5262⟩,⟨⟨(R Z774 u71 71),(R (R Z6888 u71 71) u83 83),(R Z774 u71 71),(R Z774 u71 71)⟩,(R u48 Z2255 48),Z3519,Z5601⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7123 u71 71) u89 89) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2471 48),Z3832,(R (R Z5962 u68 68) u74 74)⟩,⟨⟨(R u96 Z1557 96),(R Z7406 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2946,Z5007,(R (R Z6432 u83 83) u118 118)⟩⟩,⟨⟨⟨Z377,(R (R (R Z6760 u68 68) u74 74) u119 119),Z377,Z377⟩,⟨(R u48 Z2032 48),(R (R (R Z7701 u89 89) u99 99) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3317,Z5308⟩,⟨⟨(R Z904 u17 17),Z6932,(R Z904 u17 17),(R Z904 u17 17)⟩,Z2333,Z3618,Z5705⟩,⟨⟨Z1327,(R (R (R Z7163 u71 71) u118 118) u119 119),Z1327,Z1327⟩,(R u113 Z2512 113),Z3877,(R Z6088 u119 119)⟩,⟨⟨(R u32 Z1629 32),(R (R Z7492 u83 83) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3005,Z5071,(R Z6532 u89 89)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R (R (R Z6807 u68 68) u83 83) u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7791 u99 99) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3384,Z5487⟩,⟨⟨(R u21 Z1044 21),(R (R Z7004 u99 99) u118 118),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u48 Z2359 48),Z3675,Z5745⟩,⟨⟨(R u32 Z1420 32),(R Z7213 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u116 (R Z2680 u114 114) 116),Z4762,(R (R Z6156 u71 71) u119 119)⟩,⟨⟨(R u98 Z1749 98),(R Z7531 u99 99),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z3052,Z5143,Z6620⟩⟩⟩,⟨⟨⟨⟨Z157,Z6708,Z157,Z157⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7581 u83 83) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3156,Z5227⟩,⟨⟨Z694,(R (R Z6858 u68 68) u118 118),Z694,Z694⟩,Z2200,Z3465,Z5563⟩,⟨⟨(R u21 Z1161 21),(R Z7092 u71 71),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u112 Z2428 112),Z3817,Z5856⟩,⟨⟨(R u32 Z1520 32),(R (R Z7267 u74 74) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2840,Z4894,(R Z6332 u118 118)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z6737 u68 68) u71 71) u89 89),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1989,(R Z7615 u83 83),Z1989,Z1989⟩,Z3250,Z5266⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6897 u71 71) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2269 112),Z3525,Z5658⟩,⟨⟨(R u96 Z1241 96),(R (R Z7127 u71 71) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2475 112),Z3860,(R (R Z5994 u68 68) u99 99)⟩,⟨⟨(R u32 Z1573 32),(R Z7415 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2962,Z5059,(R Z6444 u83 83)⟩⟩,⟨⟨⟨(R Z405 u68 68),(R Z6785 u68 68),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u48 Z2045 48),(R Z7710 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3323,Z5368⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6950 u99 99),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2338,Z3645,Z5721⟩,⟨⟨(R Z1355 u89 89),(R (R Z7169 u71 71) u119 119),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u50 (R u49 Z2529 49) 50),Z3881,(R Z6112 u71 71)⟩,⟨⟨(R u96 Z1646 96),(R (R Z7497 u83 83) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3031,Z5088,(R (R Z6584 u99 99) u118 118)⟩⟩,⟨⟨⟨Z621,(R (R (R Z6813 u68 68) u83 83) u118 118),Z621,Z621⟩,(R Z2130 u97 97),Z3395,Z5521⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z7039 u71 71) u74 74),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R u48 Z2364 48),Z3701,Z5750⟩,⟨⟨(R u32 Z1431 32),(R (R Z7220 u74 74) u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u50 Z2746 50),Z4767,(R Z6174 u74 74)⟩,⟨⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7539,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u116 Z3080 116),Z5147,(R Z6640 u119 119)⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R Z6718 u68 68) u83 83),Z261,Z261⟩,⟨Z1924,(R (R Z7586 u83 83) u89 89),Z1924,Z1924⟩,Z3176,Z5234⟩,⟨⟨(R Z723 u74 74),(R (R Z6865 u68 68) u119 119),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u75 Z2228 75),Z3501,Z5576⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z7099 u71 71) u83 83),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u112 Z2435 112),Z3824,Z5870⟩,⟨⟨(R u32 Z1531 32),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z2866 u52 52),Z4904,Z6348⟩⟩,⟨⟨⟨Z320,(R (R (R Z6744 u68 68) u71 71) u119 119),Z320,Z320⟩,⟨Z1996,(R (R Z7625 u83 83) u118 118),Z1996,Z1996⟩,(R u48 (R u32 Z3274 32) 48),Z5290⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6904 u74 74) u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2300,Z3557,Z5681⟩,⟨⟨Z1255,(R (R Z7144 u71 71) u99 99),Z1255,Z1255⟩,(R u112 Z2480 112),Z3864,(R Z6034 u74 74)⟩,⟨⟨(R u32 Z1578 32),(R Z7453 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2984,Z5063,(R Z6502 u89 89)⟩⟩,⟨⟨⟨Z475,(R (R Z6797 u68 68) u99 99),Z475,Z475⟩,⟨(R u112 Z2058 112),(R (R (R Z7723 u89 89) u118 118) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3327,Z5430⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6960 u83 83) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2342,Z3654,Z5730⟩,⟨⟨(R Z1359 u74 74),(R (R Z7202 u74 74) u83 83),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u116 Z2671 116),Z4733,(R (R Z6128 u71 71) u89 89)⟩,⟨⟨(R u96 Z1650 96),(R (R Z7513 u89 89) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3042,Z5104,(R Z6594 u99 99)⟩⟩,⟨⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6817 u68 68) u83 83),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z2136,Z3434,Z5529⟩,⟨⟨(R u21 Z1102 21),(R (R Z7050 u71 71) u74 74),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u112 Z2385 112),Z3708,Z5816⟩,⟨⟨(R u96 Z1452 96),(R (R Z7225 u74 74) u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2750,Z4800,(R Z6206 u74 74)⟩,⟨⟨(R (R Z1844 u34 34) u52 52),Z7550,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z3108,Z5184,Z6652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R Z6686 u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7561 u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z3131 u53 53) u57 57),Z5203⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6848 u68 68) u99 99),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u98 Z2167 98),Z3451,Z5539⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z7082 u71 71) u83 83),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2401,Z3759,Z5830⟩,⟨⟨(R u21 Z1484 21),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R Z2758 u53 53),Z4811,(R Z6308 u89 89)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6726 u68 68) u118 118),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u98 Z1955 98),(R (R Z7604 u83 83) u99 99),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z3210 u118 118),Z5259⟩,⟨⟨(R Z747 u11 11),(R (R Z6884 u71 71) u74 74),(R Z747 u11 11),(R Z747 u11 11)⟩,(R u48 Z2248 48),Z3512,Z5585⟩,⟨⟨(R u32 Z1209 32),(R (R Z7105 u71 71) u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2461 48),Z3829,(R Z5954 u68 68)⟩,⟨⟨(R u96 Z1548 96),(R Z7402 u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2930 113),Z4971,(R (R Z6416 u83 83) u99 99)⟩⟩,⟨⟨⟨Z356,(R (R (R Z6755 u68 68) u74 74) u99 99),Z356,Z356⟩,⟨(R (R Z2027 u71 71) u119 119),(R Z7631 u83 83),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,(R u112 (R u96 Z3306 96) 112),Z5304⟩,⟨⟨(R u50 Z901 50),(R (R Z6913 u74 74) u119 119),(R u50 Z901 50),(R u50 Z901 50)⟩,Z2319,Z3615,Z5697⟩,⟨⟨Z1315,(R Z7150 u71 71),Z1315,Z1315⟩,(R u112 Z2485 112),Z3874,(R Z6058 u89 89)⟩,⟨⟨(R u96 Z1607 96),Z7466,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2994 u114 114),Z5068,(R Z6524 u89 89)⟩⟩,⟨⟨⟨(R u75 (R u67 Z558 67) 75),(R Z6803 u68 68),(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨(R u112 Z2073 112),(R (R Z7772 u99 99) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3337,Z5473⟩,⟨⟨(R u116 Z1028 116),(R Z6985 u89 89),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u48 Z2350 48),Z3668,Z5742⟩,⟨⟨(R u75 Z1405 75),(R (R Z7210 u74 74) u118 118),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u116 (R Z2676 u114 114) 116),Z4756,(R Z6144 u71 71)⟩,⟨⟨(R u96 Z1656 96),(R Z7519 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3049,Z5138,(R Z6614 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6696 u119 119),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1905,Z7566,Z1905,Z1905⟩,Z3153,Z5220⟩,⟨⟨Z677,(R (R Z6853 u68 68) u99 99),Z677,Z677⟩,(R Z2185 u74 74),Z3460,Z5560⟩,⟨⟨(R Z1147 u118 118),(R Z7088 u71 71),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u48 Z2405 48),Z3763,Z5837⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7262 u74 74) u99 99),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2807,Z4854,Z6322⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z6731 u68 68) u71 71) u74 74),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1974 u118 118),(R Z7609 u83 83),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3234,Z5263⟩,⟨⟨Z777,(R (R Z6890 u71 71) u89 89),Z777,Z777⟩,(R u48 Z2259 48),Z3521,Z5603⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7124 u71 71) u89 89) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2472 112),Z3854,(R (R Z5964 u68 68) u74 74)⟩,⟨⟨(R u96 Z1558 96),Z7409,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u50 Z2957 50),Z5053,(R (R Z6434 u83 83) u119 119)⟩⟩,⟨⟨⟨Z379,(R (R Z6761 u68 68) u74 74),Z379,Z379⟩,⟨(R u48 Z2038 48),(R (R Z7702 u89 89) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3319,Z5309⟩,⟨⟨Z920,(R Z6941 u118 118),Z920,Z920⟩,Z2334,Z3619,Z5706⟩,⟨⟨Z1348,(R (R Z7164 u71 71) u118 118),Z1348,Z1348⟩,(R u113 Z2515 113),Z3878,Z6100⟩,⟨⟨(R u32 Z1633 32),(R Z7493 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z3006,Z5072,(R Z6570 u99 99)⟩⟩,⟨⟨⟨Z591,(R (R (R Z6809 u68 68) u83 83) u99 99),Z591,Z591⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7796 u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3385,Z5501⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z7017 u118 118),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,(R u48 Z2360 48),Z3677,Z5746⟩,⟨⟨(R u32 Z1425 32),(R Z7214 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2724 113),Z4763,(R Z6158 u71 71)⟩,⟨⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z7534 u99 99) u118 118),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z3075,Z5144,Z6624⟩⟩⟩,⟨⟨⟨⟨Z158,Z6710,Z158,Z158⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7583 u83 83) u89 89) u118 118),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3157,Z5230⟩,⟨⟨Z695,(R (R Z6859 u68 68) u119 119),Z695,Z695⟩,Z2203,Z3467,Z5564⟩,⟨⟨(R u21 Z1164 21),(R Z7093 u71 71),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2429 112),Z3820,Z5859⟩,⟨⟨(R u32 Z1521 32),(R Z7269 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2843,Z4897,(R Z6334 u119 119)⟩⟩,⟨⟨⟨Z308,(R (R (R Z6739 u68 68) u71 71) u99 99),Z308,Z308⟩,⟨Z1990,(R Z7616 u83 83),Z1990,Z1990⟩,(R Z3261 u119 119),Z5267⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6899 u71 71),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2273 112),Z3528,Z5661⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7140 u71 71) u99 99) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2476 112),Z3861,(R Z6002 u68 68)⟩,⟨⟨(R u32 Z1574 32),(R (R Z7418 u83 83) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u50 Z2964 50),Z5060,(R Z6446 u83 83)⟩⟩,⟨⟨⟨Z470,(R (R Z6789 u68 68) u119 119),Z470,Z470⟩,⟨(R u48 Z2047 48),(R (R Z7713 u89 89) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3324,Z5414⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6952,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2339,Z3647,Z5723⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7172 u71 71),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u50 (R u49 Z2531 49) 50),Z3883,(R (R Z6118 u71 71) u83 83)⟩,⟨⟨(R u96 Z1647 96),(R Z7498 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3032,Z5097,(R (R Z6586 u99 99) u119 119)⟩⟩,⟨⟨⟨Z622,(R (R (R Z6814 u68 68) u83 83) u119 119),Z622,Z622⟩,(R (R Z2133 u73 73) u97 97),Z3397,Z5524⟩,⟨⟨Z1095,(R (R (R Z7040 u71 71) u74 74) u83 83),Z1095,Z1095⟩,(R u112 Z2375 112),Z3703,Z5751⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u50 Z2747 50),Z4773,(R (R Z6190 u74 74) u89 89)⟩,⟨⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7542 u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u116 Z3086 116),Z5152,Z6642⟩⟩⟩,⟨⟨⟨⟨Z262,(R (R Z6720 u68 68) u89 89),Z262,Z262⟩,⟨Z1934,(R (R Z7597 u83 83) u99 99),Z1934,Z1934⟩,Z3181,Z5236⟩,⟨⟨Z724,(R (R (R Z6874 u68 68) u118 118) u119 119),Z724,Z724⟩,(R u75 Z2231 75),Z3503,Z5579⟩,⟨⟨(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R (R Z7100 u71 71) u83 83),(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119)⟩,(R u112 Z2436 112),Z3825,Z5871⟩,⟨⟨(R u32 Z1532 32),(R (R Z7287 u74 74) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2890 u118 118) u119 119),Z4910,(R Z6366 u99 99)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6747 u68 68) u71 71),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z2001,(R (R Z7626 u83 83) u118 118),Z2001,Z2001⟩,(R u48 (R u32 Z3280 32) 48),Z5291⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6906 u74 74) u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2312,Z3559,Z5684⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7145 u71 71),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2481 112),Z3866,Z6042⟩,⟨⟨(R u32 Z1579 32),Z7461,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2985,Z5064,(R Z6504 u89 89)⟩⟩,⟨⟨⟨Z479,(R Z6798 u68 68),Z479,Z479⟩,⟨(R u112 Z2061 112),(R (R Z7724 u89 89) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3328,Z5453⟩,⟨⟨Z989,(R (R Z6966 u83 83) u118 118),Z989,Z989⟩,Z2343,Z3656,Z5731⟩,⟨⟨Z1360,(R (R Z7204 u74 74) u89 89),Z1360,Z1360⟩,(R u116 Z2672 116),Z4736,(R (R Z6134 u71 71) u99 99)⟩,⟨⟨(R u96 Z1651 96),(R Z7514 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3044,Z5107,(R Z6596 u99 99)⟩⟩,⟨⟨⟨Z654,(R (R (R Z6830 u68 68) u89 89) u99 99),Z654,Z654⟩,Z2146,Z3436,Z5533⟩,⟨⟨(R u21 Z1105 21),(R (R Z7051 u71 71) u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u112 Z2386 112),Z3710,Z5824⟩,⟨⟨Z1466,(R (R Z7226 u74 74) u83 83),Z1466,Z1466⟩,(R u50 Z2751 50),Z4802,(R (R Z6214 u74 74) u118 118)⟩,⟨⟨(R u116 (R u98 Z1856 98) 116),Z7551,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,Z3109,Z5185,(R (R Z6676 u118 118) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z6688 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7562 u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3133,Z5208⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6849 u68 68) u99 99),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u98 Z2170 98),Z3452,Z5540⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R (R Z7084 u71 71) u89 89),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u48 Z2402 48),Z3760,Z5831⟩,⟨⟨Z1485,(R (R Z7257 u74 74) u99 99),Z1485,Z1485⟩,Z2795,Z4812,(R Z6314 u99 99)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z6727 u68 68) u119 119),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u98 Z1957 98),(R Z7605 u83 83),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3211,Z5260⟩,⟨⟨(R Z749 u11 11),(R Z6886 u71 71),(R Z749 u11 11),(R Z749 u11 11)⟩,(R u48 Z2249 48),Z3514,Z5586⟩,⟨⟨(R u32 Z1215 32),(R (R Z7106 u71 71) u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2466 48),Z3830,(R Z5956 u68 68)⟩,⟨⟨(R u96 Z1549 96),Z7403,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2933 113),Z4980,(R Z6418 u83 83)⟩⟩,⟨⟨⟨Z357,(R (R Z6756 u68 68) u74 74),Z357,Z357⟩,⟨(R (R (R Z2028 u71 71) u99 99) u119 119),(R (R Z7698 u89 89) u99 99),(R (R (R Z2028 u71 71) u99 99) u119 119),(R (R (R Z2028 u71 71) u99 99) u119 119)⟩,(R u112 (R u96 Z3309 96) 112),Z5305⟩,⟨⟨(R u50 Z902 50),(R Z6915 u74 74),(R u50 Z902 50),(R u50 Z902 50)⟩,Z2327,Z3616,Z5702⟩,⟨⟨Z1316,(R (R Z7153 u71 71) u118 118),Z1316,Z1316⟩,(R u112 Z2487 112),Z3875,(R Z6084 u118 118)⟩,⟨⟨(R u96 Z1608 96),(R Z7484 u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2996 u114 114),Z5069,(R Z6528 u89 89)⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6804 u68 68),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u112 Z2074 112),(R (R (R Z7787 u99 99) u118 118) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3339,Z5482⟩,⟨⟨(R u116 Z1030 116),(R (R Z6987 u89 89) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u48 Z2351 48),Z3670,Z5743⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7211 u74 74) u119 119),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u116 (R Z2677 u114 114) 116),Z4757,(R (R Z6152 u71 71) u118 118)⟩,⟨⟨(R u96 Z1657 96),(R Z7520 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3050,Z5139,(R Z6616 u119 119)⟩⟩⟩,⟨⟨⟨⟨Z153,(R Z6700 u119 119),Z153,Z153⟩,⟨Z1911,(R (R (R Z7579 u83 83) u89 89) u99 99),Z1911,Z1911⟩,Z3154,Z5223⟩,⟨⟨Z678,(R (R Z6854 u68 68) u99 99),Z678,Z678⟩,Z2189,Z3462,Z5561⟩,⟨⟨(R u21 Z1149 21),(R (R Z7090 u71 71) u118 118),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u48 Z2407 48),Z3764,Z5849⟩,⟨⟨(R Z1515 u89 89),(R (R Z7263 u74 74) u99 99),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R (R Z2810 u51 51) u53 53),Z4857,Z6324⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6734 u68 68) u71 71),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1977,(R (R Z7613 u83 83) u118 118),Z1977,Z1977⟩,Z3235,Z5264⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6892 u71 71) u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2260 48),Z3522,Z5605⟩,⟨⟨(R u32 Z1221 32),(R (R Z7125 u71 71) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2473 112),Z3858,(R Z5970 u68 68)⟩,⟨⟨(R u96 Z1559 96),Z7410,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2958,Z5057,(R (R Z6436 u83 83) u119 119)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R (R Z6762 u68 68) u74 74),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u48 Z2039 48),(R (R Z7704 u89 89) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3320,Z5312⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6946 u83 83),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2335,Z3620,Z5707⟩,⟨⟨Z1351,(R (R Z7167 u71 71) u119 119),Z1351,Z1351⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3879,(R (R Z6102 u71 71) u74 74)⟩,⟨⟨(R u32 Z1642 32),(R Z7494 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3009,Z5077,(R Z6572 u99 99)⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),(R (R Z6810 u68 68) u83 83),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7808 u118 118) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3388,Z5505⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7029 u118 118),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R u48 Z2361 48),Z3680,Z5747⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z7218 u74 74) u83 83) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R (R Z2731 u85 85) u118 118) u119 119),Z4764,(R Z6164 u71 71)⟩,⟨⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7535 u99 99) u119 119),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R Z3077 u52 52),Z5145,Z6628⟩⟩⟩,⟨⟨⟨⟨Z159,Z6712,Z159,Z159⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z7584 u83 83) u89 89) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3158,Z5231⟩,⟨⟨Z697,(R Z6860 u68 68),Z697,Z697⟩,(R u75 Z2225 75),Z3495,Z5565⟩,⟨⟨Z1167,(R (R (R Z7096 u71 71) u83 83) u89 89),Z1167,Z1167⟩,(R u112 Z2432 112),Z3821,Z5864⟩,⟨⟨(R u32 Z1522 32),(R Z7270 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2844,Z4900,(R Z6336 u119 119)⟩⟩,⟨⟨⟨Z309,(R (R Z6741 u68 68) u71 71),Z309,Z309⟩,⟨Z1993,(R (R (R Z7623 u83 83) u118 118) u119 119),Z1993,Z1993⟩,(R Z3262 u119 119),Z5272⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6902 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2279 112),Z3533,Z5671⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7141 u71 71) u99 99) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2478 112),Z3862,(R (R Z6014 u68 68) u119 119)⟩,⟨⟨(R u32 Z1575 32),(R Z7420 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2965,Z5061,(R Z6448 u83 83)⟩⟩,⟨⟨⟨Z471,(R (R Z6793 u68 68) u83 83),Z471,Z471⟩,⟨(R u48 Z2048 48),(R (R Z7714 u89 89) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3325,Z5423⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6957,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2340,Z3649,Z5727⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z7188 u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u116 (R u113 Z2603 113) 116),Z3885,(R (R Z6120 u71 71) u83 83)⟩,⟨⟨(R u96 Z1648 96),(R Z7499 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3035,Z5100,(R (R Z6588 u99 99) u119 119)⟩⟩,⟨⟨⟨Z628,(R (R Z6815 u68 68) u83 83),Z628,Z628⟩,(R (R Z2134 u73 73) u97 97),Z3399,Z5526⟩,⟨⟨(R u21 Z1099 21),(R (R (R Z7044 u71 71) u74 74) u99 99),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u112 Z2376 112),Z3704,Z5785⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7223 u74 74) u83 83) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2748,Z4779,(R (R Z6198 u74 74) u99 99)⟩,⟨⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7544,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3101,Z5173,Z6644⟩⟩⟩,⟨⟨⟨⟨Z263,(R (R Z6722 u68 68) u99 99),Z263,Z263⟩,⟨(R Z1946 u34 34),(R (R (R Z7600 u83 83) u99 99) u118 118),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z3182,Z5242⟩,⟨⟨Z738,(R (R Z6878 u68 68) u119 119),Z738,Z738⟩,(R u75 Z2234 75),Z3505,Z5580⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z7102 u71 71) u83 83) u118 118),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,(R u112 Z2437 112),Z3826,(R Z5887 u74 74)⟩,⟨⟨(R u32 Z1533 32),(R (R Z7288 u74 74) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2921 113),Z4916,Z6398⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6750 u68 68) u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R Z7627 u83 83) u119 119),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,(R u48 (R u32 Z3283 32) 48),Z5293⟩,⟨⟨Z883,(R (R Z6908 u74 74) u99 99),Z883,Z883⟩,Z2313,Z3560,Z5692⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7147 u71 71) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2482 112),Z3868,Z6046⟩,⟨⟨(R u32 Z1580 32),(R Z7463 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2988,Z5065,(R (R Z6514 u89 89) u118 118)⟩⟩,⟨⟨⟨(R u75 Z545 75),(R Z6799 u68 68),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u112 Z2067 112),(R (R Z7725 u89 89) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3331,Z5459⟩,⟨⟨Z992,(R Z6968 u83 83),Z992,Z992⟩,Z2344,Z3661,Z5733⟩,⟨⟨Z1362,(R (R Z7206 u74 74) u99 99),Z1362,Z1362⟩,(R u116 Z2673 116),Z4740,(R (R Z6136 u71 71) u99 99)⟩,⟨⟨(R u96 Z1653 96),(R Z7515 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3046,Z5116,(R Z6598 u99 99)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6831 u68 68) u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z2159,Z3437,Z5534⟩,⟨⟨Z1121,(R (R Z7052 u71 71) u74 74),Z1121,Z1121⟩,(R u112 Z2387 112),Z3741,Z5825⟩,⟨⟨(R u21 Z1471 21),(R (R (R Z7239 u74 74) u89 89) u99 99),(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R u50 Z2752 50),Z4804,(R Z6230 u74 74)⟩,⟨⟨(R u116 (R u98 Z1858 98) 116),(R (R Z7557 u118 118) u119 119),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,Z3115,Z5186,(R Z6678 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15608 ok15608)
