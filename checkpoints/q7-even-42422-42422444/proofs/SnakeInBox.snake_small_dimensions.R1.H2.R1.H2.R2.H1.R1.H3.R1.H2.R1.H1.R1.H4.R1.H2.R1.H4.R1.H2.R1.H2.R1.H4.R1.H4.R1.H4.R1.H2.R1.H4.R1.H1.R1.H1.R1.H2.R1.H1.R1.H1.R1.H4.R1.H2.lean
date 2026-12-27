import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s31558 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3285391) (lf 2113540) (lf 2113540)) (node (lf 26940786663433) (lf 6198808653873847435288) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033081294923) (lf 88520216551438) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200706608) (lf 9002749775282748817420) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 112711552868493) (lf 963859940656201752) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702697) (lf 7527082313574408159256) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 141303753916436) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 17114833115) (lf 91262015422484) (lf 17114833115) (lf 17114833115))) (node (node (lf 47832447049751) (lf 1116987276527599660) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 7895981168451274506268) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 17247862834) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 945847186716147734) (lf 3244301) (lf 3244301))) (node (node (lf 34636696870927) (lf 1144046257687216240) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 7896134291938117009438) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 7453178234893030866952) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 9002902910864219226148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 6862900447727854010392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832738507) (lf 1107974028146950152) (lf 14832738507) (lf 14832738507)) (node (lf 8389566517) (lf 945832894810177548) (lf 8389566517) (lf 8389566517))) (node (node (lf 96217938927759) (lf 954852741669879836) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579221) (lf 7600896311467144855576) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262711230484) (lf 135247849332758) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 14020102025498824769596) (lf 891802890870751252) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 118757994471560) (lf 918833290969448500) (lf 118757994471560) (lf 118757994471560)) (node (lf 4094124083) (lf 9150422815860589019164) (lf 4094124083) (lf 4094124083)) (node (lf 12765570287955625000986) (lf 1157540566511796298) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326231) (lf 1098993765584617494) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104910) (lf 6715317483540607893520) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 9150485872852442087464) (lf 1564833) (lf 1564833)) (node (lf 1056857) (lf 891787497708077064) (lf 1056857) (lf 1056857)) (node (lf 3211591) (lf 1107976775717503014) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098951421956) (lf 3473791) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90673421238059478307602444) (lf 7379454317788934766616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 88520215658510) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 1098956382188781582) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 954852741804097566) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 7896134288639582126104) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1098966830100152346) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089183) (lf 134148203626516) (lf 2089183) (lf 2089183))) (node (node (lf 102814874558611) (lf 1116992774085738550) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107757) (lf 7379454321087469649950) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 630578716099051528) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 891797393312727066) (lf 3490077) (lf 3490077))) (node (node (lf 29139809902597) (lf 7527028265980833103888) (lf 29139809902597) (lf 29139809902597)) (node (lf 1736904) (lf 9371756731943835041836) (lf 1736904) (lf 1736904)) (node (lf 9445732885817342951584) (lf 9076743914961557405704) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490125) (lf 108858899480626) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13624270987) (lf 981874338628845584) (lf 13624270987) (lf 13624270987)) (node (lf 11879702671) (lf 7895981166252251250712) (lf 11879702671) (lf 11879702671)) (node (lf 7583965261) (lf 90170758299668) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371592886) (lf 78072573739022) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14161240211) (lf 963862690173468712) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 7379409283991684235292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917878962176198) (lf 1107975679092113444) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3252619) (lf 1108019656671526932) (lf 3252619) (lf 3252619))) (node (node (lf 33537050976269) (lf 1144026466477916236) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341791) (lf 7896017198347805163550) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 738665108095533064) (lf 14832803997) (lf 14832803997)) (node (lf 3506473) (lf 747687701452734500) (lf 3506473) (lf 3506473))) (node (node (lf 1324087980348211239) (lf 7600842263873569800208) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661570228358) (lf 7896026217641687826484) (lf 117661570228358) (lf 117661570228358)) (node (lf 7584194637) (lf 909804095509004300) (lf 7584194637) (lf 7584194637)) (node (lf 3359067) (lf 9002956972751445442630) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 10920724719606218129416) (lf 6715317487938654404632) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410416455883) (lf 630578723279699976) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974481) (lf 891789696731332620) (lf 1974481) (lf 1974481))) (node (node (lf 918828891648401546) (lf 1134996726496591896) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686289) (lf 9150395792063801491480) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 91268122460182) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980336827) (lf 7247937556) (lf 16980336827) (lf 16980336827))) (node (node (lf 1252047979033116695) (lf 819750800632234030) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639157) (lf 7527055294175667142684) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 135250735710258) (lf 14564368585) (lf 14564368585)) (node (lf 3440913) (lf 108856349179926) (lf 3440913) (lf 3440913))) (node (node (lf 52228882882575) (lf 6346364587667236257808) (lf 52228882882575) (lf 52228882882575)) (node (lf 516153) (lf 8855419026968287068190) (lf 516153) (lf 516153)) (node (lf 14967038159) (lf 7305649318299359805448) (lf 14967038159) (lf 14967038159)) (node (lf 3359035) (lf 9002920925262728740900) (lf 3359035) (lf 3359035)))) (node (node (node (lf 891803995215036551) (lf 3219847) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 19998916652) (lf 7822131139562495524888) (lf 19998916652) (lf 19998916652)) (node (lf 990906280989769868) (lf 141296639574028) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104933028083) (lf 9076897039547911536652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113811198828687) (lf 1116982328255512604) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987412501) (lf 9297996766251510611992) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206611) (lf 738678859909857306) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549821) (lf 1098968476816801812) (lf 16980549821) (lf 16980549821))) (node (node (lf 32437673631771) (lf 1080962877555081268) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 7822338307344378200092) (lf 12685107355) (lf 12685107355)) (node (lf 121510733373595) (lf 1107996569813041226) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473689) (lf 1108019656671526934) (lf 3473689) (lf 3473689))) (node (node (lf 270365) (lf 7822122127965194256400) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 7527055302971760164908) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 1098953083654127624) (lf 1827025) (lf 1827025)) (node (lf 3342663) (lf 9076689888258703278118) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110511187435657) (lf 734172510832263184) (lf 110511187435657) (lf 110511187435657)) (node (lf 103365905588388) (lf 7895963151853741735960) (lf 103365905588388) (lf 103365905588388)) (node (lf 13893197967) (lf 747686058359308302) (lf 13893197967) (lf 13893197967)) (node (lf 69826975031351) (lf 9002704740385986658318) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072136) (lf 1116982328389730334) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772698647) (lf 9371873814539030609944) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 747687706754334756) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056895) (lf 108858899480596) (lf 1056895) (lf 1056895))) (node (node (lf 120409073885339) (lf 981886984287633466) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 6641602572536254922782) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 7305541231908302716936) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 7453376403172240179226) (lf 3440927) (lf 3440927))) (node (node (lf 3020201989) (lf 6715389541134645952528) (lf 3020201989) (lf 3020201989)) (node (lf 1468220762757857351) (lf 8855274919476792344620) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 892965) (lf 6051171644292049518604) (lf 892965) (lf 892965)) (node (lf 3539279) (lf 1098989367538040882) (lf 3539279) (lf 3539279)))) (node (node (node (lf 24740957921293) (lf 1144003925214478352) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697969049742) (lf 6862972505321892069400) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 141298384551956) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393785) (lf 891790798793261070) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190542357) (lf 1134999476013858856) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974287311014) (lf 7895918118056491204636) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568553951430) (lf 891803996489564198) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 1107970178647539734) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 1135020366734786638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 7379535385880762466334) (lf 8523341879) (lf 8523341879)) (node (lf 9298154428528259072156) (lf 945830694041583624) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3260715) (lf 747687705345048612) (lf 3260715) (lf 3260715))) (node (node (lf 100617059377319) (lf 7527109330774125920272) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 8043618185729653817398) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 1107962482066096140) (lf 7315497005) (lf 7315497005)) (node (lf 3318163) (lf 9076897071433748742214) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 872488965) (lf 3211639) (lf 872488965) (lf 872488965)) (node (lf 11342766245) (lf 7600761203478323494936) (lf 11342766245) (lf 11342766245)) (node (lf 119860459298954) (lf 88519813021704) (lf 119860459298954) (lf 119860459298954)) (node (lf 2023667) (lf 1098955282677383180) (lf 2023667) (lf 2023667))) (node (node (lf 25840603766799) (lf 774708756574732316) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 7600878297068635340824) (lf 16174686353) (lf 16174686353)) (node (lf 981902380739747986) (lf 108862456250390) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139654890143930) (lf 747682203089190932) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 48929945346069) (lf 927837191689322542) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622761) (lf 7896017197248293535772) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 945864784204152902) (lf 14564270233) (lf 14564270233)) (node (lf 3178773) (lf 134148203626518) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614550798350) (lf 7600743184681767469072) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 6641602578033813061672) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 9002749773083725561864) (lf 14966972575) (lf 14966972575)) (node (lf 3350935) (lf 9076743930354720194596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338245) (lf 3441021) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288702989) (lf 9150296712871999160344) (lf 3288702989) (lf 3288702989)) (node (lf 43435743043599) (lf 1157515273583230988) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028021) (lf 945833992576466958) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842271574581174410) (lf 774708756708950046) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702591025317) (lf 7896107267041817853976) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 891801247240732698) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1720445434923499614) (lf 945847186716147732) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 1270046982769180699) (lf 837769597188259894) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124085) (lf 8043744272225569259548) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 1157559258746617938) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 7748371185964799000602) (lf 3244315) (lf 3244315))) (node (node (lf 1319069) (lf 9297861653864642740240) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 7379508371979579588652) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 891787500258377736) (lf 1810641) (lf 1810641)) (node (lf 3539273) (lf 945847188461338662) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900803498022609030) (lf 783715955024183312) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 846773498580074636) (lf 9297915701458217795608) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972559) (lf 945844441963970574) (lf 14966972559) (lf 14966972559)) (node (lf 136905775538391) (lf 7305649321597894688782) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 114908697059469) (lf 783718705078321192) (lf 114908697059469) (lf 114908697059469)) (node (lf 65425170161715) (lf 9371909843336049639448) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426780905495) (lf 891802896977936420) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105599) (lf 111057922768916) (lf 2105599) (lf 2105599))) (node (node (lf 6862900449933387776138) (lf 963880282359513160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980091061) (lf 7895981169550786134046) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 639585915219591176) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 909811794372542490) (lf 3309861) (lf 3309861))) (node (node (lf 810742502202319010) (lf 7600833256674315042832) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 179226167328839) (lf 9150485875051465343020) (lf 179226167328839) (lf 179226167328839)) (node (lf 16712081577) (lf 639588120148426764) (lf 16712081577) (lf 16712081577)) (node (lf 3277139) (lf 1108000964973576242) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42334217805837) (lf 774708756306296856) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719377) (lf 7822203197156533583896) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 108862456250388) (lf 14027432137) (lf 14027432137)) (node (lf 16712130805) (lf 9002920913168100835342) (lf 16712130805) (lf 16712130805))) (node (node (lf 46731190509573) (lf 819749701120606252) (lf 46731190509573) (lf 46731190509573)) (node (lf 135252682399910) (lf 9297870667660967264284) (lf 135252682399910) (lf 135252682399910)) (node (lf 8120901719) (lf 91270270517286) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 909817289648668694) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084556) (lf 981902377450422358) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325111) (lf 7896044219945569435678) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 738665108095549448) (lf 8523604059) (lf 8523604059)) (node (lf 3440941) (lf 909817289648783396) (lf 3440941) (lf 3440941))) (node (node (lf 819750800968704162) (lf 7896125277042280857616) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14564270279) (lf 8043735281518988918842) (lf 14564270279) (lf 14564270279)) (node (lf 17114734767) (lf 693631315676971020) (lf 17114734767) (lf 17114734767)) (node (lf 3473761) (lf 1098989367538319434) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 6346391613663047041048) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710733) (lf 88519813251080) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 9002902897670079692812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1216014783430656015) (lf 837759151358033948) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 168229171789875) (lf 9150404799263056248856) (lf 168229171789875) (lf 168229171789875)) (node (lf 1744981) (lf 115459526115350) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 945840589646282772) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 1144009973803499566) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 7600896313666168111132) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278219) (lf 1098987171535028294) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211543) (lf 1107994367903711254) (lf 3211543) (lf 3211543))) (node (node (lf 122608365592731) (lf 6198808649475800924176) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788214909369626001440) (lf 7379517376979811090472) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 7748380183268449107976) (lf 778321) (lf 778321)) (node (lf 3473729) (lf 891803990382493734) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009357) (lf 6420223625954293252120) (lf 4094009357) (lf 4094009357)) (node (lf 14027448519) (lf 909815644810723340) (lf 14027448519) (lf 14027448519)) (node (lf 1135043461982863540) (lf 693632409685639182) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9346855575561) (lf 837759151492251678) (lf 9346855575561) (lf 9346855575561)) (node (lf 134153036562613) (lf 9298059816646293913624) (lf 134153036562613) (lf 134153036562613)) (node (lf 48934106587159) (lf 909811795781828634) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093889002893308837950) (lf 108856349179924) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 87421711769747) (lf 954863187500105782) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094074925) (lf 9371927859933582409756) (lf 4094074925) (lf 4094074925)) (node (lf 14698569883) (lf 135250735710316) (lf 14698569883) (lf 14698569883)) (node (lf 3375389) (lf 747682203894595610) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 7526983229984559317008) (lf 1368227) (lf 1368227)) (node (lf 14295867593) (lf 7896017206044386557996) (lf 14295867593) (lf 14295867593)) (node (lf 2105561) (lf 909801898767892488) (lf 2105561) (lf 2105561)) (node (lf 3260747) (lf 1107976775717978150) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597722763) (lf 900809545336029200) (lf 9597722763) (lf 9597722763)) (node (lf 4228243495) (lf 7379472332187444281368) (lf 4228243495) (lf 4228243495)) (node (lf 5436465225) (lf 10804707348) (lf 5436465225) (lf 5436465225)) (node (lf 140204310192311) (lf 9076536752677232869390) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674566190327676371080) (lf 900812295390167080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307581975) (lf 6420178592157042720796) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1157540563961659428) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 1098993765584617492) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 927853684363739212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298010295745849426076) (lf 8043564129339985739806) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353243) (lf 7748272096877392019464) (lf 16980353243) (lf 16980353243)) (node (lf 3309863) (lf 9076743924857162055706) (lf 3309863) (lf 3309863))) (node (node (lf 98967590576290) (lf 8855211853688846254096) (lf 98967590576290) (lf 98967590576290)) (node (lf 118211393151111) (lf 8855392013067104190508) (lf 118211393151111) (lf 118211393151111)) (node (lf 16644964520) (lf 738667307118788620) (lf 16644964520) (lf 16644964520)) (node (lf 3391829) (lf 7748542346939895201862) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112710479093899) (lf 837759151089598488) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288670225) (lf 9297942723055982067736) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 115459526115348) (lf 14027399313) (lf 14027399313)) (node (lf 16712114361) (lf 1098956382189486094) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182981059645553156100) (lf 954857689941966892) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825655833) (lf 6641602571436743295004) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 1157560355305472038) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 1107975676205760534) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 1144031964036055126) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9297996769550045495326) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 909801896485765128) (lf 6376054815) (lf 6376054815)) (node (lf 3227955) (lf 1107975676205875236) (lf 3227955) (lf 3227955))) (node (node (lf 1384489) (lf 7896134284241535614992) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 9371927876426256826426) (lf 14564270217) (lf 14564270217)) (node (lf 17047617710) (lf 7305649320498383061004) (lf 17047617710) (lf 17047617710)) (node (lf 3457381) (lf 1108000964973789266) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 6346382606463792283672) (lf 31338833174537) (lf 31338833174537)) (node (lf 181424653697099) (lf 88521021857818) (lf 181424653697099) (lf 181424653697099)) (node (lf 13577380161132188794928) (lf 9076536751577721241612) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112711552966797) (lf 981874339165716504) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 7600869289869380583448) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 88521021014038) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114833083) (lf 3355623444) (lf 17114833083) (lf 17114833083))) (node (node (lf 1252030385236410391) (lf 1135001675037114412) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825541145) (lf 8043555121041219354652) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 134151224066098) (lf 14564384969) (lf 14564384969)) (node (lf 3211535) (lf 91266713174038) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915343) (lf 1144050655733727352) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 8043708244528061857822) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 693629116653715464) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 9076689887159191650340) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 3959808045) (lf 7379409281792660979736) (lf 3959808045) (lf 3959808045)) (node (lf 13758980237) (lf 725157614727577612) (lf 13758980237) (lf 13758980237)) (node (lf 68727329169461) (lf 9076743917160580661260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113810124972175) (lf 963859940924637212) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538661834789) (lf 7896044216647034552344) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368595) (lf 135250735710230) (lf 14564368595) (lf 14564368595)) (node (lf 14020102025498287898684) (lf 909817289648668692) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 118759605141657) (lf 927840490224205876) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228341811) (lf 9297996768450533867548) (lf 4228341811) (lf 4228341811)) (node (lf 12765570287955624935450) (lf 111061479817290) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3375385) (lf 1108000964973576214) (lf 3375385) (lf 3375385))) (node (node (lf 999903581619609742) (lf 6862891436130552741904) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105535) (lf 9298059825442386935848) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 909801896485994504) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227975) (lf 7748524314949199642662) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205152083120300036) (lf 3506559) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 97318390243469) (lf 7527028270378879615000) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 88520215674894) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511255) (lf 1107963581577740302) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26939175837705) (lf 963859941058854942) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 8043708241229526974488) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641470487) (lf 1107974029354909722) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089151) (lf 135247849472020) (lf 2089151) (lf 2089151))) (node (node (lf 120407060603027) (lf 1135007172595253302) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107741) (lf 7895963155152276619294) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 6051162634893771505672) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 909811792090644506) (lf 3522845) (lf 3522845))) (node (node (lf 3557105701) (lf 7895963147455695224848) (lf 3557105701) (lf 3557105701)) (node (lf 1736908) (lf 7379535393577343860780) (lf 1736908) (lf 1736908)) (node (lf 1990819) (lf 1098953083654602760) (lf 1990819) (lf 1990819)) (node (lf 3359055) (lf 1098987168514752562) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624369291) (lf 1080953530431176720) (lf 13624369291) (lf 13624369291)) (node (lf 12819226791) (lf 8043555118842196099096) (lf 12819226791) (lf 12819226791)) (node (lf 7583965257) (lf 90168610816020) (lf 7583965257) (lf 7583965257)) (node (lf 1144050111280234678) (lf 1098956382189010958) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14094123155) (lf 981877088682983464) (lf 14094123155) (lf 14094123155)) (node (lf 135802102669479) (lf 7526983236581629083676) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 1107975676944629796) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3260675) (lf 747682203089190934) (lf 3260675) (lf 3260675))) (node (node (lf 85835946946058649289785356) (lf 963883580894396494) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341883) (lf 8043591150937750011934) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 747672307484491784) (lf 16980353229) (lf 16980353229)) (node (lf 3162411) (lf 7305658340891777351716) (lf 3162411) (lf 3162411))) (node (node (lf 161631296618535) (lf 7895990169053459496976) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 8043618184630142189620) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 945832893064839180) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391835) (lf 9076743949046417866822) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 97318121824421) (lf 6862891440528599253016) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416439435) (lf 725157614459142152) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 909804095509250060) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828892453707914) (lf 1144003925751349272) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174686381) (lf 6863008534118911098904) (lf 16174686381) (lf 16174686381)) (node (lf 118211795902611) (lf 141298384551958) (lf 118211795902611) (lf 118211795902611)) (node (lf 17114554555) (lf 134148203397140) (lf 17114554555) (lf 17114554555))) (node (node (lf 1253401) (lf 837765199141748782) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 7600842270470639566876) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 141303753916466) (lf 16711885013) (lf 16711885013)) (node (lf 3457297) (lf 111055640870934) (lf 3457297) (lf 3457297))) (node (node (lf 86440483642843358226989070) (lf 6420151563962208682000) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516145) (lf 9150566932148176764958) (lf 516145) (lf 516145)) (node (lf 17114587351) (lf 7453223270889304653832) (lf 17114587351) (lf 17114587351)) (node (lf 3391803) (lf 9076707901557701165092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 19998916654) (lf 7895918115857467949080) (lf 19998916654) (lf 19998916654)) (node (lf 1695823) (lf 88520081457164) (lf 1695823) (lf 1695823)) (node (lf 139104664576213) (lf 738668406630416398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6420178585566483398790) (lf 1134996726765027356) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 9371783742546483036184) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416787) (lf 1157515274522755098) (lf 16443416787) (lf 16443416787)) (node (lf 16980353213) (lf 1107975676205760532) (lf 16980353213) (lf 16980353213))) (node (node (lf 50029859676187) (lf 1116991674574110772) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325083) (lf 7896125283639350624284) (lf 12819325083) (lf 12819325083)) (node (lf 14967070931) (lf 1157560357721391178) (lf 14967070931) (lf 14967070931)) (node (lf 3490073) (lf 6125057707475405668378) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 7895909104260166680592) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 7600842279266732589100) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 1107960283043086344) (lf 2105567) (lf 2105567)) (node (lf 3424585) (lf 909818391442309158) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261177481) (lf 734173610343907344) (lf 110512261177481) (lf 110512261177481)) (node (lf 96768634421388) (lf 8043537104443686584344) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966972615) (lf 88520215904270) (lf 14966972615) (lf 14966972615)) (node (lf 1684415537923154006) (lf 9076491716680959082510) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 82209907429036952849055752) (lf 1134996726899245086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424767508519) (lf 7896161310237346398232) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907527) (lf 1157516374705487908) (lf 65427317907527) (lf 65427317907527)) (node (lf 1056893) (lf 1098987168514752532) (lf 1056893) (lf 1056893))) (node (node (lf 120407194820755) (lf 1116994973108994106) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091067) (lf 6862963501421172195358) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 7748263089678137262088) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 891797395863027738) (lf 3473695) (lf 3473695))) (node (node (lf 3557072901) (lf 6862963493724590800912) (lf 3557072901) (lf 3557072901)) (node (lf 1468220762757857351) (lf 7896107278036934131756) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 958501) (lf 6124958620587021942796) (lf 958501) (lf 958501)) (node (lf 3162451) (lf 1107996566926999602) (lf 3162451) (lf 3162451)))) (node (node (node (lf 42333143965709) (lf 734172511369134104) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 7379481339386699038744) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 10804936724) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950812216) (lf 9002902898769591320590) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29138736029701) (lf 1144006675268616232) (lf 29138736029701) (lf 29138736029701)) (node (lf 135252682408119) (lf 8043492070646436053020) (lf 135252682408119) (lf 135252682408119)) (node (lf 1777753) (lf 909818394999078950) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 747687700647411734) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 1144027565989544014) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 7527109338470707314718) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 74774038609928) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 9002758795676143108132) (lf 3309867) (lf 3309867))) (node (node (lf 96218610196615) (lf 8043618164838932889616) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564270279) (lf 7896134305132256542774) (lf 14564270279) (lf 14564270279)) (node (lf 68726792233005) (lf 747674506507763724) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375457) (lf 945866979670638666) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 11879653543) (lf 7895909108658213191704) (lf 11879653543) (lf 11879653543)) (node (lf 119860593516682) (lf 725164211529007112) (lf 119860593516682) (lf 119860593516682)) (node (lf 16577880275) (lf 1107962482066341900) (lf 16577880275) (lf 16577880275))) (node (node (lf 43432789811215) (lf 783715955829489692) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 7822239225953552613400) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771796639890) (lf 141300532297750) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139654889947322) (lf 84665750994964) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 48929945346057) (lf 963865988708352046) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 8043591149838238384156) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 1157540566243360838) (lf 16711884953) (lf 16711884953)) (node (lf 3277077) (lf 135247849472022) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614550765582) (lf 7895891089861657165840) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466993) (lf 7527046293573482151976) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 9076536749378697986056) (lf 17114587295) (lf 17114587295)) (node (lf 3375425) (lf 1098968476817391652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666164741) (lf 3473789) (lf 22541666164741) (lf 22541666164741)) (node (lf 7315267629) (lf 9297870665461944008728) (lf 7315267629) (lf 7315267629)) (node (lf 12322848423588720623630) (lf 747686058225090572) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 136905641074869) (lf 78072573493262) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7600842271574581174406) (lf 783715955963707422) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702859460773) (lf 8043681219631762702360) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 891797397272313882) (lf 1761367) (lf 1761367)) (node (lf 1720445434923499582) (lf 91266713174036) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 1270064574955225115) (lf 900819991971561526) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094124077) (lf 8855419025868775440412) (lf 4094124077) (lf 4094124077)) (node (lf 14967070875) (lf 1108000967859552338) (lf 14967070875) (lf 14967070875)) (node (lf 3277083) (lf 738675008532152346) (lf 3277083) (lf 3277083))) (node (node (lf 1319065) (lf 9371648630159615164432) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 7527082324569524437036) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 9002902895471056437256) (lf 2105565) (lf 2105565)) (node (lf 3162443) (lf 9002956955159259398182) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900812294115631238) (lf 810737552788455440) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1433647) (lf 9371702677753190219800) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 88520216379406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204444672215) (lf 7748371179367729233934) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97316511015049) (lf 810740302842593320) (lf 97316511015049) (lf 97316511015049)) (node (lf 30239992635415) (lf 9372062965723380514840) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 891802894830452772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105597) (lf 1098989367538040852) (lf 2105597) (lf 2105597))) (node (node (lf 8043492070650799079562) (lf 1117002669690388552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 8043555122140730982430) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 639585915353808904) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 9002920919765170602010) (lf 3211559) (lf 3211559))) (node (node (lf 810742502202319010) (lf 7822194185559232315408) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 118211393167559) (lf 7600977387255553949740) (lf 118211393167559) (lf 118211393167559)) (node (lf 16174882985) (lf 9076437672385918910476) (lf 16174882985) (lf 16174882985)) (node (lf 3293523) (lf 134148204101682) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9887797121270329483268) (lf 783715955561054232) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703087) (lf 7895990173451506008088) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 141300532297748) (lf 16174948557) (lf 16174948557)) (node (lf 16712130777) (lf 945833994321805326) (lf 16712130777) (lf 16712130777))) (node (node (lf 46732801187861) (lf 900814494413422636) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 141298385125414) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 945846087204503574) (lf 3482023) (lf 3482023))) (node (node (lf 990895282853224602) (lf 1080981569252753494) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 8043618172535514284062) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 747672307484508168) (lf 6376087583) (lf 6376087583)) (node (lf 3506477) (lf 945846087204618276) (lf 3506477) (lf 3506477))) (node (node (lf 783718705347707014) (lf 8043699229632225706000) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490512009) (lf 8855419042361449857082) (lf 13490512009) (lf 13490512009)) (node (lf 16174932143) (lf 9076491715581447454732) (lf 16174932143) (lf 16174932143)) (node (lf 3490145) (lf 1107996566927278154) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 11879653541) (lf 6420178589958019465240) (lf 11879653541) (lf 11879653541)) (node (lf 12249124504285802504204) (lf 1157533965012746248) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727597867061) (lf 9076689873965052117004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1216014783430770703) (lf 900809546141335580) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 168229171806259) (lf 9297978751853001097240) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158293) (lf 141301337702422) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366077) (lf 1107970178647539732) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107210760) (lf 819754099167117364) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 7822257242551085383708) (lf 16711622809) (lf 16711622809)) (node (lf 51133398212635) (lf 1107994370789785670) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227927) (lf 111057922768918) (lf 3227927) (lf 3227927))) (node (node (lf 855771900802187406) (lf 6346382602065745772560) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564861) (lf 8043618178033072422952) (lf 1564861) (lf 1564861)) (node (lf 1056863) (lf 747672312182259720) (lf 1056863) (lf 1056863)) (node (lf 3506497) (lf 945847186716246054) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315365933) (lf 6641584554839210524696) (lf 7315365933) (lf 7315365933)) (node (lf 114912858267791) (lf 945844441829752844) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117027414004367540) (lf 78068681195534) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 26939175854093) (lf 900809546275553310) (lf 26939175854093) (lf 26939175854093)) (node (lf 134152768102564) (lf 9371846792941266337816) (lf 134152768102564) (lf 134152768102564)) (node (lf 65426915254343) (lf 945844442769276954) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089207) (lf 111055640870932) (lf 2089207) (lf 2089207))) (node (node (lf 87421711769739) (lf 963870386754863158) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094074909) (lf 6641584558137745408030) (lf 4094074909) (lf 4094074909)) (node (lf 14698504347) (lf 141303753916524) (lf 14698504347) (lf 14698504347)) (node (lf 3391773) (lf 7305658335394219212826) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 7600770206279531741200) (lf 1351717) (lf 1351717)) (node (lf 14228750536) (lf 8043591158634331406380) (lf 14228750536) (lf 14228750536)) (node (lf 1777825) (lf 9002920909869565952008) (lf 1777825) (lf 1777825)) (node (lf 3293515) (lf 9076897053841562697766) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10403029131) (lf 918823943845543952) (lf 10403029131) (lf 10403029131)) (node (lf 3154436111) (lf 7527046284777389129752) (lf 3154436111) (lf 3154436111)) (node (lf 7583965263) (lf 88521021014036) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822294) (lf 9002758783581515202574) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 7674638256168252850316) (lf 918826693899681832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65425170161687) (lf 6641539521041959993372) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804653068499) (lf 1098968479837356068) (lf 135804653068499) (lf 135804653068499)) (node (lf 3195139) (lf 1108000964973576212) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 963882481382768716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 639585921125171208) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 1098962979259252762) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 9150359758868735950864) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 8855419034664868462636) (lf 117661570236615) (lf 117661570236615)) (node (lf 16107765928) (lf 747674506507747340) (lf 16107765928) (lf 16107765928)) (node (lf 3424597) (lf 909835983628353606) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112711552835723) (lf 900809545872900120) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 9371729699350954491928) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 115457378631700) (lf 16174948497) (lf 16174948497)) (node (lf 16711884985) (lf 1107963581578444814) (lf 16711884985) (lf 16711884985))) (node (node (lf 30238650343447) (lf 963864889196724268) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639543) (lf 6862963500321660567580) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 108862456250418) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 91262820859926) (lf 3178761) (lf 3178761))) (node (node (lf 17044242358287) (lf 1144034163059310682) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 9371783745845017919518) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 74774038626312) (lf 8523604047) (lf 8523604047)) (node (lf 3277107) (lf 7453376408669798318116) (lf 3277107) (lf 3277107))) (node (node (lf 26940786663461) (lf 8043708236831480463376) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646729) (lf 9298113888429124780108) (lf 1646729) (lf 1646729)) (node (lf 16107815086) (lf 7453223273088327909388) (lf 16107815086) (lf 16107815086)) (node (lf 3178861) (lf 9076897078030818508882) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145828) (lf 6420169582758764707864) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 181425459003467) (lf 91270270689318) (lf 181425459003467) (lf 181425459003467)) (node (lf 1657395039200477232) (lf 747674511205515276) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 774704907479523466) (lf 1080953530968047640) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16174686383) (lf 7896017195049270280216) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 90170758299670) (lf 185823505580115) (lf 185823505580115)) (node (lf 16980533467) (lf 108856348950548) (lf 16980533467) (lf 16980533467))) (node (node (lf 1252047977422454807) (lf 1144008874291871788) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639529) (lf 9371720694350722990108) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 141303619682354) (lf 16711885015) (lf 16711885015)) (node (lf 3244303) (lf 1098969576328445974) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431771) (lf 1144052854756982908) (lf 52231030431771) (lf 52231030431771)) (node (lf 9371806279240076607646) (lf 8043735266125826129950) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 6125057697579801018376) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 7748542328248197529636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 163831125229612) (lf 7526983234382605828120) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027432077) (lf 88520081440780) (lf 14027432077) (lf 14027432077)) (node (lf 7852433461) (lf 1098955282677858316) (lf 7852433461) (lf 7852433461))) (node (node (lf 113811198713999) (lf 981874339434151964) (lf 113811198713999) (lf 113811198713999)) (node (lf 29140480991253) (lf 8043618169236979400728) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771155) (lf 135248588226582) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792886373586534460) (lf 945846087204503572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 972878685320454280) (lf 954862087988478004) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3959840795) (lf 9371783744745506291740) (lf 3959840795) (lf 3959840795)) (node (lf 14832853203) (lf 141300801044554) (lf 14832853203) (lf 14832853203)) (node (lf 3408153) (lf 134148204101654) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 7526974222785304559632) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 7896134297435675148328) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 945830694041829384) (lf 1827037) (lf 1827037)) (node (lf 3260743) (lf 891803992932794406) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205152083657170948) (lf 3539327) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915460010125) (lf 7600815246673852039192) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 725164211931660302) (lf 14966972619) (lf 14966972619)) (node (lf 69827109511223) (lf 6051225688587089690638) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361882121) (lf 981874339568369694) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796951) (lf 9150512885654113337368) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003847) (lf 747687700647411745) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783935) (lf 909835981346619412) (lf 17114783935) (lf 17114783935))) (node (node (lf 102814874558603) (lf 1144014371850010678) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107381) (lf 8043537107742221467678) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 6124949611188743929864) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 1098962979258777626) (lf 3359007) (lf 3359007))) (node (node (lf 2751766533) (lf 6420241635954756255760) (lf 2751766533) (lf 2751766533)) (node (lf 1630279) (lf 7527109346167288709164) (lf 1630279) (lf 1630279)) (node (lf 1982626) (lf 639588114242846732) (lf 1982626) (lf 1982626)) (node (lf 3408207) (lf 1107994367903711282) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1155085) (lf 1116982327450206224) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 6641611576436974796824) (lf 11745419407) (lf 11745419407)) (node (lf 5436416017) (lf 141298250317844) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 1107963581577969678) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 1080956280485314600) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802505322663) (lf 7600770212876601507868) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068102) (lf 91270270042150) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3285391) (lf 84665750994966) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 981897979403911246) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228309039) (lf 7896026205547059920926) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 74770146295816) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 7453232293481722200100) (lf 3195179) (lf 3195179))) (node (node (lf 161631833489447) (lf 7527091316375616405520) (lf 161631833489447) (lf 161631833489447)) (node (lf 12101460473106039095304) (lf 8043744285419708792884) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68727060930605) (lf 76973061865484) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 1098987168515063878) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 7379400274593406222360) (lf 101716168335525) (lf 101716168335525)) (node (lf 119860593524939) (lf 88519813005320) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007283) (lf 945832893065084940) (lf 2007283) (lf 2007283))) (node (node (lf 918828892453732493) (lf 734173611149213724) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879653521) (lf 7379517368183718068248) (lf 11879653521) (lf 11879653521)) (node (lf 120410819158163) (lf 10804936726) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309248187) (lf 135247849242644) (lf 16309248187) (lf 16309248187))) (node (node (lf 13745439023113) (lf 900815593925050414) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 8043564128240474112028) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 909835987185123398) (lf 14564368537) (lf 14564368537)) (node (lf 3490065) (lf 115454224252950) (lf 3490065) (lf 3490065))) (node (node (lf 86441664234464075638292494) (lf 6862873421732043227152) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1056831) (lf 9298140884738121613342) (lf 1056831) (lf 1056831)) (node (lf 14967038111) (lf 7748371176069194350600) (lf 14967038111) (lf 14967038111)) (node (lf 3506491) (lf 945846088949710884) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13745036271621) (lf 3391869) (lf 13745036271621) (lf 13745036271621)) (node (lf 1417261) (lf 8043492068447412797464) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 725164211797442572) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576181) (lf 78068681179150) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7600770206283894702214) (lf 1144003926019784732) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93089501971846011145191444) (lf 7600959361861928157208) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443449557) (lf 747686059164614682) (lf 16443449557) (lf 16443449557)) (node (lf 1153060609204125884) (lf 91262820859924) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 50031738724379) (lf 1135006073083625524) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222637210) (lf 9298077833243826683932) (lf 104466222637210) (lf 104466222637210)) (node (lf 122610245066907) (lf 141301337915474) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 7305649328194964455450) (lf 3522841) (lf 3522841))) (node (node (lf 270353) (lf 8043483056850111528976) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 6715425585324827770924) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 7453376393276635529224) (lf 1826977) (lf 1826977)) (node (lf 3457353) (lf 9002920926362240368678) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261243017) (lf 756694357259911184) (lf 110512261243017) (lf 110512261243017)) (node (lf 103365905588364) (lf 8855193843688383250456) (lf 103365905588364) (lf 103365905588364)) (node (lf 122609439662223) (lf 891801246435426318) (lf 122609439662223) (lf 122609439662223)) (node (lf 1684412239320891446) (lf 6125057700878335901710) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 79724190736521) (lf 1144003926154002462) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 8043744270026546003992) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641372183) (lf 90170758414372) (lf 52232641372183) (lf 52232641372183)) (node (lf 1056889) (lf 1107994367903711252) (lf 1056889) (lf 1056889))) (node (node (lf 102815008776331) (lf 1135009371618508858) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685058221) (lf 7527046288075924013086) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 630578721870413832) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 9076689881661633511450) (lf 3490079) (lf 3490079))) (node (node (lf 10773132750418941878276) (lf 7379472327789397770256) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 179225630408775) (lf 8043681230626878980140) (lf 179225630408775) (lf 179225630408775)) (node (lf 195720855257124) (lf 639588116256112652) (lf 195720855257124) (lf 195720855257124)) (node (lf 3195219) (lf 115455969345586) (lf 3195219) (lf 3195219)))) (node (node (node (lf 42334217707533) (lf 734173610880778264) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 7527055291976643887128) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 8657453076) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259286072) (lf 9076689875064563744782) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 46730922074117) (lf 783720904101576748) (lf 46730922074117) (lf 46730922074117)) (node (lf 135252279746726) (lf 8855148809891132719132) (lf 135252279746726) (lf 135252279746726)) (node (lf 5973401685) (lf 1157536166049300518) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 90163309215766) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 963886879429279828) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 7600896314765679738910) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 1098953083653881864) (lf 6376087639) (lf 6376087639)) (node (lf 3326251) (lf 9076545771971115532324) (lf 3326251) (lf 3326251))) (node (node (lf 100616656707719) (lf 9297996761853464100880) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646791) (lf 8043681238323460374586) (lf 1646791) (lf 1646791)) (node (lf 13429788193594314162220) (lf 1107962482066112524) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3408225) (lf 9002956974950468698186) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 2483101701) (lf 3277175) (lf 2483101701) (lf 2483101701)) (node (lf 12416524455) (lf 8043483061248158040088) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 738678858701897736) (lf 1679437) (lf 1679437)) (node (lf 1990867) (lf 7453376395475658784780) (lf 1990867) (lf 1990867))) (node (node (lf 43433863553039) (lf 810737553593761820) (lf 43433863553039) (lf 43433863553039)) (node (lf 1378133375436881971) (lf 7896026202248525037592) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1089990970819895442) (lf 111061479538710) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 138554707230906) (lf 891797393312530452) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 31337759285257) (lf 1080959579020197934) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622837) (lf 6863008536317934354460) (lf 16711622837) (lf 16711622837)) (node (lf 9150562459341049888920) (lf 108862456561734) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3293461) (lf 945864778902454294) (lf 3293461) (lf 3293461))) (node (node (lf 105014032031887) (lf 8043465042451602014224) (lf 105014032031887) (lf 105014032031887)) (node (lf 1056825) (lf 8855211866882985787432) (lf 1056825) (lf 1056825)) (node (lf 9371950412022486253726) (lf 747672308289945608) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3408193) (lf 1107975676206350372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852209157) (lf 3506557) (lf 40133852209157) (lf 40133852209157)) (node (lf 3020201997) (lf 9371657641756916432920) (lf 3020201997) (lf 3020201997)) (node (lf 14027448523) (lf 88520081686540) (lf 14027448523) (lf 14027448523)) (node (lf 139104664330421) (lf 1098956382188765198) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7600842271574514024582) (lf 810737553727979550) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103366442524836) (lf 8855337958876459368472) (lf 103366442524836) (lf 103366442524836)) (node (lf 48934106587207) (lf 1157533966220705818) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093889002893308837950) (lf 1098969576328445972) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1270064576834273307) (lf 918834390481076278) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094124061) (lf 9150566931048665137180) (lf 4094124061) (lf 4094124061)) (node (lf 14698569931) (lf 1157560358258262098) (lf 14698569931) (lf 14698569931)) (node (lf 3293467) (lf 9002749782979330211866) (lf 3293467) (lf 3293467))) (node (node (lf 1319057) (lf 6346391609265000529936) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 7600869300864496861228) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 9076689871766028861448) (lf 1810593) (lf 1810593)) (node (lf 3195211) (lf 9076743931454231822374) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900812294652502150) (lf 819744752043212816) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719399) (lf 6420241640352802766872) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1098966829294845966) (lf 1712209) (lf 1712209)) (node (lf 140204444672183) (lf 738668411462385678) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114908697059465) (lf 819747502097350696) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 6198817663272125448220) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 1157536165915082788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105593) (lf 1107996566926999572) (lf 2105593) (lf 2105593))) (node (node (lf 8043618172539944263826) (lf 1135017068199903304) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16980091053) (lf 6862972508620426952734) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 6051171642093026263048) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 9076707896060143026202) (lf 3227943) (lf 3227943))) (node (node (lf 94569275629730) (lf 7895981161854204739600) (lf 94569275629730) (lf 94569275629730)) (node (lf 113812943986823) (lf 8043699245025388494892) (lf 113812943986823) (lf 113812943986823)) (node (lf 16711753897) (lf 76967290503180) (lf 16711753897) (lf 16711753897)) (node (lf 3342675) (lf 135247849947186) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9887797121271134789636) (lf 810737553325326360) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288703017) (lf 8043564126041450856472) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 111061479538708) (lf 14027432081) (lf 14027432081)) (node (lf 16712130745) (lf 9002956941965119864846) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801122309) (lf 918828892922937388) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825655861) (lf 6862945485923151052828) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 1098969579348983846) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 90167201529878) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939724) (lf 1117010366271782998) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 8855274911780210950174) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 74770146312200) (lf 6376054863) (lf 6376054863)) (node (lf 3162419) (lf 90167201644580) (lf 3162419) (lf 3162419))) (node (node (lf 819747502366670982) (lf 9150503874056812068880) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1712329) (lf 9150566947541339553850) (lf 1712329) (lf 1712329)) (node (lf 17114456239) (lf 6125057699778824273932) (lf 17114456239) (lf 17114456239)) (node (lf 3514795) (lf 9076897073632771997770) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 11342749833) (lf 6641539518842936737816) (lf 11342749833) (lf 11342749833)) (node (lf 14027432139) (lf 909815644542287880) (lf 14027432139) (lf 14027432139)) (node (lf 8121131061) (lf 909804097791148044) (lf 8121131061) (lf 8121131061))) (node (node (lf 87420906365067) (lf 918823944650850332) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 9371765728147973521432) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731860) (lf 10805411862) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14020102025498824900700) (lf 747687700647411732) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 84628054252200188107194376) (lf 837768497676632116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9150418326558640242840) (lf 8043618171436002656284) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909905995) (lf 1157560357452955718) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 1098989367538040854) (lf 3277079) (lf 3277079))) (node (node (lf 999887088878043278) (lf 6420169578360718196752) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1564857) (lf 7822320299542938452008) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 9002758780282980319240) (lf 761945) (lf 761945)) (node (lf 3522881) (lf 91266713272358) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234829) (lf 6715371531134182948888) (lf 7315234829) (lf 7315234829)) (node (lf 14027448463) (lf 1157540562351046668) (lf 14027448463) (lf 14027448463)) (node (lf 1135041812513849524) (lf 891790796242731022) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 44531361898509) (lf 918823944785068062) (lf 44531361898509) (lf 44531361898509)) (node (lf 134153036538020) (lf 7600977376260437671960) (lf 134153036538020) (lf 134153036538020)) (node (lf 48934106488855) (lf 1157540563290570778) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783967) (lf 115454224252948) (lf 17114783967) (lf 17114783967))) (node (node (lf 102815008792731) (lf 981884785264377910) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107765) (lf 6715371534432717832222) (lf 8389107765) (lf 8389107765)) (node (lf 8191345281055680184474) (lf 1108019659557224564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440925) (lf 7453232287984164061210) (lf 3440925) (lf 3440925))) (node (node (lf 29140078370853) (lf 7895918111459421437968) (lf 29140078370853) (lf 29140078370853)) (node (lf 14228750536) (lf 8855247897879028072492) (lf 14228750536) (lf 14228750536)) (node (lf 2105553) (lf 945830695786921992) (lf 2105553) (lf 2105553)) (node (lf 3342667) (lf 909835981346619442) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624254603) (lf 927831143100301328) (lf 13624254603) (lf 13624254603)) (node (lf 4228243471) (lf 7600833261072361553944) (lf 4228243471) (lf 4228243471)) (node (lf 5436465169) (lf 84671052595220) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371822262) (lf 9076545759876487626766) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7674638256168252850312) (lf 927833893154439208) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 6715326497336932417564) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1157559255659610148) (lf 135804116164807) (lf 135804116164807)) (node (lf 3219847) (lf 134148204101652) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 1117004868713644108) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 6862999530218191224862) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 9002650693891923230728) (lf 14832804045) (lf 14832804045)) (node (lf 3424553) (lf 1107970178648211482) (lf 3424553) (lf 3424553))) (node (node (lf 30239724216359) (lf 9371720687753653223440) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263121064070) (lf 9150666019036560490540) (lf 113263121064070) (lf 113263121064070)) (node (lf 16644636840) (lf 76969169551372) (lf 16644636840) (lf 16644636840)) (node (lf 3424599) (lf 9002920943954426413126) (lf 3424599) (lf 3424599)))) (node (node (node (lf 95118293082253) (lf 927831143637172248) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703057) (lf 6715425574329711493144) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 17247862804) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 9076897040647423164430) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47830836387863) (lf 981879287706239020) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 7527046286976412385308) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 111061479538738) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 891803990382395414) (lf 3211529) (lf 3211529))) (node (node (lf 34636696870935) (lf 1117024659922944112) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 8043681222930297585694) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 1098953083653898248) (lf 6375989279) (lf 6375989279)) (node (lf 3309875) (lf 7748524313849688014884) (lf 3309875) (lf 3309875))) (node (node (lf 31338833174565) (lf 8043744265628499492880) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399305) (lf 9298276023513268551766) (lf 14027399305) (lf 14027399305)) (node (lf 17047339182) (lf 7748371178268217606156) (lf 17047339182) (lf 17047339182)) (node (lf 3309933) (lf 1108019656671527020) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145800) (lf 6641530511643681980440) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 181425459019851) (lf 725156514947497992) (lf 181425459019851) (lf 181425459019851)) (node (lf 13577380161132188794928) (lf 9076545758776975998988) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 918820095555379338) (lf 1116982327987077144) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879686313) (lf 8043591147639215128600) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 91270269943830) (lf 185823505596499) (lf 185823505596499)) (node (lf 16980533435) (lf 115454224023572) (lf 16980533435) (lf 16980533435))) (node (node (lf 1252047979033067543) (lf 810743601377476654) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639513) (lf 6862972507520915324956) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 135247849472033) (lf 14564384921) (lf 14564384921)) (node (lf 3375377) (lf 1107976775717404694) (lf 3375377) (lf 3375377))) (node (node (lf 34636696838159) (lf 5756068777307456864272) (lf 34636696838159) (lf 34636696838159)) (node (lf 516157) (lf 8043744273325080887326) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 738665109035188232) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 909817291930681380) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 19998818348) (lf 7600770210677578252312) (lf 19998818348) (lf 19998818348)) (node (lf 14832738445) (lf 76974471151628) (lf 14832738445) (lf 14832738445)) (node (lf 13724936103172250435636) (lf 1107962482066817036) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 113811198697607) (lf 1080953531236483100) (lf 113811198697607) (lf 113811198697607)) (node (lf 64324987412517) (lf 9150422813661565763608) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804051) (lf 141303753916438) (lf 14832804051) (lf 14832804051)) (node (lf 16980549853) (lf 90167201529876) (lf 16980549853) (lf 16980549853))) (node (node (lf 1269787) (lf 963869287243235380) (lf 1269787) (lf 1269787)) (node (lf 11584834534455804051482) (lf 7600977378459460927516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832853195) (lf 1098989370558283850) (lf 14832853195) (lf 14832853195)) (node (lf 3424537) (lf 135247849947158) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 7600761199080276983824) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 6641611587432091074604) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 74774038855688) (lf 1827033) (lf 1827033)) (node (lf 3293511) (lf 9002902911963730853926) (lf 3293511) (lf 3293511)))) (node (node (node (lf 92919001391241) (lf 734170311808974864) (lf 92919001391241) (lf 92919001391241)) (node (lf 846773498580074636) (lf 7822176175558769311768) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439694991) (lf 738678859104550926) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440148023) (lf 7453178238191565750286) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849072140) (lf 1080953531370700830) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424767508531) (lf 9298086838244058185752) (lf 65424767508531) (lf 65424767508531)) (node (lf 47834326425623) (lf 747687708901818404) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105473) (lf 945864778902454292) (lf 2105473) (lf 2105473))) (node (node (lf 120407060603019) (lf 963872585778118714) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107373) (lf 6420241643651337650206) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 630578717978099720) (lf 6241869853) (lf 6241869853)) (node (lf 3408159) (lf 1107970178647736346) (lf 3408159) (lf 3408159))) (node (node (lf 3557138469) (lf 6641602564839673528336) (lf 3557138469) (lf 3557138469)) (node (lf 47834058006599) (lf 8043618180232095678508) (lf 47834058006599) (lf 47834058006599)) (node (lf 958573) (lf 5682236762817187397644) (lf 958573) (lf 958573)) (node (lf 3457359) (lf 111057922768946) (lf 3457359) (lf 3457359)))) (node (node (node (lf 15944059559941) (lf 1134996725959720976) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819226767) (lf 6715398552731947221016) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 91270269943828) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393817) (lf 7748524301755060109326) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 29139004497941) (lf 1116985077504344104) (lf 29139004497941) (lf 29139004497941)) (node (lf 104465954168998) (lf 7822131141761518780444) (lf 104465954168998) (lf 104465954168998)) (node (lf 1108007568621101254) (lf 141298384650278) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3293443) (lf 909811792090447894) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 1117005968225271886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 8043600158137004769310) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 891787497707831304) (lf 16980353181) (lf 16980353181)) (node (lf 3244331) (lf 7748380198661611896868) (lf 3244331) (lf 3244331))) (node (node (lf 161631833538599) (lf 7896026197850478526480) (lf 161631833538599) (lf 161631833538599)) (node (lf 1477229061658451976) (lf 9150548929844295155764) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 62129722466349) (lf 1098955282677137420) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539291) (lf 1107994367904022598) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 89070240874630) (lf 3342709) (lf 89070240874630) (lf 89070240874630)) (node (lf 92919941079177) (lf 7526974227183351070744) (lf 92919941079177) (lf 92919941079177)) (node (lf 113263389532298) (lf 74775447896072) (lf 113263389532298) (lf 113263389532298)) (node (lf 16443662547) (lf 76973062111244) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 756694358065217564) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 7527091320773662916632) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954121427) (lf 17247387670) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139654890143962) (lf 738675003700232212) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 31337759301653) (lf 918829992434565166) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622839) (lf 6862999529118679597084) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1157536168196784198) (lf 16711885001) (lf 16711885001)) (node (lf 3522833) (lf 7248166934) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614550798358) (lf 7526956208386795044880) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499769) (lf 9371927861033094037534) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 738665112927502344) (lf 17114587343) (lf 17114587343)) (node (lf 3522875) (lf 9002956954059747770404) (lf 3522875) (lf 3522875)))) (node (node (node (lf 22541129293829) (lf 3416479) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288703013) (lf 8855148807692109463576) (lf 3288703013) (lf 3288703013)) (node (lf 52232104534087) (lf 738678858970333196) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104933028053) (lf 891790796242714638) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7600842263877932630150) (lf 756694358199435294) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593222676) (lf 7822320290746845429784) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443482325) (lf 88521021210650) (lf 16443482325) (lf 16443482325)) (node (lf 2089087) (lf 891803990382395412) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 1144013272338382900) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 9298113862040845713436) (lf 1548349) (lf 1548349)) (node (lf 14967070923) (lf 1098993768604794962) (lf 14967070923) (lf 14967070923)) (node (lf 3195163) (lf 7453223280784909303834) (lf 3195163) (lf 3195163))) (node (node (lf 1319071) (lf 9150287701274697891856) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 6862999537914772619308) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 7748524298456525225992) (lf 1810649) (lf 1810649)) (node (lf 3490121) (lf 9076707902657212792870) (lf 3490121) (lf 3490121)))) (node (node (node (lf 756688309946753158) (lf 774708755769425936) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 103365704188044) (lf 9150341748868272947224) (lf 103365704188044) (lf 103365704188044)) (node (lf 13893165199) (lf 909815644944941070) (lf 13893165199) (lf 13893165199)) (node (lf 1684415537855774774) (lf 738668407570071566) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 97316511015053) (lf 774711505823563816) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638307680295) (lf 9150548914451132366872) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907479) (lf 891802890870751265) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056881) (lf 945866977925742612) (lf 1056881) (lf 1056881))) (node (node (lf 120409073901723) (lf 1144016570873266234) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 7600833264370896437278) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 9076428662987640897544) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 7748542322750639390746) (lf 3522847) (lf 3522847))) (node (node (lf 99517413531813) (lf 7527046280379342618640) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 8855337969871575646252) (lf 179226167279687) (lf 179226167279687)) (node (lf 16712081609) (lf 7305550241306580729868) (lf 16712081609) (lf 16712081609)) (node (lf 3227987) (lf 1098993765584617522) (lf 3227987) (lf 3227987)))) (node (node (node (lf 42333143932933) (lf 756694357796782104) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719401) (lf 7600842268271616311320) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 17247387668) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710125068344) (lf 909805197302775822) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287311014) (lf 9150296715071022415900) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401673) (lf 945847192018108454) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 891802890870751254) (lf 3416479) (lf 3416479))) (node (node (lf 121506572230797) (lf 1135023665269669972) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341855) (lf 7822257243650597011486) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 1107960283042840584) (lf 6376087631) (lf 6376087631)) (node (lf 3391789) (lf 891802890870865956) (lf 3391789) (lf 3391789))) (node (node (lf 100617059360903) (lf 7600977371862391160848) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512009) (lf 8043708259921224646714) (lf 13490512009) (lf 13490512009)) (node (lf 17114734799) (lf 6051225687487578062860) (lf 17114734799) (lf 17114734799)) (node (lf 3440993) (lf 9076743951245441122378) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1409392645) (lf 3309943) (lf 1409392645) (lf 1409392645)) (node (lf 11342766217) (lf 6198817661073102192664) (lf 11342766217) (lf 11342766217)) (node (lf 51132458688525) (lf 747686057956655112) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007157) (lf 891789699281633292) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 819744752848519196) (lf 43433863667727) (lf 43433863667727)) (node (lf 168228903354419) (lf 8043600154838469885976) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089990970954113170) (lf 141300800765974) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139654218858682) (lf 909811792090447892) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 48932092846101) (lf 1116988376039227438) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416524441) (lf 7896026204447548293148) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 141300532609094) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 1098987168514752534) (lf 3162391) (lf 3162391))) (node (node (lf 122606218076303) (lf 5829873768000938803216) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056817) (lf 7379508369780556333096) (lf 1056817) (lf 1056817)) (node (lf 778329) (lf 7305658325498614562824) (lf 778329) (lf 778329)) (node (lf 3440961) (lf 9076897052742051069988) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134925950981) (lf 3539325) (lf 40134925950981) (lf 40134925950981)) (node (lf 7315234853) (lf 6346436649659320827928) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300559) (lf 891801246301208588) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043461982863572) (lf 1107963581577723918) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1187857) (lf 819744752982736926) (lf 1187857) (lf 1187857)) (node (lf 1098981675520925860) (lf 9150485864056349065240) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426915254355) (lf 909815645750247450) (lf 65426915254355) (lf 65426915254355)) (node (lf 1720445434923302974) (lf 1107976775717404692) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1270064576834289691) (lf 927841589735833654) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107771) (lf 9298140883638609985564) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 141303619682412) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 9076536759274302636058) (lf 3326235) (lf 3326235))) (node (node (lf 1351843) (lf 6862900443329807499280) (lf 1351843) (lf 1351843)) (node (lf 9445588753034933305504) (lf 7822230229749414133804) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 7748542312855034740744) (lf 1777873) (lf 1777873)) (node (lf 3244363) (lf 1098969576329019430) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900812294652559497) (lf 837759150552727568) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719375) (lf 6641602569237720039448) (lf 3288719375) (lf 3288719375)) (node (lf 5436465229) (lf 1107974028549603342) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 9002749776382260445198) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114910844559503) (lf 837761900606865448) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633258007) (lf 6346391615862070296604) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 945846092506480676) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105585) (lf 115455969345556) (lf 2105585) (lf 2105585))) (node (node (lf 8043618172539944263818) (lf 1144024267454660680) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980091037) (lf 7379481342685233922078) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 639585917232857096) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 945840591391571994) (lf 3260711) (lf 3260711))) (node (node (lf 98967322140834) (lf 8043555114444149587984) (lf 98967322140834) (lf 98967322140834)) (node (lf 118210990497927) (lf 8043708252224643252268) (lf 118210990497927) (lf 118210990497927)) (node (lf 16644964552) (lf 693631310173995020) (lf 16644964552) (lf 16644964552)) (node (lf 3375445) (lf 1108019656671526962) (lf 3375445) (lf 3375445)))) (node (node (node (lf 95117487743115) (lf 819744752580083736) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 9150368770466037219352) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 141300800765972) (lf 16174948553) (lf 16174948553)) (node (lf 16712114393) (lf 9076743918260092289038) (lf 16712114393) (lf 16712114393))) (node (node (lf 10182981059645284720644) (lf 927836092177694764) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655849) (lf 7379454319987958022172) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 1107976778603741222) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 1098968476816801814) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853224588) (lf 1135024764781297750) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 9150422816960100646942) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 891787497707847688) (lf 8523604055) (lf 8523604055)) (node (lf 3195187) (lf 1098968476816916516) (lf 3195187) (lf 3195187))) (node (node (lf 819750800901554310) (lf 9371864802941729341456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1777865) (lf 9298140900131284402234) (lf 1777865) (lf 1777865)) (node (lf 17047617742) (lf 738667308058443788) (lf 17047617742) (lf 17047617742)) (node (lf 3539297) (lf 1098993765584830546) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 6715326495137909162008) (lf 12416524425) (lf 12416524425)) (node (lf 114912724082829) (lf 945844441561317384) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528305913909) (lf 9076707888363561631756) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113809185431687) (lf 927831143905607708) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638579237) (lf 7379535382582227583000) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 134151224066070) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14020102025498824900668) (lf 90163309215764) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 101165808427144) (lf 900818892459933748) (lf 101165808427144) (lf 101165808427144)) (node (lf 1531963) (lf 8855274910680699322396) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 945866983227408458) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 1107996566926999574) (lf 3293463) (lf 3293463))) (node (node (lf 999903581619609754) (lf 6641530507245635469328) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564849) (lf 7896107275837910876200) (lf 1564849) (lf 1564849)) (node (lf 1056861) (lf 9076545756577952743432) (lf 1056861) (lf 1056861)) (node (lf 3547567) (lf 1098969576328544294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 6862945483724127797272) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439695047) (lf 1107974028415385612) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135043461982617780) (lf 945833992576483342) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 26939175854089) (lf 927831144039825438) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098981675520925860) (lf 7822347312344609701912) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426915254295) (lf 88521021685786) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783935) (lf 7248166932) (lf 17114783935) (lf 17114783935))) (node (node (lf 120407194837147) (lf 1080963977066709046) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 6862945487022662680606) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 630578715964833800) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 9076545766473557393434) (lf 3473693) (lf 3473693))) (node (node (lf 3020234789) (lf 8043492064049366286352) (lf 3020234789) (lf 3020234789)) (node (lf 1671368) (lf 9150395803058917769260) (lf 1671368) (lf 1671368)) (node (lf 1712289) (lf 9002956938666584981512) (lf 1712289) (lf 1712289)) (node (lf 3457357) (lf 945864778902454322) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10403045515) (lf 963859940119330832) (lf 10403045515) (lf 10403045515)) (node (lf 11879702695) (lf 7822194189957278826520) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 141297579147284) (lf 5436448841) (lf 5436448841)) (node (lf 1117028513516011702) (lf 891790796242960398) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674638256168252833928) (lf 954855490918711336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407855638) (lf 6862900449926877265948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1107975676205760545) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 135247849947156) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1135019267223158860) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 7600869293167915466782) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 74768267247624) (lf 16980353237) (lf 16980353237)) (node (lf 3457321) (lf 9076897047244492931098) (lf 3457321) (lf 3457321))) (node (node (lf 1324087980348211239) (lf 7527055287578597376016) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661167575174) (lf 8043618181331607306286) (lf 117661167575174) (lf 117661167575174)) (node (lf 136355549610152) (lf 891789696731086860) (lf 136355549610152) (lf 136355549610152)) (node (lf 3539287) (lf 945864780647383110) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112710479126669) (lf 954852741401444376) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 7379508360984463310872) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 135250735710228) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114833139) (lf 90162369576980) (lf 17114833139) (lf 17114833139))) (node (node (lf 47832447000599) (lf 1080958479508570156) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 7600833263271384809500) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 115459526115378) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 909818389160312854) (lf 3178765) (lf 3178765))) (node (node (lf 52228882915351) (lf 1135039058432458864) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 7600977379558972555294) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 1107960283042856968) (lf 8523603999) (lf 8523603999)) (node (lf 3326259) (lf 891802893421166628) (lf 3326259) (lf 3326259))) (node (node (lf 22542605918217) (lf 5829873772398985314328) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 88520082333708) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 738667311950757900) (lf 1974385) (lf 1974385)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p31558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xab2867ca7b012a2b22866ca67012a2a4284dc1b704220fb484d50cb94ca025454150c9940a025450850c7855e0e64634c781105e1e5259dc6cd09421f6437787ed1036168c267866a8e63204c39846878602421a2cfc59f02f6049c018802d005e023c0098011002a00ac3438b3b073a42e46348a171bb208346ed4b3b8d0e167c0bd802d005e004c008801500562cec8608a171bb242fe1088ddaa17b376400681d8a177175451850b783b23762618c287069a073c6188c2f076d42a619d90be98df18442e24c69875e2cf618b90b09677049c04781af18de066a343c17b024e00b401780bf035a023c0098011002a1a1c179839d074a42e419690ad066a2cec50b83110616287485f8a1e8d0f2cf42e1859f02f600c4016802f017e06b40478013002200540158c6907360e8408f8c6f142e1a1c85481d90c1a0ae2343c39b1d3e0ad41928a1d0d0e2882854c1cf143a1a1c510821121511a1e19d835b06e21a1c50f8a3305ea421a637c127216e04b485d4c69824e42e48608a1718d242f474f861105d63aac16b8a1e98d3049c634828718de09141928e9ea147073c1a682b6967b05ec093802d005e02fc0d6808f0026004400a90a521460e741d290b9065a42b459d8a1706220c2c50e8a1f05263a7a59dc33505e60c4c18b830d16762cf485fc29306ba1e0e3c182aca14742942cf815d02f6049c018802d005e02fc06080b7011e004c00a802b1d3e3a7486083250372431c0468085000642fc85c90a3144628841dc8345069628a450e863d1466188c75450c7811e31a4862c39b073e0922861c34d21670a1c1db4c69a17231a41a390b2a17f0d6c860817b024e06b485b8a19142e288c510833f06e20dcc50f81f721823ab416285d3210628ba85ed0c1024e42e485f90bd215143060d9811ea17f42e40db90a30752047c510834503b142f61088a16a1770e84047819d06fe169c2c38591213a29d404a8ac2a17306bc0cd50b78742023c0ce837506fe169c2c8909d216b2a8404a8a6898d30cb4634819b216728840928b68a1632d04857c511024142b659f8317144142ae21883cca1530c947564c6f864a31ac63783b6a14f1d041cc86f50f3542960db85c4a1470cb4634819b023e2882634c1af03662882633cc6718d20eda5d1ca51024a2e8a5abcb57024a286a830d0610e3142864008768a13f10542024f878b8e3e1a813c403204e08a2092c1b30a22049284ec1b302491c0e04d84030e0620a43da509b8052003a84cd0610ea5425e2029095a0be1f3a849c40703c6400c3da5065898e41941e744c390261c1225cc4c30972168a848c3cd0f421b743da8402a11f20ec3c446e585ba1b92846c6bb0cc5422e38286e10eaa078a35cc6c90af61ae2844c6c90d71421e3658553073205ac3ca9085905e1cea841c6cf0c0a42061cc880910161e6283fc613092d1c761f683da8dcb040c38e86e50eae07923e1c83b0f851fee41387faa037409c2024c6d80ba108c043459f8b3e00bc3b7c25b2036089a2cfc02f005a05ec12d907d05b20b2416980bf035a004c008833f0b3e05ac39d86ef0f2a0e640098c6c8b3f05ec016802f04b641f416082d305ba0b2416c907f020a12cc19f8015002600440d680bf045a057405b859f0a8e15441cc87950dde1dbc12081e30ea61b743da84050b8e42047098e110ce2184432f5081810a017475d507f84b600bc38e86e50eae078a3c1c7810f061bbc37887950e7a0e642cf816aa0fb077c081907b8eae41e6400871ca083184c82047a78fd21e9a83bc25b0455416600e80aca057005c82c800120561cc283ac7a904561bb6376876ca0e71dac373c0010dd21b9a838c407204e08aa824c6ed0eb540f63ad83d120771bb43d445b383b616cc3089040a01320a43814d05a07a079a2d9c6d70da217dc1d186d30da20eac2d9832d0d2532d616a903b20b916ce2158d050dae1b5428b85b30a6a11042048cb5209234d483886dd0f424022838c7cd090a41be24c83c2a0931b5c36a86d105aa17e412981e70eb21ba43d39009a0120f3265ac6d70daa347465a82d5064a41743bb86dd0bb21d4c82545b387461b4c36885b30b560eac824853ca0db418c1e850498c2a4122835c6d70da217da834c4c520cf0f44832c48720c71e84830c8290f99417e40987b6a0bb0b5414d501987da0f7a682d0190c1a341282dc4230785341668285c71a011c464138710a0b3057c09a505785aa131482350558532411424250538fd21f4a828c4090785413e40087d0a09b0fb42eb504b83f2079280cc6d30da24062824c32d0d21411e243829b208b1f4c3f4877ca0334064348504390521dda820c6d50da20ec41d182e70cb940fe0af801701f140f63a986dd0eee0a6a81bc2d3206d0a5614a903b83ce400c3bb5037a06e0a5281cc297206f1ddc36e875303c940d61698ca6a0670a9c14c46ff904e1bfa818c8010ef540be202902d80021edc815c8130dbd40a6066801d00b202ba813c76b204b1fa43dd5023880e40861e8900f0f69407e192829aa03b08b4113501b8eca1b743a981e2a0330eac1d1832ca02f057c03a501580b20074007501380b2003a808c6d5076a0ec42eb85d907f60882807c8290f4140364098766a01734c42e38d2ca0130f8c2eb500783ce40163b2900390521d4a800c1b904d13ffe231827b0c09) (ReplayFast.packedGroup 6 0x6bc0bc819b006200b405f81ad011e004c00890ff221e442c2c886e50339442e1c1837f06f60dd41ad910aa21f283455d8a9f151a1e26364833502c61ce439d86f90dde1e243ca8399058a0c9a886c4c905ae2a52372c6e505721754305865c8dcb00b401780b70026004415a81cf04222b4c6ed86e51bd1442e0d690cd21a2433c85a90c90d920cd40b191098e761bbc3ca839905f6440e2ea9101958a025453b50ff829a0e0c1bf837b06ea1cbc018802d017e06b4009801521da42f687f8abaa1670fac22943d587aa003a854c3ed08a5429e0d690cd216a43248658a8985ea42a20a6c72f035e00c4016802f017e03040d680b7011e004c0088015005642e40d185a50b56161c2c685910b26053409c813b027a2a241a783b7214e29045298a4b14922914364863f012a291c51c827f21e605da853c34f076e0d3c10d82b4a10f0b4c75b4a89835a2a244378a3b14a6291451f800f0d9202541568a39147a07bc1734a89951206b484390d121fa43ea843c1ad011e421c14090cb216a0ab486682e7037207b40075087876e05b4553d09b1bb1053604781af0346164c2c685870ad61cbc0cd802d005e03040d680130022053425cca0114a6292c52486c90a8e12e40b2414d811e06bc0d185930e5e00c4016814d15131b2455485d51575053654480150022004c05f802d03361cbc0a680b7011e42e40d781a30b56430c56985930b2216342b58179154e0b0408187190dba1ddc14e801300220a5c6ee4aa7a18606b48438281219e432434390cd067e058c39c86f910722a9a843d0c3076e0cbc05b8ad3011e37646ee9105155706b486790c9219a058c1b482c5214d2a260088013005a00c40cd872f029a2a2405b808f217206bc0d185ab21862b4c2c985910b1a161c2b58179005e06b455582c10baa434412981e920fa376a569c05b01092aae2ea8ab1141a2acc55d8a9f151a19242a3836302ca1ad486e87389513023c0d781a30b2616442c685ab0ad606b41a283b7050e0a0486890cf21921754343833f02c61ce437c8839154e2a248664aa786d231a4844468794aa025452e414d811e06bc0d185930b1a161c2b5872f033600c4016802f017e03040d68013002200548808aa9029a28ec5008a4f1496292419d9108829b00b4397808f035e068c2c980150022004c06080bf005e00c40cd9101155216342c385ab0ad642e40d680b7029a440c553868695531b243668ad2954f023c0d781a30b261634544c2eb140f184432d4687950e42cc1978a0706aa2a241568a9d1532282454d83630d0d2a265058aa715162aac554830106d2421a543c009010a42f2503ca87140e2a1454491098a8e058c27890e8a20f1bdc3fb5103802a004400980b70e5e023c85c81af034616ac0a680c1017e00bc0168031033644042c985910b0e16a42d28179035a0564005805b00c642dc6ec8c271bc208b414383b7065e0d542148a81220a4324881816305821cec08186ef0e321e5436e8765044e08a404a835f158a0c041cc5105842209a2881c1ad219a433c86482f5055a0da48438aa895032a1c54184011501440604781af0346164c2c685870ad606b48808a3b1402294c5258a490676058c364854709731ce439d86f90dde1f843f684b90a41440604781af0346164c2c885ab217206b405b814d0baa434455d90fd21ff1b2487d50fd83d20b9a87dca8d14fe0ab454f414d835e053487c8287068e0eda87cc085216e06dc6ec472f835e023c015872f073a068c2d38120a087410c38c481d8cda1bc6378881ca1ef0594874c5a30e7620bc3f6472f835e047a31fc54121d1167e8538162833700c4016802f017e03040d6808f00260054093817b0b3e066c1ce83a5075e42e431f89ff142e0c441858319143a287c51886cd055a04c439786dd0e3204140b990f58a7e156c2b08a2d145243a62b690e8a1e70ee404442ad86ba0ab259ec1eb04d118fe1d7802b16790b6e36682af0f021bbc3ca881b07320b6c335419b8b3e05ec093802d005643040cd89ff036218fc1cd817321e31584877c565078543b62e985f8a1d706c42b2808302e943a6276847f0b4612743f9c7ed0fb320bc3ec46f58dea1fcc2d150e786e628841ad83790702287c51a90e58d920ab231fc17b005a00ac00a8011018202fc01781270b3e43040cd89ff0362285c31f834f02e615842b2856721c628945198a1906821dca3b8c3d50051090636986d50dae28cc5188a2f0a960d0430c84f70bca128412087db103e1dc2871cc3121b7020c1e1463f805600540088013035a030405f802f005a00c4093817b0b3e43040cd8a23142e21b44ff8a1d21b6438c197835306ae28645198773144a0ee4514862303b218fc75450e3836205cc1db85650ace0a1c5128a3314320cf43b9463f8baa18fa3e0c4eb0a06143c2848a2b146228a4180861f0a962cea3b9c54f0bd6090420d87730fea1f02870c3992112437e3c990dd907620e286dc013002a1b1c36886d30daa28d45198a31067a186c18082af0f021bbc3ca839906c60da409881030e5e43664148718a1af1b1c36886d30daa28d45198a3106da435619e830121a7186c863419b805600b4093859f2182023c0d7819b033a0dfc1cd85a50b2205cc86450d194d602545564c698c8a19245674079a13601e41e142ad86620bd4149839918d2)) (q (ReplayFast.packedGroup 6 0x53409d802d017e06b405b808f0026004400a802b0332094c14090ff0e32016c0318c29184e42dc61282691bc208b41db81e9068e089c0aa876b0a2e1ba43dd84070126287c51082ad14391c66140815121f20d1c84d84908333023c0cc800b00b6018c61490b7184a0a1c1db834702aa1c643dbc58321661d4e2aa855707851c666ec90a704220b9a0ccc0b702a243e41a38287033212466328c61076d077e23883d50b0610242294199811e426a0a6c72f0276066c018802d017e06b405b801300220054248800903be288c0488a6b03320a040068009029a1c6436ec38106e60de485e41df892200240cd80b70026004400a81df03333a3c0cc8dd6870b289c0488a6e83bf1edc1d183a109220034004872f0276066c018802d005e02fc05b808f0026004400a814d045a3a3c6eb8c5d010e105421184271d2e32ac70d842b2166100c2c787b5070a084436e82c11d221d4c12d81de995700b405f81ad0026005412982270ed61ba43dd84031557024c8738a1c95031e541cc471998b63a3c62f8aab1bad1246397813b033600c401680bf035a004c00887b706b61244511809114d61a1e1c0837306f2443a248c7b707460e840cd8031016e023c0098011002a1c647478dd7039e0214046805d082a109c1dc8e970d0e10ac85984030b0616243da84910dba3a643d08a8107da3a52540c4c707951a1e0cd801300221c6400a8e8f00561edc397813b006200b401780bf0d0e094c1bc8e930eda0844748476d85a641f40498a908d0f073c62e835b035a432434390b5067e0dc40b1910921991d9e22585c08e3300ac3db839f21fe066c00980151d1e076411687190336004c018876704a6089c3b286dd0f420fb421583cd1d291d9e015808f0026066c00a8e8f213600446eb805d0ece43b21c2c42b00260e1418f83ed04523a543b6903b07991d9e235858f21511c66015819b0026005474787b7073e43fc0088dd703b2023c38c83c300f6426a38cc0150022004c05f802d0e5e1edc655819b016e375c747802b073e43fc0ec822d18ba00c428483b9010e017474b8e1b04a60dcc1bc82270eca1d9c3b58e930dba1b8437487190f421f3c3dd90d115020fa48558e949503066c0098c5d07460e8401680bf035a00542e090df0966160408281071502024c1568aa0a1bf004c0cd813b005a17542ca86610a2e3a6c20382d70126287a868c3790932004c0cd813b005a02fc0d680150aaa129c5408e9921ce024c24190cb82022a4270dc35b035a4324865833b02c61cec377879507320c048814cab87020df41bb90a68f6f1cbc09d819b006200b405f81ad011e004c00880150f6e288c43d8a0d0122061c0c4809314d62ab41408e1b218629640e78cab21a1430e140833f02c61ce439d86f90dde20e43ca826903d217d45468abb0d92422416683989c37316c7478c5f1bae0edc12281d88f6f1cbc09d819b006200b405b808f0026004400a802b1c36437c2158c5b18be375c8618085011a017420a84271d2e100c3db86e10ef242cc2c785892201442e12d81e2a2030a7474985d5052e0b0416b86611d3542ce23590b30b81299e50f809114cd437e70d808f18b63a3c62f90c322020a041058e9104b6437a880c3b7220a0d1485ac687216a088c86fcb57012629ba868c1cf1952430a70dcc5b1d1e317c6eb81b703b20a1c555c245076d1cbe01590c08973185424943eb881210a20ccc1cf0109053604281d91bdd04ee0cd8031005a00bc05f80c1035a023c0098011002a06bc397814d05e60e7485c81a30ad6161c2c685910b26066409e813902760fac5208a531496292451f86c906c612e41878309149e28ec321878986624382372d0df073112e652986c9149218fc5238363147a192415686b5147620e418a86f9149e1fac27883b90b46150c52143eb875a0e74047831106160c6455483eb20022cf400743eb835a432c86682ad2169066604781af073a068c2c9858d0b0e15ac0d684b9011e06bc1ce81a30b261644179831106160c645548199075a0e7410a8268833306b486790c92196433419d836915561e0a0a6c72f035e00c4016802f011e00ac0a6837b06fe1b940cc8a4110de28e404a8a450b22067409c813b07aa003c0f8802883331b940a6838306fe0dec1ba83a306b61cbc0d78031005a02fc06081ad011e004c00a81990b22067409f90ed15762a7c54690bd15661b242b883eb0f1217042758e1b156e191417d86b510721be43c98819073219ac19986172146296270dc50b0a0a2abc31f8ab08f1315c4364846d156a1adc381c8390df2200c30243eb8ac215941de41998dca05341cd81af07d616940cc817280f301e479b43eb805a1cbc0a6837f002a004c0d680bf06ea42d41bd90cd0706433c36482ad219600c4868802b073e1b941d181af02f202dc0478011033a04e409d813f0f12140c287850918d2198455384151c36020c34383eb20b63b3476a822308621c0a70dc5090a0642d470183eb039e124470d86871c46131c1118a728f13433c86690ff016e023c2ea878922020f5c2388645154d43fe0db81b904410f5e330865d0c26003c1eb84e0954f3aac6f481cf01111e262e0816f154d1b960a6838306f60dd41ad872f033600b401780bf035a004c00886e51402294c51f878914791b960a6838306f60dd41cd835b0e5e) (ReplayFast.packedGroup 6 0xc0436687888e0b0f5c370c6d10dae17e20efc02b002a004c06080bf005a00c409d8125023e06b450e81df04a60a0487390fd143e42ec09281b1027600b405f81ad002600543668301055a1e0c510809b06921c141db86e10da61c6c5198105067a186c27882da8f070c0436681b1055a28841a483b70da21b4c51a8a3306d2191419e84b98dca1ae20efca1d10da06c40d6808f0a522d5c25c84eb0b5e140c28785090f8228ac5188a2914661b34180861f0c7e0d5c59d8a2d02e615240a1814703be289225cca1d21ae11ac0d883d714561e0c2ea8a310d9a12e23c1c3d71456287450f85d514621b3432382ad144243d43b6c34908d606c40b985c1028205142c7866121363aaa38cd0eb144912e625c90f50b8112e618086cd0ad6163c51a864306da12e4343878914411a1e0d8834906e20eda25cc36d06021b341438a19067243821ebc46b0362162487885c0823f06c408f42d986f243f20a6c4b90a79049609d819b006200b401780bf035a004c008812505e605341eb8a4116822bdc189831b030e2e5c16c8ba087af0bcc1888317063229fc5118a0d0d0e2ada0a6c125075a0e74179813b033600b401780bf035a023c00980110056053438c8a1710de28040488187012628e4522872f0b3e0cec51d8309062a28f413481010bea29240fa85030b120f4c2738003000a0f5a397c6cd0d9e293c2e78a4c8e330ebc85746f9875a0e74800414d824a0eb41ce82f30276066c01680bf011e004c008801506220c2c18b8319029a1be438c8dd9041a09a238cc0b7011e2b4c1d683a5073a09a410682488df306b453386f901220d944ff8a1d05b228c237cca1b140a299453b8687830e0b6619d86cd0b3d059604a80931435053618b830b06220eb41ce82f3035a023c747820d1d2209a412d8a67140a299416982d906761e0a092c13b033600c4016802f018206b40098011005605340928a4116822bdc84e818909d614342898b9d1742153436690f6824b053409d819b005a00bc05f81ad016e023c0098011002a00ac0928a1710de280404881870312024c51c8a4502ca1a1c6148dd9184a075c0ea8aab069a09fc0aa86e986e60eda343c0150022004c0158125142e2804522816510de1a1c51d8ad3069a0ae435ac60d0b891a1e50080130022005419d81630e721be441c868706e60de451f8a8914791a1e569827f00b6021c5228a010026004400a86e9147e2a2451e85f30bea0bac5268a530c821b3c35a416590de316c7478c5f18ba075c0ea8aab04fe0d3452583b70a8e0e041bc816514a628f439c81010df2292441c85030b120f4c27386410d69055e13f824c829b04ec0cd8031005a02fc0d680b7011e004c00880150e5e05340ab8a23141a02440c38189012629ac556876d1852309c61286870502430c38c83b714b20d1c13481e921f51db6009801515a61db474986dc8edb28340098011002a29bc63b90fd14fe2a7c5448a8c8e33430c6188a5883330dcc59e4157829a1cbc09d802d016e023c0098011005606640ab839f07420e8c87f8e930eda2aac0aa83730e32000c00281528edb066405b814d02ae3a4c3978013002200546ec802b005a00c409d852906f2094c017876d1bb940de3d083ce9d270e6c56981cf056932ae2c185c082af00ac016803102761cbc0ab852904a6066400a8011002602dc0a68a6f15a637640178ddd21fa1db63b690be98cb142425845298a520e12537c28714dd055e0cc829d029a04ec01780b7011e004c008801502ae0ecc1da828715a637641058aab1bb6055418f90371bb9055e5378ad3185230941db8345155605560ab800902a92aae2358c6494df073c1a68490942316042e047bb850243fc84d800f03d608823dbc5ab0b5a0eda0ccc14d0e5e04ec01680bf035a023c0098011002a066400487bb0f6e0e841d1837306f2055c6558093142211ac2c18a8707861d4c5374a878b060e8c1d08e928f6f1eec00a8011002602dc397814d03322a1c1438009027600b405f81ad011e43f43db8c29184a0edc1a3815719561d4c0498a1108d62aaa3dbc02d017e06b405b808f0026004400a808708e231dc0ab8cab01261edc508ca1115062a845448a90995727fc50f8a211512287263bc287002600541a3910509211eee01580150022004c05b872f029a0664543800d0012001409d8031005a023c294838508d61eec1d083a319561c6463b4aab8b062aaa655c08f016e04ec0a6872f0332002401580150022004c543802d006214a41c287bb07460e840438cab02ae160c749c5571c3710248594cab816e0664004808f02760534397802b002a00440098a87005a00c429483850f760ddc87647bb88d60a1c00980110f7630a461283b7068e31de0ab8c658b061d4c555cc6521651eee2358287010e1ba40ab87b78b06102485446e9882a08b4009831f068e409c37483b7084631da374c42318e914a604a809316ad0666397814d0276066c01680bf035a004c0088015005606641cf90ff0a52094c1b9815502a2145c02d8063216e378411682270ed61ba43dd8aab080d14a61cf90ff07460e8404785290006016c0318c271c361c643db81548e330dc46ee8a6705a607dc6ed4529873e43fc1d183a1011e054c0a883770e3211ac1ea858308a614a4632d05114df14242e047199c361b2486741998e5e))) (q (q (ReplayFast.packedGroup 6 0xabc515863f1459047e0b2838508d60c2c5338319076206c404785610a1217041eb858f145628d4324876c816f06c418b830d023e02dc5cc8101173e141c090411f862e06c485840b7836242ba03cc1250276066c018802d005e02fc06081ad016e023c0098011002a00ac03c811f142e290404881870312024c51c8a4503a2050c36386d30daa2e8c52781470dd2291a0a3c6d7149a0ee452185e318f9050e1a7886f03621cbc1ad8a4703be169c2d785031492040431f8a3d14960de40a183b704fe0f640a3800f081707bc3b843d9836205340ba840b081202221adc34f08d606c42b085090b8205cc0bb858900b629240808a3d06f20edc13f90f283a328ec0e886c70da61b545d190d5149d074651d8a4103621cbc0e88a4703be13ac281850f1492293c08083010c3e28f459d83790a9629441ab83b704be0b9a0efca4708d60abc0ef8a4b0c7e29220e8ca410a1207420efc46b0362162487785c083a32904235886f036215842e085891492040451e837903be0edc13f81d10ac206c474783b902ee090602d808883bf2904197835306ae28dc5d187730772290a03cc125036204ec018802d017e03040d6808f00260054015811f00f2288c43d8091030e06240498a6b155a0a040ef834f06b60edc120838106f213ac2d78abb151a040455885010a0a2abc55b8645144a2acc0a18687028e003c0f5c3d903d600a2343c5af069e14a60d8817286b71b5c55a86d315720e8c5378a590bca31f2120c34f050206c41db838106f22aec5468101156216241208ab70c8a14a455784f7144a2acc1ad82ae8a5306c42b085c107ab11a41df424184820f021adc469078509061a786330571077e14081b114fe1b740ef83b70d8e1b4c36a8ab921aa2ada0efc34906ae2ae436582d921f501e601580150022004c06080bf005a00c409d8125023e06c40cd81ad016e023c0ef834f00f2061c0c48093048213ac2d385af0b72140c287850907aa0a043c483b707020de433087810a522a545688c69144a2b340a18a8706b514a61c083790cc22aa41a781010e062a7454c8143150e190c1adc35b028e2a9a1eac091035a023c294887314e629dc53881010d9a299c31f8a7502860f52120c0930312061c0d680b704820a0487f86ef0d8e1b4c36a86870f2a1f045628ac7157e1ba627b86e88f2b0b6436a86d10cc21e5454a8ad118d232023cac6d50da2040454e879515311e06549810115951a1e1d18c290d0e317a377c28121fe0d3c0d883b707020de42ea8aa90f021f045648a91158a191417d86ef157e13dc5128ac30ab616042e08471157a15243ddc5a3103a1fba3c0c34f03620a041db838106f21754554878908d60abc3778703152a2b3c5688acb159a13dc6348a248e070404549863f152d09060c48091035a02dc294870514e61bbc53884ed04821b1c36986d514f229dc374c6190a96168c3f984a0848311ac1578a750c7e1b342ea8a7680f30d3c0d680b7011e090403c85a70b5e140c2878509145628c451486cd0c7e28b40a18a0d06b706c40ba814d00ba1eea03cc2d9143e21b403c8a270f8228ac2ea8a310c8e1ba450f8a2b1462191c366846b05020d3c0d883b7055e0e0451686610c7e1e04514407985b2287c03c86c70da21b5436b8a35146228bc2bd83690c8a1c0c844407985b2287c140834f03620edc1ad8381146a15ec03c85d5146219143778a2909ee28145128a2d0ab62842512c6c90a82280203cc34f03620a041db8381146a1b2416c8a1f145619242ea86610f0228a431f8a2d0ab6050c03c8a0d828e1eea03cc34f036201e40ba4a058af61b242388a250a9228062d1908921ba1faa3c0c34f036215840b9817700b60ee45534241835a02dc0478529048216e4281850f0a1228ac5188a290d9a18fc3c08a2c87ab0f540a3840b0299050e1a781b1028605ca3c0c1b11555090623587051456175451886cd0dde28a431f8a2d055e0e8c12090e314311bbe1a781b10ac205cc377817687ab0f5400781ed00511bbe02d82b5039e43ca374c6d10cc23202343ca6f00b643ca157c1b10ddd077e01580150026030405f802d006204ec092811f035a023c0ef81870312024c343878109d616e4281850f0a1228043c482d9050206c41578a95159e2b2c17a86cd0c3e0ab416d8aa3065e1ba2157c2810362040454c8a930d9a0c04157861f0c7e0edc59d8a970a922a1c547478995820b648654781850243fc50287890baa1f0416c81b10f022a5456786cd055a2a8c1a48373076e1b443308ad10c8a32023c0c10115320abc3c086d1153a19843cac64319011e060d883b707020dcc54e8a8b0c861c6a377c55b19550abe18086cd065e0d5c1cc8a9b0f2a186c3778781055d1e2614081b105b22a4417a8a0d0baa2b1436682ad15420d241db86d30f122b1a506c38106e62b248728aa0940b0a0487f8a830f822806542810105b229f23e0c58907a6138427387838c261712343c091036206b4047852914ca1a1c27585a70b5e16e4281850f0a1229cc53b8a710d9a0c0430f863f167629d42a48e1b14d91a1e23580910312061c0d685d514ee1b34180870514e6040453387830d0e1b4c53c8789867a434a343c1b10d0e17023c1c55b0ac229d431f8a708d0f13c418086cd0b1e29ec321871b14d21a1c1438a5506720e6440e87968e37) (ReplayFast.packedGroup 6 0x6e40f946ad8da61ab20fac1b903e907de0dc81f683e306e40f8467d8daa19f20eac1b703a9074e0db81d283b306dc0ec419d835e06720d0c1af034120e60da8a468ebb207c3ae481185361dec114479d8732168c883879c8fa71abc28b851d0d2e1adc18f8839045220ec11d87938f260e623e8c4870f9a1f443e9882910021fa440887b90efa193c3268407052e15ec35b83010dc92a661cc879f0f392a5e14d822b0ef742843bd4a93889e00941f04a91880a121420a906e951f03340554a8d87c60f3a545c6150b891b8e371800094631b4c3688a3095131b4c368853b0c221a3a543d00f0eed2a0e36a86d10b7216ac1d883a305ce13843304a7f8c462ff253dc4d107a129e65b2809313cd1b7e36f800094ef14dc2094a758da61b4429a868e94e70f4432687a5102b200440a4a7187a2403c3b24a6f88562992536c1e714d71b9c3ac4a6794ce29b468e4a6794d6299a536cd130992324a535c4c509a2326a534c0010456403436f4a5d898e299236eca5d19161b7416b8ce694cf34d42638ca694cb0f443d0c0010f4220a436d4a61905240da52ec6dd05aa0b746474a5989a20b5c5f54a55a07a079a529d01b0451294600b807293bf277c4f780971371293e049809516b11ec60d480e906060472396c11d07ca1ec43964a4d807609dc03487ac8c5718ac2e24a4b8512036a524d0050449291e23d829101b9291623885570b8118163678604948711e406d460384e6180a520c6d3062a18c433e4177836205da51fc3430d4528f638c882a947716942d484289473140c2c4846b0b81106e22f841a8e9f06a419a812d02cd1cbe0c785210e5e1d3a51bc4f301fa046251ac1ad00d615440b54a33854e0aac75c473b860e13fc2d1873b02310866283812281a70074069821900a528c63088690945f10a41df4a299926043460d412182420792385c6130e15288e18282088f631e7c3d847f381c21fca387c0e90a9a1c3a386c7f50e191d1613e8467018d1c2e36a86d10cb5058e0d680930afa031c383870b1076202c3a2873f03220e1c0b14a1f8aa61d6c50686a494330fbc1df4a1783560c1c27f81190ee619ba508c55306861a940b38a0d906a1d063fa8740940b182c2e249dd93ba2ce4592812f15e527764ee8b7b02562fe237bc6f70e9d181e840860693bb04b40948b8e905b20b44d9807113b920b6035806d1609209e1f683c087b306a41ec481d89ee06a418380e907b304741ec816683a30d0c2a986a103a219aa404c24901191d7e405875e8e1f06ac38747f380b6003a393c81f0e4d1e5e3cb83988f830fcc028463f8dae1b5482640318dae18fc1da83a3167a00c23d6c1ab023a032c3cac727103e1c223c2c83b0f091e260d4812b0ae61e0687481688ee7208c395c7f50e551db6030876c8ee31b5c36882650bf11db6011800e8eb70d0c0b541df8c36077a39dc727103e1fba379c6f30e151cbe37b87e68e37200c38cc83b0e891c3e08e83d902d51c1641488108e07120c82282968df71d5c81882968ddf08740eb46e99a2e34b42628d3a83af06dc0eb46dd9a1640d467c46c787f60efa343c6f70e1d18fe36b86d50bb1102e36b86d5042217621ecc73b105e1c921ebc6f310110d6e41082db90161eb2157c1bb057d0ab603d800e83d709f4233860683bf0cf435241d19036066e417882c83331bdc396413b8c2a04ea0b9c05f02b5051e243814580021f4440086e2828740343e74141904e1bea09dc6d30da21a3c29c85b2824b0f8c1df41218eb640ec1e7411f87da0f72060c0e100be003a05fc6d10b1e170205bc5470ada01e6874816a80631b442fc402f806200b401780bf018206b40478013002a00ac09d8125036201e417983b1016e047c50b8a410122061c0c48093147229143978121148e077c27585a70b5e140c2878a49149e040431f8a3d14960c2451d861f1676152470d8a42824311ac43783b10362158428485c10b1e16245298a49020228f41878309149e28ec321871b147e102c0a08144823f02dc17981ad011e0c441858319023e1be40a181870312024c0908a8d155a29fc55b81010d9a2ac487d81eb0282051455784f70c3e0b6c19e8ab90ace051a0a2c561028d05060a28141001d051e1d2852882431be418c830b06220ec4179812102e606640cd8781152a2a1456784f70c3e0b6c19c8a61075a0e941ce81468337140c3e0419986320c2c18883ad074a0e741798a8315222b1455f84f70c3e0b6c19c814714b905ce0d884b302021e045488a7d153213dc30f8b3b0d9a14fc2a48703151e160c70d41218df20c641858311075a0e94284817303321f0454a8a85159e1b3415681211545066637c831906160c441d683a515062a4456286cd055a048455041738a12158437c831906160c441d883ad074a06c40808a9114fa2a6423585c10b1e2a74321871b02422a2a0a1c08f06320c2c18883ad074a0e7417981ad143a287c51886cd055a42b40a18a2909ee187c16d83391432051e134820d21b6091a0a1c08f0df20eb41d281218ac206c40b9814502820664007411f861602dc0b28a67070a047c048810114d629cc2818704823f02dc0b283850616299c18c831107620e9417981ad1446287451886cd055a42b408f8a2909ee187c16d8339143204842818a2b0c7e2cec516854902921c62090c46b07ae)) (q (ReplayFast.packedGroup 6 0x3e0411d8c768287001c35a802507da395c5c7825b0906050c11347d38992171c77b47d18466001c35a85c917f1166e3a68398858f145c2034233858e1724546859b146e31f416e82330476079c3ac87a720a62e641e7423b8b8e31a2119c2dd19a6333c7b785c71f0228fc306823303ce2a5c3ac8757063e414c40a881284670b7411d823304b2088c3e8829b0eee43648018705020e079432783030fa531f62cd8a8d0b923bbc2e38c5f1dda31de16a8a9703ce0c8c3ac8c1b20a62e6262fc25304463bb416a829b155e1dda51bc2c70b362a342e485c7103e0b7462f8a3718d30b741298259155e1f3436d848309320f041f183fb079e048460d8d870f4a00cc83c810698bf11f43208cd3199e3dbc7c08a3f10221ad4113831f064a0c84191800d04b6095479687d11ca2145c0b98195032e0bc4274893a903f207c3b2900f20061c1451f83d10856317c1298c4703cd317e2fe86af0c9e311e16a8eec947f1da4818876b20a61d943828f6f1f020b5451f481f844e094c12c8c471ddd1f3e28f881f0f9a1f3c807905f079e287c2024c479dda0b5460d83e30782126424187cd155f403c3828aaf07a130c620a8b3c98370b541e781210f4a40c48278815052e120c243864f0c9a0bf428e86b709ee19bc553c6f1107d166e2e483ed0c7e40641ee8aa70b1210ac21c844f1836096c618822b044e08cc11d85e908061ed480490030132026c0f381ad06ce0b5416e82cb064e1e34847874d0f26166c0c74c318ed64094614ca170805306e6238bea973f100c3dc904f15a32b441e04ab384b6079a546c4b32032132426285c91ddd28de803822690171f1c3f642c798362e7c2e48f63198e332c51b823d1bea0b1c54683c1077e12642ae8415084a2d0472685c71ed6183425685c108a21b0424185fd0f9e094c806905f0456101418f880a858f08cc6648cc50f461e94806905f2062413c40a85c70bd23dac202860d1ec23bac16382d70cca2aca51bcc1b173e17247b18c290b8e3dac30686b5001600347b083c1077e12642ae841509062d043e687cf1c9a403c806905f146e08a4113840508560c7c19282530a2e3cac057869502b21aa403f817698530f8c1e787a30f4a403482788150452171c18f8f6b0c1a3d8440982d71dd5306e2e48ccb198e2ff61f683dd07be10e42258bea97f3171c7b54beb87820efc280855d0b812e8e282867c973f13145cf8ba18b923d8a5cfc4b320312e7612489049733120c5cbc3e3171f12641e04b7b84b6089a5b2ca4d0d6d2a4682990250a3e2a425abc1f903a92b1e55f8ac6968310c48108402967b0efc1e183e309320f3c59dd06309052ce60868013164b041c83c86e295ef0b5c54f4af38dce1df414b4ad18932120a567c6eb0f7a100a566c0130dd52b2e18582ea95930f5c3024abf86522afa563c60d0d2e1a5436186a9076d2b16158820d03ad2b0e14b80ef09052afe19583b68cff19fc2e24abd9036066c3504abb84be082c0f94ab9884e0f0a55bc0130dcd2ad605c80729567120c14b8499053a18ea558c4c509923bba557c42b155b193c35785fc9553336c2e04aa78a3e0f741ef842b0966101c84a881e9547147c84b881e954309940f94a9f89360aa43814a9d84a6089a541c60d0d4e1a5253bc0b900221b7c380807294c30c94408464b864a0a6411482d1853a08b40ec42c78c9a192c16882c70fa5293637a8842947f183414d831f102528de1e48a258806287e1f18a17882a0efa508ca610db503d60db86b481db03d4076883b852e410c083482f87de008402848298832100a40fc51f090d207621883d09027193c24386af1017145c34b472d89fa1cb2397c1a70e5d01e60d480788b3f06a42cf40b7835202da400c36314491fe62328a4c82c711740b141d18d96074239dc1ab0e751fde0d48a1e8f13151c3c442d986160b62387c4f90e1d1fd62a6881c870b06a4508416582ca0e123f8d04115051fbe0318a768f6313e43d846038d9e180a3f4c6cd142d1f960d58a368837152420d479f8d9628fa0efc6cd03bd1d6e0d4875a8cdf1b34337466d8d9a19b20b4c1a902d1059e0d4816682d706a40b546b78d921ada358c6c90d611ace36486b28cd71b34335469f8d961a7a065c1ad0195031e0d680c68c031b3c300411d8356047208cc1ab0231046e0d5811a8d431b2c35046a58d961a9234ec6cb0d391a8e36586a28f1f1e7c3c747438f3e1d0a3d7c7f50fc91e463fa87ae8e9b1fd43a646eb8f221baa3bfc7910efd1cde3c887368e431e4439047358fd21cd238fc7e90e3d1c563f487148b9b202c2e647c790161f1a3dfc80b0f7d1f7640f87dc8fb7207c3ed47ab903e1eaa3c3c81f0f0d1f8e41787e28f1720bc3c547e190761f82399c8010e651c4e40087128e03204c38046fd90521bf22e6c7f90b99168e3fb85a28fdb1fc42d147eb8fde168a3cdc7ed0b451e663f585a287331e6c1cc46d98f320e62000c6d900011bae37580008db71b6c000418d834e06320c7c1a7031d06460d381908317069c0c540c9835a03220c9c1a70325292e0da8a4a948706d45214219836608623a2c1ad0e891d3e2a3874e83d71b3c0f54a9b8622428a06fc1b501bd03660da80d881bb06d406e40db836a036a0b8c1b102e105d60d88174834706bc0d1419f835e067a523c6cf1ffd048e0d9812283e7) (ReplayFast.packedGroup 6 0xcb2099c6e30e6604ca0a1c34d04fe0eda069c14301a617a409d81b70d6a171c3aa8fce8bd3050c09d81b70b8e1ad47d98d2f1a6208442f44c3d987a30ec1db4aaf997a32ec1db45e9957607540eb81f303ea0d341318309076d050e06985e9028604ec26281b70d6a171c63b8aaf0eca089c11681d5043a36a476080130db52abe29582dd1e211dee30686350d29050e2f480d3027613140db86b50b8e1dec108821d1f3e367478281431d691dee26281d5045a089c3b2900f103a1dec7cf8e6304ca2b423bdc77b05820b5c0fa8f048bd3034c2f48aae83c31dec0fc81e08bd304ec0db86b50bd2171c7e1875585aa1d540fc877a8eaf0b5414b475585aa07860f087550eae4034818822705a20a5a66bc5c719812bde8398226955f04ec0db86b515ee084455781f495ef17a457b4aaf83ae0754184834d05711dee0eb81d5053a08b414b877b044d034e0698cd7155d332e2688cca9a6b08741fd805503ae0f04696c313183714340914aaf84a62abc60d813b036e1ad42e38fcf05aa3c8476c84d1167214ac6df8777043a285a68ec29d03ad306e09d8ad1036e1ad42e38fb2955f04ec0db86b50b8e3f8250bca1703ad034e09d85c701a6094c56881b70d6a2abc12c84c51a3a1f3460d8f1105ba3b042418b390932207c6d44c1b898a2e6460d4d1d8a560b7416a8f10955f13147cf8f0505ae3ad455787cd0db603b424140d38b8e335c09d825315a206dc35a8fa71f86096c16a8e6b1e2e3b2c2648b391b66087436383fb01a607540eb8053069a02041264d138de219ba673c4c905ba042266cc4c5079d335e2f4813b01ea193c31f811f20320fb422583c1077e14042ae85c71a5e1702568c21103e517a680c8ad10bd11b9637286b6999f1324665c2dd1671331e2fd8291015d0ac615881d695ef04ec0db86b51f323e9c77e8af71d5d292e23a8a4a991f13240a14a919522192e3b5877d0c952bde2648af680e708f4039481390261ef20a1c2d7167104ee0a18615027606e42e24c2985ae407a5fec25304552ab681886e2944b1a5c347881586961ab23e8c30f0cf91e8e66d80868c9f10e43e84143827617240dc8143199d17a61f68c2907b9135e2188a24879308a4178c77b053104ee2e484d7198e04ec1784173891e12cc64d413b8c2a1714006813b0b8e05cc16a8ccd1eee12ac5fe41738b8e04ec5568cd70c2a17140b987a30f4a1ea48069031102a412466581e70966094c32786af0bfa10ac20184070bd2145c3b3822882e718542e2800d144a10c41e484050a2e12540b984ab1eed0f2630a85c5001a105420c83c3077e12ac1e48e0082e71854320849518d2140425584b31cae14ac3bb905d191e0c7c0b9858d09cd335e30a85c50f6a1ee48079031199612cc1e7852b07c60b546698f769997003430a849318d214e42558c8f9eee202479a4aad8c2a33446478f8085e3171c66384d70b92050c7be8cd919ae3e3c7b982d519ce0bc43d187a50f52403440a904903ce094c12d8e531a26100c2158ccb1559344e20a8d13078610f422884ad095e1702178c1430b92135c7be8cc70b8e3e3c30685c51ee60b543208ccb079e0f8c1e084ad09ca24ec176c2f1073a0bb2689c4150bd20f0c1df8227095a12bc1fa82530b82342e36085fc944b28941e64ce79ee60b543da852b199713447794809864a4172295d0031996079a1e4c13b0c2a0f8c1e483cf085612cc2498c69094e128c1dc852b101217142e0800b08ee11e42fd8089010e09fc66dc3530491332e1298aae998f17240a18f670c2a331c66585c71ed6323e25585c5001a2ff61e083c3092a0fdc2958a448ecf0c7c34b43c987c60f2420384b3191d135e2e4876709ae001c5458bfc99a712ac1e044d797fa171c26b4aa98956209a26bc13b07da0f741ef83bf078210e422584d70aba12ac5544c8f8a2e323a5fec14317fa001c667c6b50b8e3e3a5fec14319ae33645fe47678b92050c7b38615198e332c1f685c5000e0f041ee84a7094610e43b34cc985aa35d2662c5db0bae324e18c867c8a4b149429585c090130ecc1d481b1036a2022647c61518d200342e24c29885630a2645c3ed077d31f625583c298d3185424b40cf819e021251bc0130dc5285e14e82968467425424241438b92050c0dc823318fa28dc50b4c31873e0eb412f821305d607c250bcc7d1862050c2e48233142e2d042e381b90d6a324c72b826503e63aa410b80131b21285e0dc8c8b191e3dba119c02707da285c1ee84b304652b463dc904f07da12cc5684a37804628dc20a8c6916821ad4640c5c71cad28de0a18c8118fa17240dc8a3699571bac3ea84830932329e37587a919370f3c1f183c0992706e435a8e5704ca07dc1608aaf0db530c66408c7d028617240dc85c71862322a647ceef15ee3a8251bca37077e1f341f1900f079e31a2645c6b51f01320663e8143004e0fb41ee8233885608ca63ec1430b9206e425984c5142e31a635a8c5f8b8e3e025cfc153036205bc2e04a8d8936120a51fc145090528de8378482942f009c80c481f87f60f02409c6ed044d1f4e183879c8fa30fa41ee4233942e2e7a0a1c233000e1ad43e885c90fa6050c2e38f7705aa204c7c08c7718d2317a409c0070d6a00941f68e57171e096c241909903cd08ee16e81e68287001c35a85c90fa6171c7bb8143103e)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc0d881b3141604ac51051218e8a057c08c511f8252154c5c64a2d835e06c40d98a2d025228523ddc6cd060e13fc3dd511d81921b6637986d8992f325c5bc511b996e30b420c8cbea23313145464a838aae2a0a88bc55b0a5144562ad8beaa22713bc2ba85a28107020c8405111895a12bc1d5510f87c2402c1ee510987be11ac1f050a1869a0ad2810c41108d2104a1f7c3ef204133e62ab83c108e2428236ac4690c2a1b5430a8c6919f21252883c4a3078144162af91038ac60f0a880c3ed0bb543f60da81b1010d43ee10881f4a1f31aec2fb5051836a06c41d483b320a143de26284c71945411e26382d3208d43d60fc85dca1e7171c64e50ed8b7616d425883baa0b306d40d79058a1d706d40d78025088602b2873c2a50531439660881ff1909438e0b3818f0e321ce286fc7270f2d436e2bf836f0321435e1a186a0a1ab0d7c1cc50d3836a06cc0fc803900ae301a868c42b015942ae0558c2293271bf436d46dd88de42aa1f9c311061207d2059c5550b021b72058c0b1000602ca010c3f300420f72127c9bd01f6264a125c24b074e093a867c43114c9433602a804f0a0611e41d5479584fa119c30244e9860e13fc08d87950191139627485a709c9432e048836b03254326183866aa187164c0d150bf88460efa121c243048a0af285ec0610886103a550c023154140ee224840e9fc3131c2414abb803e083c68e8fe11576075c131903b006142ee10890b51072036423c85daa16f084485a81d51072090c2ed847901b942d6107801f15a2075c68e90b383ea0de41848030a077007c81d831303ad40ee0278a43207542c61c18593034142be30d8f10a15b084418a81d6a1570a0c05280daa153143c853c50b0781428e34986970c1a1ab2850c5810756426e28185010781425e1db8589078214041d55095878610441df85090b06155423583aaa01716048055091a03e1a82840c56502ed41ae0ec831103a91cde39b87bca0cf008c13281f6a06b07541a681d6a03708440ea4045821a0112808c53518d13e9e10b8fa6a017140c2d54fff869205242944d378b22164c2fe4d2b850e0d1c15e4d2584221772690cc851822343e0da81b3003e343a68bcc5902be320a687c20f009d27e6263906693c70ea41d982488dc306d44fc81af137a025c4f18ac101f629e408683af07420bbc0f481ef0dc20f84019803f0dd61ea41e78c70958306d40d781b31582264c0498a2a9a0304241e887210f5133e62808cf38b120eaa676c6bb0cb5337629a841098e70b4c80d4beb86a614a25cfc5f7014a17e25a1c6570fa12b1e280848909c52afe07384f302312aae1ae82f5150129fe2a980710bd605a450686a294eb144c18d909c948b0a4406f4a398a26048a374c6b50d5918b631685c48daf0fdc2ee46d58aae157424a41438116021c14480dc806300c40a146d380622b1a368c03117d517060188b9e8a4b00c429245b980622afa2d5c03114890ede0188a38876b00c455543ab8062170215ec031076d0aee15e83a5057500c6835842b0b5600c453a85b9075640d426f8a7f18e6183436986d1076a345c68086e91a6e0f4483387a50a2e3ffc36a43b580621b5c36885f9076a31cc30685c7168529fe639860d006229d480546d58daa1b4c818904f0532120c30f8a7e99ab145c2158412992f04ac5914c7380621b5c36885f90b8a06e41da42258eaa08925a5caad0535210642086049687172466e4b0588461b1a56ec42b1685299e11e8226945315fc1b78a0094270dbc35b4a09946e41e408149b395d203ec50947f195ba03f4504477181c214e40a9470b95ae2d4c0968b4a8dbb122429e463f8126024440945bd8b861a3c0a786908b670334028440b960a02044d943b182d20e8e3a286f30e7d03061298a96806318fc20580c10062076c38540c18b7a16ac229906a8063102c2d981b70816076c01886d70daa16e42d583b1074617642eb821d03f20f8c060909d09c20b9c3f88a670dba2a540908a2918e5102e2de85ab20d6114c3b8870b036e102c67980310b8a18440698cf8974b06dc0074b4384a6204a385c6d720211b865a18ba50126270a053c3e3079900c601886e1014e41aa205c70b081633542e48d248e1718fc370825319da1b5c36a8d0f0bb2175c0fc83e303c61d643d383cf192e12cc26384d11a421c2c6954bf797ee04a459b507d804e07d2839c17904a602d2837c01f001d418e02e8423081d41461248084a0870f8c820469b8d361e72820c431212140f602c824ca077007c10780548f0306a419f80710f0140de0c786f70b45295616a8a549a3b083c0ea4a89802241ca518c1f91a39204e4098402876b1b5c36883b5074609a422485f687570eac1d18a3115120cb253ac61514e940d636b86d1088217da810c02107bd407e0cd879a99bb102c66e501b94d60792803d00f0799400600886e690830f5c4204fff863e1a4a7f0c20f1f4f007c0f94393835a1fb43f586f30e4e03241c9811c9e5701840074e9386a60932748c02703ed3946284850107b5393630a853901c2125270dc7a1079937d6543829682af075c1a68156879307540eb822d053a0f2265ac325196934ee0cd8a809a63088c14c4d2fa0e608a2682c25b1a0932f61ba832c81a7034c30a90a5027531de29c80e118d12d5e16b829a8eab08b45ab45e9868a) (ReplayFast.packedGroup 6 0x94438541818c5606bc0be88b902fe06c42ce8181041215b42b88b710fa22772315c1af02fa22e41d485b50d961ba45bc4181835e05f40bf8a2109f213f45b78b690b42173c5bb81af16ea16740da89b70baa2cfc01c80cb0e1a06022d0c1af036a26dc0d88adf00d60ee45b5459d835e06d44db846708ca2dd42e78b68841305fc0d781b102fa2b7c2a381b5136e28840d286f50f36168c41a8761210a1f64343819904122dd42e885cf167e2da413c8303166508260bf81af036205f456f8547036a26dc51083a90b6a17fc13e859d0c2e1ab464b879f0bc617945b5870b04122dbc1288b5d05fe2ccc1dc8b6884a306bc0da89b7075e0ea41288065019600e415f81cf167d09461d483b304a2073c1dc85da841306bc0da89b703622b7c1d483b301d2188c3ad8b5d00ca09440dd81cf167e00e418182088b3b06bc0d88adf075216d486b8b790d5a18bc5b780e90941165e42086b687130ea42da90a282fb06c40be817f0256226486f869282fb05f40da81b102fe04ac4d188990ae616ec1d781af034a0e2458f85f10bde437c5838b190162165c64b82710122117462986cb0d761ad462b867d18aa2c8433386690d350e260d8817f025622642dd83af07122c8435d875e871306d40d8812b1346119c13e86cf0ae628840d284ff0712165e0d88899075216d42a2854116462c6c274c62b0d590e2637a8181901a18120bec1b5036205fc09589a3113228840d7838b06de06040be836b06ce27745838b150be2449c58f8b2108ce13a401c912315e905fe0d781b107122dcc0bf8bf30b2e0dbc1b589dd0be22f7a2cbc1b107122c740d78b73129205fc5f990df17ee0d0c2a981b3154a165c5fa84ff060e16740da89eb034a16844ee857f0d6e210c42286f5153211741388bef0be62f7a2d0c1b513d606bc5b981a50be217bc5ef8bef04e215f422e879c830b15fc5094183957a19ba0bfc1b307122a942cb8bf50b3a06c458e81b513d606bc5b981a5075216d40bf8bf70d5a252435a417f84fa13fc18383430b4206140c1817f07321c3439591208b430d0c2a9846704fa13fc183879d0b4606040be86870e8a057c39d45978b3a0e244a481b3154a06c458e81b513d606bc5b985bb075e06941d485b50e12165c18182f905fe2e6c5f48be30ba2449c5f989dd08ce15fc2d086ad0cfa17545fb864117da154c27e8a288b4306cc55281b1163a06bc5b981a50c2e18cc3188bf117ee153427c90908b3b0e244a481af16e606c41d485b50d961ba45fb4597871226b4384859703662a940d88b1d036a27ac0d78b73034a0ea42da83b307322a043cb870d0e5616840cd875d17da1a645cd80390f622fc42ce86ad17ee173c2a9879f04122fcc0dd84670bca032c5e3806504a11a661c489ad0e12165c34c49ad929206bc5b981b106de0d9c4ee912717d11c260d88389163a06bc5b983a90b6a0cec1a18be314822fda34cc1b3154a06c458e81b513d606941cc85a10baa2fb22d0c72b0e1a13f4599459d8c2e18bc5fb85530d41165e0da89eb04f209f45cd85d117e50e260da81af034a06c4516869902520cd44df88c50712165c2d0859d09f213cc27e84ff170a2e1c5be8b8b0e121f444ee89ad149e2a6413c827d168a174c5c44a4f835e0c0c2ea8b44935b16ec1d781af108a20dc84486410cfa185c3178b368fa316ec1d786530ebf1ad433e4709835e23140d8835d06c62d9c89389dc871306bc34c8129118a06d44df8335145a0ebc0d281b107520e245a2803904f20c0c3e889dd135a2e243678467149e0d745b3912717161d7c3d680cb01ce1c245b186f10eba19bc5118617055d1d7e1818279007206bc0d883a907660194034815f0e160474128872903761d7c5114a4f860609e401c8399114a1c3457549ad836a06bc4df81a50bde17c45c180b116b21174527835f180244723e8ca2d060606d40d78129137e09e401c8335034a1b241b188a515320e640af88450e1a032c2cc86b6871306bc34c8129118a06d44df8a2d034a06c41d485b5135a2a6c1c482f9060e0bfc5b38b8b16c617445c48467224e27743e886410cae2e1c2bb908910861bd488f8a418c621ab23e8c1af025206d44df83350b7629043e8911f171a185c350883322530f5c3ca51278b76195435a87d095371a6409481af03622a6c1af835d06c62d645b389dd224707a435d83af07420ba286fc3a90b6a1ba254dc699025206d40d789bf075216d454d827104fa2d645c485f121452a6e34c8129135a06d40d789bf066a28b40d2879707321c9c3868b3316fa2a6c2ea8b8a966f1a845c64a9b8d3204a40d78a2d036a26fc0d289ad066a1e5c39383990e1a2ccc5be85d317122a6441b8825075216d454d86ad166b185c3374a9b8d320cd409481af0362447c5c6879f0d42186c2f2861716c62a6c3854b3380761194586c11d15d7057c06549ad835e1b3c3668b890ba22e2a452c03904f2437c08e469983621a6459b81b10b6a0ea435688a50d691a660d781b115d60d840da89ad145a1a6419b9123166a1a4c893827104fa2c342f88b32a24f13fc18386cb03620ebc0d283a91532209433786170c360ae458951238d32448c349512587f606d40d98050a2471a642dd83af0d7619f4306869496ef06d40d789b704fa2dd2590c1af03622ddc0958b20992f06bc0d88c969443)) (q (ReplayFast.packedGroup 6 0x5a439c8719211e1f840c783270a4211f41c486bb1986138c175910c831b044c0be81af036205540da818d18da32da0c6c3a90766030c0be81af036205541d781b50b6a0e840bf818d0a8a150428c89b113522abc25586ac831b05fc0c083610ae6044c061817d03620ebc0da83a1031a1cbc29080fd01f61ebc4d589a110860bac32086590d62102a0c6c47d018606bc0d8815502fa06041c486bb190616ec2d681b5036203f427189aa82ff06041b0857302260194061817d0b7616b41d781b50742151c19a81690e721c643f0818f0a4203f407d847d07121aec27182eb13cd04560898065018605f40d881810b7616b40da81b31312272c4eb899b06c215cc2a3833502d21ce438c87e1031e148407e847d13aa0e2435d84e28227030c0be81af0362055465f81b5075216fc2da83b3185a093411e81130852446c4e74113835e06c40aa817d01860ecc1d4824d197e30b411e81b51396275c4cd83350a8e06042b981b313120ebc1ff85230fce1d0c0b380e701d2271c4e9877b0571030e0be81af036205540c08cbf036a06cc0618113196e058c001805d00c204546168c45182608f4048809300a2089c1f187c10eca401c6584163882a104208ac05d00c230b405c8c44822710540da81b107fe446c046822d010e01641df8c450122089c3b2876b201e409402c8c4507da135c65840c3835e06c40aa817d197e06040da80c3045a08dc11e8ca9185a021402c805d188a32dc048809303aa100c3da9003042207e427440c382fa06bc0d88155030232fc0da85bf0b6a030c08a8cb7085218fc0328c4500b2044c609801d20b22b7405541138c7e31140da81af022610143da87bd201e400c376822704a605fc05580250046320c6588cad079a0f4401e810103c9044e0c6863f0ae6171c66081130bda15140b18361066e064451e86a082c718fc62281b5035e06c40d99027045210ac0bf87650ed602c48018265195a078c55b803904f2058c50541138ae6300c1d781b107520ecc1d0874502261c1c2a385410a321c64557819109560d8458d418d8ffa1ffc81286ed080605fc1134113834a06c40d984670e8a1c1c37987190fda06340c88113070e0d841d88a0a822b06c40da83a907660454636824c822b06bc0d8815502fa06040b08c2d0b32045457d80671a5d167601d8bc28b33058461681b11606019c2ce859915ed16760d88b0300ce31140488af682c306d40d88c6c822b06042b9836107fe06bc0d8815502fa32fc6168115188a06443a3874b0fc61bcc0b08599044e1dac3b187fb0bda09f42339001019116660da81af04a6112405841618a8a148a08ac17d035e06c40aa8c2d197e02e460985c91952031610e81d4818706bc0d8815502fa06d41df83ed07c632c40618c2d18da43f465b805920823112061c17d035e06c40aa8cbf0b8e33041e18c5b07420ea41d783b309562abc3638c1300260efc1f68cb10932060460181a50366019406280c3049a28fc57e8a5b17aa2f142b684b502c2151c08a83610f3913a60f18cac87170c0c452436d8ce21762157cb3b07a109462628a54830305f40d781b102aa06042da83a90d5a32fc0d783b321be03d46548249046e22c2104c253015506060d781b102aa05f465f86950c1a335a0bfc253036a06bc21580b1012a31120bec1b5035e06c40bf817d025e04b44cb818115da09f4233820904a227741b1859684a308240d8817f02fa04bc0da81af025a265c0c08aed08ce1b3c44681a5075216d41288795101a1bd42a2854115e213a45734251836206bc0d989ff111a13cc27f8ae90fa22bba104c1b102fe05f4096812f035e22341d485b504120cdc1988af115b618b4356420982fa05fc097812d035e06c42b889dd0ade2b942fa8ad906be06cc4ff888d0ada2ba43e88aef060e06d44cb818115da119c13e81a5210506060bf817d025a04bc0d781b1030215c42b789dd0bde2b920c0c17f02fa04bc0968209030206bc0d8888d21be2bc419b85450d9606d44cb81b313fe069437a87eb106a1d843d586a104a22b8401d83e684a3185c0d781b1111a437c57881b5132e06cc4ff83af0752173c2e98aef15aa186c01c827914460abc56d4209835e06cc0d889ff09fa13fc57085cf15dd06060be81af02fe04bc09681b1111a437c57883370d9606d44cb81b313fe06942cc845d08ca2b9457085ef0be6173c4ee8ad915de0d8c13883070dc905f60bf81b5035e06940d883a90b6a28840be8adf136e22e4315818116420c1c104859908ce11745ba8b6d0bde17cc37489dd16aa325c1b6827106861b92104c17f1442060459084ff060e18ac0d781b102fa2b7c2a381b5136e069412889dd0ae21bd42d188430d0e066410486b707162ccc3338b690072174c59f42518c5605fc5108181164213fc0d781b102fa2b7c2a381a50b3a168c0cc86870dea208c18388b9036a26dc1288b6d0cd217c486f8b550cde325c13880950c322ccc0638b6f0b422da2334c1af02fa18ac0bf8a2103022c8427f81b115be151c0d2859d0dea20345ba8b770c09199e0cc86871619178e35d85bb0b5a139a2cec17d035e05fc2b78b6d04a317bc104c17d16ee06bc5ba817f1442060459084ff060e06c456f8547117206d44db90df0f2a325c406880506861c340cd81830f3e185c30c861b0bc617945b78b5d16d6) (ReplayFast.packedGroup 6 0xad25f4c37b05d12f8e81080bf08252f861a282b497bf18cc2ee4bd5a01610841db8412978b162c34b4bc38786402c24a4b9b86222e3618a85dc9717247c49183c7124d2e260dc906e970f31cc5188b0287131b3c1c447f78d921fda5c2c1b9140901160098044931b007c4c64b8399f20f0a3bdc6cb0ef516ce00e85b295f7018c57d4aa580c62a92029c0cd003a014a101c2030402431a5bec51702b52de612d8a6c96c307645b081d496ef06e46374b75868e0cb24a4c4410d7625242fe83a1076609a25b9c32520ed2dc66c98c2115a127b60dc86b4842f085c4f647fd8b12198a221c061088600943fe476d83721db25b7c5cb1e2d2d563d287a9206241243ab8b5520b92db616e8ab29443131451084830f9a1f54801877f0eae2d5614e829316a928862628a2120b908965b6829d05321ddc3bc9003201a08940f14b6d83ae07640fc822d149329240f14b6b83ae076410682428207069c0d58102962b0b4c58a4b698c1619c431b4b67851a03725b1caad10112d8614e81f9207108ce20a823296bb0c9459f4b5b85ae13243814b59801a1ad25aad04b03ad2d16086810696471b9c3ac877d16452d0e29e807a93532b1c07b42338a3e08cc4d44b3f85a62d2a59ecacd0fa92cee0668d7e961f0b5c5874b3785a60b5c7da4b2182f62c843714b33846e29823fec3dd0ffa0f82591c1e514621d5a590d07902112c7e2ae856102852c6e3058b1a963b1bdc4224b1b8ce218ea3fec69b08861ff485e4b1982de050a58ac1e514620a5a32dc6710cb52b46568821103ae42cc0ea43f385ba0792018c3f300612c4e22782650bf52c3e77482d31e7d29b61698a6c961b0aa47c04b07863e0a6a581c2d315e5102e154829685ef0bdc205435b8cda0d6c1f24afd846e089a226c44d08760eaa39bc4050e6e04da315c62b00a52a761168a9c82bb057407c4afb8a76104254dc6e715352bd611b8a7e95e314f434b4aef89361212576c375033d2bae218902295d3403c5274ae78d5a1a42570c4a10ee6046a56fc0e11d492b7637884a095b708f41144aab82f62aaa56ac42114492b2e1558fd2831b0aac0c64ac78e221dd255fc199106d2af61528de69577126c7f04ab58a1214342d949fb855227ea557c4d105ae3402555c4d102112a9629d841295371dac5bd4487a08a121a542c0cd01092a061078aa094ff0c941144a7d85a60792452c7a90faa2292085c10b01ed295615480f68c0f03340028606828b147c0a246078b66181c0294a3d947a013a527c4c707a12916263906d1fc1120628f86eb0faa1202520c4c7079d28f686081230a22014a51cc2bd0f6e16ec2704a2d85160a440444a29836206d40424a23868a0ada510d045090528761b882bc942707dc56581f294172fac04441819416060456d812d16c50606097818094172c3c5f1812b16b927fe1a4852893f70c9414c49f38826408467949ed803e07d24f5c37f0bf927a65f08b5b01fa29f24eec54f0de926de4db8b6101f62a124e9ce3b064a38e24dbc10101fe28724d8c51f064a41524d6c6bb0cb926a628f840493474184083498d842e01524a4c4410826443c20744358aaa1574208441f80ba10d420f840e914b0f4466a8486911b14d466e86d50825210628f902e900312cc38347ff864a2ab481947fda016104a3fdc28504d11fe62638a3e828b051424240c38356030a1c4c1ad07110e2e0d6838a8fef069c51447818aa21e022e0c05b0b811cb60d5872c8fb315c4400440b835a102a3ddc1ab0f751f4e22c91128fa3343c55d47c1a17606d485b47b186622aaa3cfd095081d1e1627e87f88e771b3439d477b86861fda2f9c4690be51da60088ab48ec70bfc55f4761868229fa1c2c6cb0709128627f84a08eb7154c86b474587ee441a397c4ff21911c9618681228e13160456347078c224232374c61119d91ac62a9879e81070d4c041469b80c243aa34cc38321851a1e68790b48cd314145a1466788f62912316c31b147118ae0288607862e048a2f9c46b077d17b61cf83ad05cd178e26883ce8b4313ec336459984fe09a2274c2730c090b8608d82e10f0a1c8a250c3070cd9102e199827715310ec608e84a10fb21c921c4c27d08ce181a1c3c3632111063681f8711000106060948b1282ff0174208417d898a2cf208ac4490825044e0da81af0016001c05640c389fe1f4a03dc1af036205540be811300f608b40da8cbf0186021203dc17d035e06c40aa807b197e044c20a90fd0187017465b800307121aec0698cc280f7030c0d881b5036601ec4f4898f13e605fc4d2407b822a044c03d83a9076609240c683890302104c06181b502fa06bc0d88155075e0ea42da83b307421aec2208cc31962178c07a89fd0d5a131434a8615155d06060c68389018606cc0da8995035e06c40aa817d197e06042d685bf196e10143de86ed044e094c35d8cc3070e311404b8b7b13f632b4229802701a50e1e35d80c3030205f40d781b102aa0ebc0da83a10162113c64182eb0bc603f407d89e6831b04541d483b30492030c0d781b102aa05f40c0818d036a06c44d181b7075216d41c383430dd227b21c3c1b50362268c2a381b3131a15cc65782290ed240c414c881101ce0d9c07d90e2831b06042b9811300ca030c0be81af036205542dd85ad075e06d41d081b306c206344c38547066a))) (q (q (ReplayFast.packedGroup 6 0x3272584c1af03622c22585cd21190d2c2629b806302a50afe1d781af075206cc15f8c8d1a06333463582ab04bd2c1e87b87051931264e4c980408087264c0214ad980363032535ca6b03c527c66588c7102be30da4efc9ab13aa01c44f8498b836a06bc0d8898b13be2b645d4806916112b66048809516fd2ace28b8405080e10ac4c54a6187520e8429a807b065a298486f4aad864a2d2a53cc05f21bd01be0378cea94e3096c65a4a6187520e84031832c949329246064a598c2a1252524c0111849286e845809893cf051c37385170efa2c1c03d49e3955a0a624f0c1f900ad274611a82a511dd26760098017180d262e0da81af131627444ce8071136a025c4e2499d836a06bc0d8899d012e265a4e8c1af036201b4049806b15ad262e409806b13c1204e0da81b113a201c44d3402d805a278c027c1b718dd00b601683a9076640f402790b300591c1626384d11a651b8660e810d18e9039662180e5181500b64f1804f075e0e84175802d058f009c87d41cf90263252016c3a1075e0bac11685bb0b5a16fc22984e70e0a094c86481cf005a310c64a8c990862089c87b8a70805b278c0278d0f005a33f460c8c4b1a1210c426886e1005e2992016c9e3009e343c116802d1842315c6998227098e1b843b5802f0dcd00b668781b5035e06cc16b84d114b20b1c54a89e714f21b6c0168c0a839f16ec2d684e707420ebc17581b5035e33ec6268d1b1a1a324468882d7099229e40e7470587420ebc17589e3009e1a3610881f0858f403c382864d0cca0f3c1f18d24839f2044113831f0ed601ec81282c681cb2ce462040a785aa019c621805f14c2320a027c9e3009e00240db83a90766093402d90bd0b8901be2188c4880cf2dec8028ab2809f1a34033822d009e435c6438ce5075e0e841738ce9036a06bc0d883a90766437c51c8cef0e0e33dc16b8811063e01ec0a88517000a43444fc404f809e01bc00281cf014e06bc0d88151063e145c11683a90766039452940a780de073c2d685b5014d073e00281af03620ea41d0807b02cb054c19640a7a19214f2037c067036a06bc05580ad0856094c02789e3075e0ea4037807b0a2e03d415c81d703f2424a037c3af0752019c0da81af0156094c4f1822d063e03d415c81d703f22922027c0670d1a06d40d78d0d009e094c05880ab0856007460e8c9518ea001456680130f52299452784b31a3e2fd469385c71a45013e0338ceb203a1d943b5900303c607e463a81b503662adc60e801d009d019e0338c4f19d6096c116822700ce313c675825b0d1a34341d085990eca1dac80790031566078c0fc806f183a2adc63a406f836a06bc0d9805707c60f3c64a80ff0202286a033c3a9076603944f1868d074216642d685bf08a6019c624806f0a2e10143da87b9200640c46218b15189501be116807b063e08a43b2876b2006029c03781f9188629f462540a780f60ea41d0832c80df06d40d781b10366054c002804f18822adc6054067845a06d40d881b300ce10c4674825b014e2674037898a81cb105487e824c814f096c21881af036206cc0b2809315b201be54d80e518e1019e116806f13c2029c8138813080618fc19a835f04b6095c3da905f19d2403c0e780670dbd073e0d781b302ca0f3460281b5035e06940d983e30076119460b80cb00ae1c340e7839905fe2d7a053c9e1036606bc0b2822d082a43f40358c33186e2dec12d8765201e400c05349e1835e06c4585809115c901be0da81b1036627844c889a704b633a4633841521fa30cc03783bf07c6386a633c3af07520ecc1d0840320be1b7c0728c66814f078c05390d28d1b1a3486bcb4321931854864468d87520ecc87189e3036e31bc1d483b321ae16ec2d690c921c21a3427180052031438e86f805b04992d0e2d683a90b6a0e845a150e187520ecc12650df835e06c43b850d7849a423e00485ad0b6a016c84750c9a14a278a863cca3190e0b5464650c3836a06c40048086a17b16b42da8615211f14f484750bb8442176a84ac6e70f7a1dac84a4b43865a2d0a85bc4c7028d42d610e8056a16706d40d7802304ca02aa84ac4050452424628b831f00f51a3684786150b5a06bc0d885b50a7a1a340a8508f8b7616b40d783a90b7e0e8403d85c106594236196807a9e570074795506f8aba12c2836d0590245418603080b4a0bb142c24950598a0e14342495055851a037a825c5010abe0eaa822c57b0d9209f487050418626048a819c4010a861e6c817c7e30a45401e02e800e9d273a4c803800ea04706e4173500790e2088c4394e9390f2003a71cc177210215841e14d138512091a680c12319f314341e04cf39176003a45cc8b9001d33b61a4832c8acb11d403f8565085120c6689883099af0d3c15a4cd5850e3a4a660c4c9090532fe7f08b971481180e1eb8602995f0dac0c84a7f802e1b6a50ec30914390bc619282f114fd26a624d82a91352102a4f4c3250ed61df453f81c70531097e4db89e88427097c10981f095632ac42638f82995b395c77b817b1e6932a627284e30a060f7264bc33105fa1e4a62dc60f000a2f0c2494c2d8c1e1252609c2970eee403c2f14c038422075a5fbc10d002603da5fac60f0956124a5f9c5550a0216041d54beb97d618da5e1cbc307812fc623984710bad2fbe2ee8bed8bae0a3c87f4beb86a2) (ReplayFast.packedGroup 6 0x28ac1d483b30f0a09345a84131836206d40378c6d01660632089c04f00de02cc2dd85ad0c1a139c2488c4d18ae134436d86e314ca403c827842b011a31442418499009e134464d408da02214d4004841280df02cc3068491009e044c046841502620afc0378c4d189e315c62984d10dd6284442087a907c6314466985c70e6101be30680b309221bac3de806f1a52346c127c431080501be248804f0c1a0afc36d90d90dce1df405386eb0f7a1ea42d685bf08a602cc2dd84e700de3434202812d16ae33ea037c04f092206d40d781b3155613442f18a7b05ba093c8678ac107c601bc01d8c1d003e014215fc60d0166013c6618cb1196e31142688b40826301640168a28822718340598491009e120430a8131198632c465b84d114ca1b6c218900f022631120c6c491187e315c63f815f014d04c630684810922013c17786e30e261b6c80786e70efa0ebc2dd80b3091a12ac33e84990b5a139c1d0802d026206342f183e31a4a0bac0278c29057d063661f818d1a791cc602784d11a4e207462a41318922120402782ef0db6403c3738759091a12ac30a80b30e6204c469e8cf502262db462a47318166013c6198c3f16da044c611413181660bbc01684810922013c37187130db6403c36f87310dce1d6430a848d093206d40d9818d09a2178c53d811307c601bc09882dd07e620744f080e4831b124463f818d207e338414e81d88227013c53d842b02261712177c3af0b7602cc2468481095619f424c860d009e06bc0d883a10366346c61b89f11a3200b44ce89fd05de33a416e87f093fb1834638849120360634668499d8c1a02cc2dd85ad09ce013c1d781b5035e06c41d081b3160226cc4d5806d046a2c5c5958cd105de0ee46924481891a126430680b30922013c4ce8d1b1a2232c468684c909012676059804f0e0a16b42da853d00f60c7c24886e70db61b8c3b5900f209e26742418491036a06bc532842b103a31445fe80b0933b120c68f448d816616ec2d6860d09ce12344ce804f036a06c45018d1b1a2232c46868c370992147c55189fd00d62cc2501c04f016612443828ca6936b124402787051421267630a848e8e1318342488cb113e2029c626448d816616ec2d6860d09ce16d40a6853d0b7e10a4246460d87520e8484680b30b5a16d4306853d0c2a209c2e28709133918362d685bb016614d427189b50c1a0fb4876840907b526d62d685bb016614d427189b493df094c53449b9875e06d40d883a907660e8468f8c6d1879252624886e6816702cc53080b3075e0e845bb82e7075e0ea41d983a118de1c1c005800714721a6c4a440b396862ddc30980b307860f0420a83e3137213744da49b987520e84196807b0a2e124437587a90f7a26e425983cf080a34324dcc3af07420b9c38340b387520e84196807b075e2ddc17380b30e0d26d62e2899d800e4062246c48d078512464da899d20a2000c89289b509222b6460a4491936a0ebc1d483b3074200540098490936b26740da81b118da00b4514800915a642f4852499d933a26d400b801918c126d64ce8c2f003630924cec9b5133a29224dac1b503660fec85a49978552097a4c4c23514ed261e4c7873300d6226603889888e6706d40d881b3131e280c0368986814f013c3718733014d02360da81b1005a0232104c8990411263e0d881b3141e06d40d98a5b00d2263a098c04f18ea313c0af80a782f604c484880a6913306d40d781b111322b8c03489b8913306d40d781b100e201b44cb463f80c240ea11fc1b5035e1bac53487bd04a6101c21580b0841306d40d781b1169a2b5c03589b4839f025c5344161836a06c44f78bd300d22c9a099cd11138a32c2053c17b026501d63828a64809f43cc64f804f082a01d463e90c31856038c57d80a7192901d603a8c95009e10540da81b1005a023461580a78832327203acc8d21e6327c0b08c2b009e06d40d883a907422d7c64186b5065a0c9442b806b1131013e0538c2b0c7e013c11f8c9c809f013c64180a71856073c00086ff00ea057c62c404fa1e6327c0278c9500c627141048a05001a2d7a4e2c0e1161108261048c43014e30ac0e7804f192a06d40d98c990dd629dc608882f19222c1c452463fa1e6327c64281b7140a18fc116901b191a321c8638b608c7f43cc64f8c85036e281465182091886029c61581cf036a06cc31f8c11105e324437580010f521f5437f8075138a32645838a53973233624e2d0f3193e029c615804f192a183c25581730a6e345a31fc0a714ee30aa104c04f192a029c61581cf036a06bc373876b089202c41298ba8839f005c62c40a7809e058464a404fa1e6327c1ff802d009e1ad40058a28809f013c5a590f3193e27b462183ff005a06d40d783b30742321c134825b138a18fc5a3404f809e06ec5a583ff005a0ebc2df85b50766073c011801d190e088487284291725013e5a58c2b18b2005c5858c43014e013a0e7cc8d036a06bc0e7807b0a2e101452987bd064a1bb4641822700be08220e7c1b5035e0ea41d0831f065a409c02f90d0814f2b3484a404f991a32140da81af03663044690801d00a2321c1f181cf085602b402780a71945073e1ff81b5035e073c70d82531922113c0584b0b9856316400b8b4b153629dc5854b4b969630aa5d4ca6719392d7e0d781b100c614ec0a94b4b847a)) (q (ReplayFast.packedGroup 6 0x1bac3de84050806145c215843114b230dc1dc83dc80eb01d40b080b11846039408986c7181503966268491009e16ec2d68c5109c2131c37587bd026606c40168c4f02620634202806d00d62c02058c16100ea124402780e5186e043c0588c3b098e04cc8678c38816330dc5ff806f0922013c2d681b5035e06c42df81b3138a114c61c8c25086202c437386eb0a2e1dac3de815508060c7c5348229012226444d3818702220cfc22f8788821f05840728c3717fe01d403781270922013c2d681b5035e06940d885bf036606244e2802d08a630e4612843116fe2d3c05889bb15ca1b7c13b833f0a86130c0b4809b144e1d0412e810f073106260b080e5186e01d402785bb0b5a06bc2df8c3b09c2131c0998453187210c45c040e582c201d409980e4830f124402780fd0dd61ea41e540e5809e16ec2d681b5034a06c42df83b3074200b4229820901ca262c0c48187012609a40e780fb031a139c3208611214a07a44e7899b1392115c2a886570cb2276c41686cd09fe293435c41e98c820634104804f039e03ec0da81a5036208fc4d289e5067e07a432b8659138227d44fb830304ea1b3425c423f8c820ebc0da81a503620ea403889a103d2195c32c8999135e20b415a830304ea1b3435c899f108a0ce454c418d809e08240e780fd036a06c44ef416180de12440d781b1078a023428b8155063e058411c8a69026600b41048491009e1bac3de86e70ed6094c04880971316073c07e81af036201bc1e2808d0a2e055418f81b3036a20bc02782290dc206d40d8840300e206344d5423989221b9c3b581af036201bc1e2808d0a2e055418f83af074229a483b8253186606e47488c6f05d5073e0da81b3131e2264399418d87a60efa0b0c3c5011a04cc0d981b5105e01d46118c0b0262044c628413395f601ba098c4910dce1df43b58c01035e06c4037851702aa0c7c09381a5189e00b428e820914d208a4136836b195e08e462587190f260a6417a829a822701bc02781b5036627140168c41021a261a03ac06f092206d40d781b100be01d40aa8153063e00144f780aa816701bc02f81b5035e0014056842b0922297402740758c7e145c0598075003a0c7c2488113047e30e2089c0b3063e00b40da81b3130e013c248823f0dc103960d88161102601b40358afe80eb01bc53c85ad0a2e02341e2806f00be06d40d780ad085642cc02784910b760ebc1d084e105ce1c1c03a40b380de017c2dd81af036216d40a8800d01c20f0c35a84b0811b02340598cfb09221bac04680b30faa31c40988d0d0f7a12cc0998113031a344424d80e4831b31c4037804f075e06bc1d483a1036603842498bf50c26346415c82eb132d044e04680b318e212443718713022612cc0378a55090a346468880e117e904ce04680b318e2124437187130226126452a84851a3212ac6884131811a02cc03781270266121404680b3009e01bc09381330992346c2488c71093634640988b03170a33a2098c06f022606c40d980f30a762852089c08d016601bc0938491009e03fc67d811302661bac57987d5090a03bc6384113811a02cc0278cfb01fe124468686eb0dce31c43ea87bd0efa102c072cd19213e0f0c63e8499090a3442058c491205a02c2059c0b30966000c80c40b381ca12cc05940e5805a01bc0da81b10b7e16d41f68ad3145d02ce80c806f036212cc0d7800502a60fb41ed8409077d02c62038c38811b01bc05989c5036a013c0d98131105e044c07280b1031a0434046418d89222c9402740e58922051c67f40b1858201bc05989c502621a6c05881b3036a20bc08981b118da1244027814705a630ec67780b920fa07e4072810d132504c6059806f138a04c2059c06f092206d40d781b10166017c3b886eb0f7a04c401280ad0856051c2038d1e826312440a38d10816702cc072c08d00de12440278c770a7231c426e807b18d631fc18f86e70efa2d5a059c06f092216ec2d681af036202cc0a38d1118ee1dc4273800b18dd02ce0378491009e06d40d9882f01660394625814705ae314462b84dd18ed02ce0d981b5105e00b403780b3063e01ec0988539211e28a2059c4910dd61ef403781b5035e073c0708539016606342038a69012a26fa059c04f0dc202ca0e7c491009e1b6c86c8113021a04140c681471a3d063637587bd039e101a098c491009e06cc0da882f0db61bf437587bd005a01bc1d983a100f614e4089810d16720b040988d1f18762acc05c8269008207e483e41318922051a089c491028e307a059c06f0b7616b40da81af036216fc0d985c1142a26545318069187102c6248814718a10236248814718f101be04680b30c1a32c4027806f0922298465d89b50dc60f8c8278b8f1fc1023603780b30c1a1244027808d14c2044c6998d1b098e25243b58a6f036206d46368c3f035e02c41298a671a71044e059806f011a2984030804f036206d46368491035e044c382894914ca1d643b5842b016202b41298023047630cc5338cf0822718340378a61009e34442648d11036206d46368c37092225240a3876b0a2e01ec18f80a795b63452046c0b30b7616b430684e700de06c40da8c6d022604c4384804f02f606c40da8c6d07fe12440d781b30dd6134405387d514ca28445908a2b08560b34046818d02be03a424189b8831b06bc0da89bd0366) (ReplayFast.packedGroup 6 0xe16453889d08c2121444a910511560cf40af853f0b8607f430b863d0c721a942aa831910661a54347837701620a04301889282bf44140af429586aa09660db828b049107f60fe82a5159507f675f82a71db9057e242815f052a15541c2892d112a234c1a181a903f607f4242892d0d9614fc2e1868f0d4620cc41b83d71532096448385f10c0224a2292c32d024e14921c2c5bb052a15542ae800b086a057c29f838503f607f40de82891206224447a88fd035216fc2e1868e8b7f0cf4365853f0b7e23fc2f885ef11da23dc12d82590ade115c2008a990f9210ca2dfc33d08c21804841880504b2066c47686a50bea0a9c47b84011f8d0a2600581b7068e12e4043828904910e162e188e9111e0cf41c285bf0b820d1c34786a306ee20d41968741024e05a22e0c00b0116383a2dfc065046a12e446745bb852a16e62aa85b58b861a521c2c2a5054e0e122d0c457080210ca14ac5cb0529159e3a187de852b057c2428567052a234c44780f311bd0a5624281fb03fa168414a892d01e625ba14ac1a9090a14fc36583430d4a20dc54c82590b6a0a941678323052916d62e1863d1fa5168624285c30c7a22541528fd28acf12142e1863d1db90e160db88e9111e0e143bd8127064a019411a88d7119e0d1c196839f048d057e2e5815e8a4b1214490892d068614fc3b086b111de20d425c874100ca05a20afc5250b6216940dc815f0ace168415281b51f3d1686242853f125a22541a186a5106a1d040b48065046a12e44774567890a170c0dc85b482bf149424285c30372049c2b382a5064a225448e815f0b4216d631e8fb68b43170c0dc800b0aba15543478377065a0d1c0458e048acf06e47ce45258b9612142d885a50b8606e475a81b50c7912162e181b7090a159c2488637062a1684292438591d20e1444745ad80162a122d5ca0d0eb516865f08a828b3b06dc66b45678ac6149624283c2898701a403588f4897306dc1254491836e0aea246c56f08ae40ca242c5b10b4a06dc0da82ba889b172c7124409915617ac44e44059c3a388470789b102d10e561ba85e884e706e47458eb505a63b020ccc0dd0332028c0528b4683332d3c0508baa823b09cc86a40b789d6169c2db81ab096602dc07380e917762ebc5db8bb1177a15b4096850b0d9e168c3f58bbf0e86066437887ab060e05a42d08065080a046c26883e4816f13ac2db8409023a00ac05b8bdb089a1b3c06e80df00ca01e42bc857516a6028c5eb40b7805613ac2db81ab0ada0e5405b85a300ca1d0c06f874f0b3a272a1cac02b0b6e1b3c5e48bdd179e04b4285803f00762f645ca89d918ba11fc82a805b18f603840ac411d89d606ac242856d023a168c3678395179204b41ec411d8e8606643a7811d05fe2eba242c4eb0b4e06ac5e38bbb179a2f6c17f86cf07b2047409381290e52066438586f30fa606845eb808f0146275c240c27d0191102627581ab0d9a0c1c204811d0e561c9c41187eb0ada2f342d084cb0e5910263668665096613ac2d385b7005610140328079016e15e42ba8b53089a2f5c05180dc880b06ac01580df080a102422685470ada1204366879b210a12140738bb10076271a242c73b01fa059c093819f0e1512065e8803b13b511365e6803b13ad10262048bcf08ce2732204c03b08c62762202cbcb007627521f4c3a7075a0ae21e9c58301650f2e2c18555094607a405980e507a90ede3bb87cd15850ed626287770efa403c8298a528767159c1ab8528875f0ebc6c38d91055235821d7c3af1b520aac6b243af854e0a946b643ab87ea0efa1d4c589077e11a408f43a1877e0dae212811e85df3d442e48f2e805b00b424942cd87860f0420a9042857f002400280ae857b11ac23b90f8805b00b45e14031805a00c212ec02d2095093e0168be2848700b44f9423f805a316a11dc02d143908e60168bd4842f00b45b54209805a2b420f4c02d0899073e016888c836b00b488841b3805a090a0d8c02d219906be016900a834b00b45c1418d805a1f020c4c02d0da9061e0168d2a82c300b484b4133805a1e7a098c02d0da5047e01686d0822b00b42924113805a16e2088c02d0b55043e01683b681cb00b41da40bf805a02fa059c02d075502c601682bc814f00b4058811f0e3a000c05340b187d210741df40a797e6104a046c23b2132120a03dcce720e608ea03ac217131a0c3460d406f80c20452027c6c906d21e5a016c06f036206d40278c6d00b600b4042404f8b6a01d42df842900de013c18f807a809f01bc4e2804f0922029c0468cef167e33fa046c08d0922013c37587a900de2a942158a4e814f124404686eb0f521b9c3b580b100de013c552842b16ee29ec56d8d3880f714ec03d408d80ea16fc2da842909221b9c3b581af036201bc046851702aa0c7c05880a701ca01ba058c06f016630e40588c3701cb110455240b180de02cc61c804f016230ec24885bb0b5a06bc0d881b3078a131c27086e70efa14ec0aa8c35063e1fe44f38299184a03cc4d940b380ea105403784910166017c61186eb04721ef41278c36816701bc24881b5035e06c4059808d186e145c0aa8153063e0014534823904a642aa059c04f016230ec03a841500de12440d781b1098e1bac86787bd1846101428b80b302a502c603789c51872038403a84150922437c53c80031846))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e4003830f0636141428780550e191cee235873388da176a394cf1d1de20a9c785470d90de06dc30186e19ae235d41538d7c8c9f19d418c831b10de1ca4370867b0cf2105e20b85a90aeb001c32784e6882f237422a886f035623842ba84f30c1217ec4728cc50df21b3c23c8471011e213446d827d0f2a200c40687c30e1a1bd42198417018d1ca633d83150632234c18d886f061e235433c815f0b86003400381b9036e02cc38586750e520f8447086030e0a19244758585092e16d4398c2d50e5b3c242628f0c8e5319ec33c831906360c3c18a88d30e16057c059856b10de23542c6858b115e23ac07d83670e5223642e785f68e5322bc01583e30076176c4268839011e064c3a6884303091c2e0af80b30b8602fc3fe886f11aa057c0db80b3017e16442c488eb0c022384384c6490e0b3c4c77c82a71e511b86237846b109a00ec46c46d585ae0b4c6cf46d3807a21ea368c1b70da60b543688d928da706e40db8d85054a358a368c2a505aa35ba352c039007e2162351c58b0d1d1a6e0948ee48cb30b4c16a8e8c8c43235401f89328c1b163426f460391aa03fc47046018c0224ec07d88c28c0303f407f88b68bd7226c45183c7113d16fe07780e71141029605286f88b6b3bf478384c51e0115fe478807d112d1586191857f064a12160c78b1d2111101e2bc857f12f108ae30f83010cd504de0db82b4818306e417640538aaa014c2d4815f0b4e02fc2c180c1026e08ac2da844b1f8908ae12d844b1cd904de06081b905da170c00680530b12160c24b85a902be169c05f813705a616d449d825b098e39da09bc0c10b86003402985890b06125c2d4815f0b4e02fc2158e650b7e3f4412d831f20ea293a060c45100a7170c006800703720bdc20383e100a608ac2c38593032e125c176813705a624ec49e80c11e9a147c7f140c185a6131c7ac8325018217f209bc2f70456101c09b422b85ee15840dc800700160bdc05a82ed04a6014c047856b05a622dc54b8361064a06443a6884321121b044a24053800e0bdc00581b71ef208ac029831f0bd202b424284a91c2603346d545e98b86161c2c986968457001c00582531a6e02d2029c007080e0f847e281b71ef20bdc11587652006078c0fc81ff1b563c4c1158765201e06dc7bc85a70b52170c00680531fa2045424b4053948212141f180531c25101e17b8007001606dc2c0858d0b1602d412984070b6a3de42e0c5c91fa916fe2e186968b6b170c1698767152d101e17b858d0ac10bde2e181b905ee16042c5840705ee12be2c585fc85ef342c17b800707c239b412d8fc50b4e06e437c82ed1e320b4c49d84af0b0e22dc07e812310ed12be7e285c3152e0c7c360869685ef342c17b81b90b8616042c584078bee0a1413483730d2d0bde68586f90b860034257843112c60bdc24b8965080e147c26385bf1dd1101e7e881b905da16d479142f78862094c2b581b90a2e16142c39071080e25ac45f83610f6a1ef4364908905da402480186ed108a24dc04c81e305ee2dea257c1b71cb2170473b84af095617562e58e7c8b8339940dc82ed1c860b4c263893a8b7f1b0434b8113050a17da2ddc3f5016516e615290388b6b0b4c49b45af850209a221cc15f000e0f7c1ee8589087202ca2b4c3f7016515860dc8f07036e3be4003800b016a02b4129848509522cec6f64555836e3be42e48f268a4f172c79444af8b8600342498581092912a60ff801514d5121611a801915ed04de0bc8f13036e3be42e1800d0b0e065c24b8ee91e46147c19281370e6a27a2230c03b0072247c2ea88d2889b03cc077886a880b170c0db82bb06262faa1c2c28721fd07464b383c712a5057e1c2855d0abe1014242815f089a257c481807108c1057e1c2855f0aba1014242856103a2057c0db889108123dd42578f9305523a9a226c4a908c207440af81b7089a18847c9444d880a12140058385086a15740e8815f036e08f447a8419089912a6257838488c3002c1c2855d0ac21014242808b02be06dc2578460890b0e142b0855d051110161c2855f0b710e1688181d102be12142e181b70c7a43bc2548ea90a4e0e142024527895212142e1863d02be06dc7c981b7090a170c31e815f095208f455c8e0089532ae487781d1095218844b7452585523dd2254c1d102be06dc31188ab01e6092c254890288c338040e8815f036e37641548df6889b3dc47c482a91d450746882844d21de1d4c2268485112a24942e1863d125a057c0db8569084e092c47784a901d221d40af84850b5e06e40db872508c2246c179831b1256186427b81d11ed60b547bb44a99d4e08f46ec44618b5e048a226c5550b6a121449684850ac222542ae892102be002c0db828911de022c2f580711bfd0aae1558ddc880b23e4079889083bf149c208415f8b9243c40db81df02be0e1655c824a82bf12141c281df0b86441431e892d02be23bc11a840515723892202c9250c3224ac2ea83c083bf077c8828485070a24b4005855d0aaa16d423088ef011608d4226800b086a12641a1853f0c2e12a435288350e821012230c5c3068e1a3c1bb8524870b121488285b10b4a11840da81fc83bf057c242853f112a0e1488288ab0ba2174c454889b09f60c040ef861b10610e162428895220a057c230855d070a0e9c1d286c721fd11862e1863d03f9) (ReplayFast.packedGroup 6 0x6a4197816902ce0b6452b80c309fe043405d87ed138e0b6c23c83e7176108661aa834b06a22ebc1b0835715f204a436681a9065e0e9c3848bb90a7e086439c908521ba1c640c8808f0126271c06e802b0e362edc27b87f50f36295c22c804917611c6e1aa834b06a22ebc1b0825d0b161a9635b8bc08a7f0d441aa870917720d5c57c854d0a7e14045db421986a20d543848bb906962ebc1ab8af902520e9419781670d4a086433d46a586a20d543848bb90d9a0e9412e858b17821a9427f870b8432295a352c35506960d445d7836106ae2be4094832f074e1a9435b470986aa0d2c1a88baf06c20d5c57c81290d9a06a41d2832f074e13c438587470e321bdc842870902d21f4c3cc80651762117422b89c71766037c1dc881e8e130e9c1d2835106aa0d5c57c834b175e04a41b0870b0e921f74278854d0a8e2edc5dd853f0a1a142452b8bb101fa0f1c26a86430d022f0229fc35506a20d5c57c8547177614fc38480b28e1713c436681a90322063c047809301fa271c52b80dd005601245d88459078e0f9416d87ed0a9a306c5db46a5835220f442190850e9a1bd40b4819108ba019404786a48e130d541a58351175e0d841ab8af9025216042c28bb91782190c35c88430e9a063c08080fd175a1c9452b458f8ad6163c2c48bc117721b8632190888dbb18bc33e4305825204b45a48bbb0b0e0682079c32f0e8e42140b480650dee1c641aa835101e6126433d83a5074e0c1484e8049172e2ec2182c5b70a26144428380df177e2ec45dc80470d9a2e443e98305176a1e4c36e826f174d0b665d783610252069c1d2832f074e063c0c8808f0246430431682190b6e13ac2888bbf17722ec43668101175a0b644e3804701b62e44032830502d21cf43a087430de20e643e9866d04de2ed43218ba70bea2f0216cc6cd175e0d8409481a7065e02442328ba70f3642140b480bb0f3a0c1416c8b908da7117c3cd908502d2019403586a581b6271a33dc67b14ae03a45db467b81e6039c52f4271812209c4064422b89ee08aa33cc375034518862c9819e8637144c18d867c89031924844445b8ca62e8a20bc6530a0a1d7a1f5c46709010c6618c8f7f047a37e218cc237046a385a187c7ab07c9097e23483ea8063009c0f9907d03ae07541bc8030847f128c05941e9884604ca052c2dd09a2041a027c4ab047d00f6237905480730c6418a830f063600342e18679082e00f422d85a90b4e160c2c8858f0b12125c027803910ee18842e7825e8073170c33180390c0221b40808880807306dc05281e9007221d44458709110107a60db886910be1c2442940a58056057c0db83ad014a03740f4867b03fe077477c89190c92244a33dc1b9036e16d47758efb1e0a180e153892684bf00ac1d68877007221545cf80dc809f116c33c830f007a163c2e185890cc60c6c2c8800706320c5438581b9036e19ec027860304be35ca33dc1b710ee246c30086e08ceb143c302c46b0165118639980b288b700f40af83190cf61cec05942078d4a1b4c423420585ae421a01ec03d0cf2001c0db8319062a0c3c18d8675040e08142e78055009e0ebc48d4205840e19ec33a803d0cf2116c102804f809e33246bf42058e460c3c33d815f0166081449f445b87f63312103c03d082e19e400381b9036e0c6418a830f06360bcc230891b126e180c02a85cf127e09ec22d82070eba201c30244618cea00f4003831906361184385c3fb00a917fe006800700163a4a230c1b91b2a1b546b9404f83721b5416e8daa807b1c8c20b815f063619ec059804f08c2211c01e887b0b9e17fc003800b015a164c2fb45ff8df217ea230c72302be19ec059804f08c2105c33c830f06361a9433a85cf0ece00e442a85c3001a001c0dc800b036e0f8442f80ff0e0a192443485850b26125c05685b50df20774385404f809e08162ff86c10bed06f6421874d21b5013e2b583ad0e4600ac06e808f08c2105c33c815f036e0c3c18d82f3074a0e7438d887710fa2214394888b0d920da43a9886d034e1ab4124888910e20cf40de8275009e1e4c3ae90dd0e32081435c82dd03251d4e2e181970b0e0cb434b471b8cea0eb4391802b01ba118420b867906320c3c0d5803f0e36173c310875301fe03ec4a8858d11751d4e394895706d21b2400383dd0ad6170c00681b900161d4c05a890d0b1a161c0ee8951092e16d23a9c08f02be0034003800b036e0bcc1d283ad014233cc3568249032625544798719067a09d43c94729800e002c2c985f101691c6e2e1800d000e06e40db893f0ece0f844b980ff0e0a19244c08585092e16d40ff8c4688c300ac391841702be0c54187831b075a21d4230803f10a6247c06e850f01661c6c2e789288e3715ac4918875123617fc13d845b0ece249c07f85fb011e028445a860506ce1c6c0c9472387ea0c64386c6090bb51c2e439803910a1193e30485fa8c0736546ce82a71b09146e30485f6882f19e418c831b0cea1c34385841706321c2c46e86750cf21c34327831b10de06ac18a88d3061e23540af800b036e0bcc059856b0ea6173c47286cf08b61d9c470860309e61c1408d86490e461c9c47587190fd616142c9841311c622bc394851b06ce063a3b3c58b0bed1d4e00381b700aa0eba385c70d062a0c644698679061e0c6c39d870a8e1b193c18a831911a6)) (q (ReplayFast.packedGroup 6 0x15c43698bb50b46023c3a186f701e605a45a4806b0146271a10cc35506960d445d7836300922ec407e8bbf09f603241ab8af90352158c2ac8bb31776117c2b88b6482ab0d541a88049176203f45df84fb01760d5c57c81a906962ebc32082190166158c2af855902a9086607e821884e32ee412e83ba843319041aa834b06a22ebc1b186af177e281c3598507107e2b7452b40fd86aa0d4447785c506aa0d4447780bb0cfe2f042e88b91019201245d8835715f206a41a58baf0c5203f432086730ca202cc5dc85630abe1564277815597662edc5dd845f0fb103f61aa834b06a22ebc1b1835715f20e94197867d063613ac2858a570cf62edc01f830307161c3c4e38065103e199a064c35106aa23bc364867f178102ee1aa835100922ec41ab8af906962ebc19783a70b4a169c38580bb176603f406486c91782164c05f8585176a2eec0aa8401081a32e207ec5a706aa0d441d284fd14ae1b1c84e40c988be1c2c2b581a90da6168c04786f701e62d242c38591177640cc5da40bb86a20d541a58baf06ae2be438585a70ad616940248bb103520cbc20a80bb138e03245a4836101fa211410c82710b4611645da80bf0d4909c61a8835506962ebc1ab8af90e16169c2d28bb10d922f0405f85850b162ed40aa8bb9078e0f6c65942198b4e15ac1aa8351074a13d427d84ef176e2efc5dc86dd0b1619048448bc081fb0cbc1d387430dee05a40798065011e036a064c70b0ad606a42c985910b1a2f045da8bb90d920d8c22c87d309de1bd43c7874310860c9c0b3816909020a5c52886ff0ee902ee1a8835506962ebc1ab8af90e1615ac0248bb103520e9423282190176295c27e80c91692164c2c8858d17822ed45dc86c9078e0c3c3f540c98b4e15ac2d283610192024c5da80bf0b122f045dc86c901fa40da064c1910e961c643798799072e032205dc35706aa0d4457c834b175e01245d883a5043211942b581a9060a2d2416c82710e9602ec3798bbf07d603245de82790ba22e42182c5a70ad6164c2c6872517822ee45d686c906c613bc526848084e311942d3856b0b4a06a404982d9176a1c6405f858917822ee436484ef0f3108662d38181805600ec84e8a5680930d5c1aa835115f20d2c5d783a5065e1aac02489c707ee02cc385818102ce05a40358bb3043200ac84e83b90cf50866197835106aa0d2c5d7835715f206a43558049138e0fdc059870b0302059c0b4806b17660c142b582191782164c05f8b49176a0d840c8845d0e961bcc1f58271177a17c45d34219865e0d441aa834b175e0d5c57c81a90d5601244e383f701661c2c0c0816702d201ac5d983050ad60e642c3858316922ed486d82190e962efc37983eb0b9e2ef21ccc32f06a20d541a58baf06ae2be43558049138e0fdc059870b030205a40358bb300ca15ac5dd83990a460ffc51d439986aa0d2c1a88baf06c61ebc42186b6860b005c059856b017a0e645a485870b2616345dd8bc117720d8c18287e70f5e1e3c421832709022bca1ccc0b30ad60d840498bb5021e02fc2c18bb917822eec36483050fce1f843d786f70f32210c0c784bf21110c16290847f07722eda0c0cbaf15f202cc385856b0e72437438c87e103020c145a483610126063c5da810f017e160c5dc8bc1177642242648520860b15ac2c98bc106c61ada0c0c7390fc21c6486e8743175e2be4385856b035206045dc80f31692161c2c9859117762f045da86c906c6422422e8521096e168a08ec127060901261ab835506a22be40d4834b175e0cbc1d3839b0092295c2c785a709d6143c2818709177e2ee4366830707b200ac06f80dd00ca05ac39e87410e4e1f945a480a1174e0d7c08e8399177a09bc2e98b9087b30c1c1ec81270252067c5a4458f86a20d540248a570d560d5c57c834b065e0e9c059858f1486037c047802b00962e44181871b0d0a19ea38dcbaf15f21c2c1ec816709e61ce45dc871903011c2e094812d1692161c5dd4685874e163c06f83b90d8d163e35580b306a20d540248a5706ae2be419780650b1e00ac02580cd17220c0c3878bb70d0a016c1dc808a8d0b0d541a8832f06ae2be43878bb706962ebc1cd830502d21ce486e87190d0a42e45a446858ad60d541a58351175e0d840c780fd0e362ee22c7c049074e037435580b300b2023c032856b06a20d5452b835715f20d2c5d7832f01160ee45db867b09f205ac39c873d0e321f6c0c08bb9093a11fc5dd86810b0e2f045a48363025206420c0c56b175e16342c08b49030203ce1b0819080930e942888049213902ee27b835506a202ec10c8bb506962ebc1b0835715f204a40d4832f0e8e1d34842884302d2059c2c7868517621c2405985630abe2ecc5db806b01e6271a384c5090a2219ea342c32f09ee0d541a58351175e0d5c57c81290e8e42140b480650dee02ec10c8bb50d9a06a41d384fb0b46119422f89c71766036c2b1853f889210a227bc35506a20d5c57c88ef0a8e2eec34285c481770d541a58351175e0d841ab8af9025202ec2a88bb308ea11cc23489c7177a2ed4049819122521d2a05dc45506aa0d2c1a8835715f21b340d483a501761c643cc84f109fe0b6e3858bb8817711542d88baf06c204a436681a9032202ec842879b09f613c45d88bb9021e11e45da8093138d02ee5d78361025206440c784550d9a) (ReplayFast.packedGroup 6 0x16041b544f78a0611c426d8b690ac602ca27ac41d016513a62558c2c839f01840e744d989b2137625380b2896f021c88a808887333934070839915f50ec627c83b0811b132404644b188d611e4056449d8b622c7a24bc437081d0ea61ef83a907b9125623a83be83d301740f4448b8932209a244c4c5090505060a087168903131453983d1055e187c6fa44638046082222fc20d05c607c222ecdb108b3171c6d940cf80b2033a175c2eb07360ae220dc7a7204a135a20bc27f04910fae19882930f621e2c19343e58a2233e21edc2f901fe04620c3c373030d08ee1a2823a87b3143c33e402187de207c50c80210a0215741e5c5890be602ca1dec3ed09ba184c1ef83db000a209c1e584968467126411943bb852e2b1c5fb407587f601d440f43b987360e9c13443a394f62a1c5ab43998a6e108c20e842100c6128c05983990b221fba1ccc15b02a60d2484043979a0201521c9c1530cf205621c5c53b15f61aec56a438787c2442405f431b8a6a1252187c3830c410c161d985290ab61a4a181c5770dc10c062bb848085b71aec2fc42d9862e088213cc57106d21914138d089154e19b210cc553068605a2102c3670afa064a0ccc659040a3a020c0c5c91e9505562e48f5a823b17246f840fd8b963f0a064c2d515e502de23284fd00760bfc07387ac813b06a42a9901f0d6101e61fb83c080d70c04337404986aa0d441ab83a515f201242db80b700d6048c33d406b86aa0d44024806b138e02dc5db847508f62ef4367846f07360cbc1d2834b175e0d5c57c81550a9a16a422a85b1035201e42d187eb0e861f6c0b3874f093a049c094811d177611f45a4809d081e14f203cc35506a2012403589c708de0602035c0b700920d441aa835706962ebc1d2832f0736066403c806b176211ac0c0406b87360cbc1d2835706a20d541a58baf009202dc0cc807915f22edc2a680fd023a059c39f87bf04322ef40648bb508d22ecc03585e1083503261a8835501910866197835706aa0d4405b834b009206641cd8baf074a01e4236818081fb0e6c19783a506ae0d441aa834b175e012405b819900f22be404780fd03032ed4064c57b0ade03245e040fd88d211b45d98bbd00d60e8c51a407995f205545db854d0b6e03f484e8a5700f21b3c6078bbd007611dc5d840798b6e11540d480790b4601ac3a18bb302ce11c408e8bb1011e06041c940fd95f22edc2a68455035200ac10c8bbd0d9e1fb42d186f30e860fac07e81668333066457c421988ee11cc1de41998cf60e942db812282ab2edc27c84ed05b502de1aa8351009202dc5de812d88e6045e23b83be81fb023c08e40b7809216dc22a835706aa0d4457c81a9074a1b3c05b8bbb0a8e03f423a847108d2271c5d88bb50ade045c5dc84ef078e1fac3d5818107c9045e1aa8351016e2eec02480fd08d22ed42b78471176211d44e3835715f2151c36784550352045c5df84fb0dea20343ca411786aa0d2c1a88baf06ae2be405b8bbb025a1d3c02480fd08d22ed42b78475138e151c36785b708aa16c40d488ef074a0cbc31786dd082e12c432086511782122c1b1906d208a280408b8a56825b0d541a880b71776012407e8469176a15bc2388bb106ae2be42a386cf0b6e11540d488ef06962ebc1d28739210a43743cd84fb177e1b7420b8641070e2f0207ec3ab009102de02485b70b620d5c1aa835115f20d2c5d780fd177e1aa43408bc106c604b45d98551016e2ee424484b0825b115423a8469138e2ed413e857b0b2d02de27886cf009211541ab835506a22be40d4834b175e0d8c05b40fd874a01242db86dd06aa0d444778c6e809313dc02440c98d022eea05dc673016502de2bb8643140101261a88355009202ec06480fd016e156405984eb17622ef4231835715f206a41a58baf0d022f041b185d70a0a2ee42bb8b64816f05541aa8351177602dc1aa835100922ec407e8bbd08c602ec064835715f20d2c5d783a5065e0e9c05985630abe2ecc5db84f504f22f042fa8ba709d220343a087910e9e0f9c33d802b213902de1aa834b06a20d5c0aa842b009203f4064832f074e0e6c10c80b70a26175a05bcbb709d62ebc57c8bbb025a2ec45de84630352295c33d80b70e9e2ee439f90850a0a0f5c3cd8bbf0f2a13a42b987f5138e00ac0cc421986aa0d440248bb101fa2ef423180bb06ae2be41a5832f074e0e6c12e827082ab0d541a88049176203f45de8463017603241ab8af906962ebc19783a707362ed410c8bbb02aa157c12e80b304e32ee428680b714ad086634085f682ab2edc27a8463035204b42b786f50b4620343a18a470f2a1d3c0b48b91138e19ec032804720a903f61aa835101fa2f041aa835111de19fa07ec35506a203f45df80bb06962ebc1b182190166055412e850d1772295c2bb864321122a9c250415586aa0d441388bb301760864059815506962ebc1b18049176203f45df84fb074a0e6c16c8bb90aee190c844883f0de219b417d830285b30d541a8834b175e0d5c57c83a5065e0e6c2838a570cf60b64322830385d62eb216cc3630942206440d90dd210a1ae43a7816b176a2eec032825e84e302ec1aa83510092105416c857704e10b661ab835506a22be40d480bb019201245d880fd177e13ec22f879921ba10541a58baf06c64224321827084f3117c0d4812d091a))) (q (q (ReplayFast.packedGroup 6 0x251c080855483f70a4c2aa80fb02022204493862d080907061b881c103f63fcc0db85c91f1507ee1b881490b861a5c08c8407036e07ec556822b0dce1d643b5877d052e0a6c198836104fa338c75582a1044e088c0f3424787be14441e94227834e2a6c123822684fb1b9c3be8297054a172476f424784aa166c657422b86e206e40db8f6d0b923ee20fdc1b9036e07ec029822a83f706dc1238eab036e004c0fd8d92848f005400d8d6f03f70f0c1e083f9022107062e1869702920dc429d81c1037207ec19282ed126108ae7b6801b1d6d07ee0db8f370032416c6f941c18b861a5c29d837103722ab479f81c116f23ba20e0c5c30d2e14ec1b8800d0292124c7ac81b91e7e145c08c84071c96110c7a681c101e61d3442184f905da25120e0c94f208e12120a4c119080e170c0a481c10d2203044a2893b09f2210c42290dd0e9a24c42b0866f1a5a246c198836f0d92069c19290db011e306c17983170df22a6412b86a483830c7c0a48119080e069c1b881b905da251449d86c906de13e442188450e9a061c3378d2d1236070486d8d05011e06e40db8f6d1e7e0a7c151832b153209ac12b8269121107060a4837103720bb408c893b0cde34b448d81b703823db41528eb6838304640bd837103720bb44a2836f080e069c54b825304aa07020eec29f054614f20e0c1b905da0a6c59f877720060794003800b036e0bf40e0853d1cb20cbc19d8339015623c42bf8d12830f101c0dc82ed128a13e4421874d06de3c1c2428193024e023c12d81fb1211052608c81a706e206e40db836704fa25e40808f07058608ac0a4812703ba24141238705030e24ba123c1b71df208dc1178ca50c2e0c044c283411a761a7a0eec1b91e0e001c00581b7068e2dd41ce839f06e6091c48c81dd04b623ac7218a8f21fd0c060db8ef906960cb4793839f046e2e720a4c979080e3ba40c787470e92066c37883010c2e05243178363130505262e1868f130a05243ad88ac860306dc2938ef88457170c0db8691129e0a4c115892e84fb101c2e181b9036e13e441f86f106023c1c77c827d0586158434889470b963ca4317894b06c713c43354301837206dc07d810105a622047b68d2d0aee249a13ec40709f2210c3a68367037206dc7838ef9090a064c093808f04b6061c0fd8577120d07ee0dc837307720cb20c3c1b7068a0cb41ce82b482330dc40dc81b71186233408c88c105da22dc1b48649060220fc393827d06c6061c436860109e60be41ed811b1e0e3be40ff82a5115e22d41888be0830f0dc44668119118209f41b188c303720bb445b83690602211432486c91a5a22d431a81b905da22dc17a81b719423c1c77c82a31532095411781fb116622c44578317030d18d646181b905da22dc32481b705a63db42bbc2a503310d8e18f88c303720bb445b83690602210c32486c90aee00346838f130c0221b428682d91f8a131c25e836318ee404463481151e8e3f2c28b868908aa1cdc4ee88ca85b306e47d0815f000e44241f080b300a610fc7e5427d918623341b881b905da22dc1b48301108a192408c88c10d92170c0068007001606dc34888b90c6a18044368d2d116a0cc417a82931a0e3e847bc8a9904d608bc0fd88b1115e0a5416c8047118e09f442543d382be001c88483d307c118d6006800b000e22e40dc82ed116e06dc7898293116a08ae31a82ba8233233446183710b8600340dc8499092608ac08c88c508fe0bb41b1c8c3037222dc3248fd106073ed41698f228457233446183710b861a44465830300720d8c45b86490456185c3118583116908ae24c85c3036e08ac5f0863c86c706e433943039196126446185c30c6e232430c864304573f5c0dc8fbb05da3ca416988b6823300342e184990926230c27688cd06e2001c0dc800b0d1222e41b186851192190c181883f0de21c9c11588b50d4e21b417686010e5e0c1c791849b02311a9e24c84048d0b2334461837103721a1432482ed116d1a160db82b7116a003400580070d1222e42e184990926230c1b880c1116e0a4c7898fd10c02131c4368fc507df0fbc53a40c181820dc650380390b86198c1b8839b20450dc6503837102be1a12352c90711a21a9413d8275122a0a5447646a59216325c46846858ce21ab21b8ca070072170c331869106e2408a292c14919d91216203836f090907f60db81fd1d4e14947c942db8c120b6a2c1c1b714450b6e0af81b905b643e413485830cff10f4059467b8d9e1b344be46798b0e0dd40a781a08ce70dc4174466f82f212cc300810110ed155e2ab85810165199e26482dd12751966365809c8943128427f87730231103629a840c8ca3372411e8e548c63148415482a71bb118a6363881f07f60314377821d01021886696805680e720a4008841901721ecc37f80728bc3109c05990a90dad16ae01283dc8b470b540f2459787da175c28588268b1f1a9c21443a987da0ea22b8cf8f05523dca2a6ce850a9a3a322b1cef71dda0aa473f455f8146068a2a7c3c7012639b22a6c4c51d0d15262a4854f0a961534596454f8a922ca42a98bfa8a9315242a78551165d156e1948690856f0d4415b40e981ce03a449245598cb23a0a29ec6c90dc9074e1f481d28a6f3a9476c82a71d7914867008abd1c210ade18a8631056d13e61b7908886d716ac10c41af835e) (ReplayFast.packedGroup 6 0x251c461800d00160a4c493859d02a2228c0948226847706e4176893b128e230c006800b12e2056c091812f044f3b8c16a8ee88233230c08a894706c2069c06082f3007225d411388810232249c18888e104ae08ec199833711f625dc137c2950bb1095e137827b122617c44b9423b89fe1b340db8a99104a2cd415d4119818206e408c829d044e220401c8975022a251c06085c31276180432f829302461a044bb822b8c7242ba113c03912ea04544a380c10b8606e418683131276197c493829302461a044bb86390c363c44095cf9f05ba3f5a091c947118600340dc800b12e2056c0978f471dca0b7479c411581821a0c4bb8115024608ec3008881025600e4189822a82570454060868312ee048c11d86011102185c2c189270c46306c4b64123918603041bb868b12e204ac2b9868312ee151411389750072408c49d836704ae249c19e82f50245095e1a28136844f045446180c106ee1a2c4b8812b0ae61a0c4bb8545044e24ec300836705f6220413a8123065e0cf409b892682471b2c0d381b90d4220ac41b871915320644135808f04ae048a13ac6cb034e06e41898317124e238419e86a1105620dc38c8a99032209bc13a808f1226166447d42558c0218b4440423b83720bb42f68655047608ae4ba861b124d045646180c106ee1a2c4b8812b0d0625dc0038227045624ec30b811504a904ae093812b065a0d24451425586ce15cc2a2818f0e8e1d240cd87e30f0e1a8434e8523071e034c16f422b8182230c113893b022a06dc77685cb1e21089e0dc81198d760bb208ac36705821a2c4b8868306ee06dc08a81190586089c24889270d761c12113c57312ee151418f8617044e249c1a2832d024e063c14c87470ef2066c80686a1068208a2113c61712ee1b2c0d385c303720a7419e86390d4200e441588370e322a640c9826b04aa023c091c0b10772244a08cc5c303723c1c32f80390ce206dc0dc8eeb1e0a160c301411585aa06e40db81231dd503062e1800d037206dc1b880c1022a04644bc82ed12760b5416b864512ea00e41138927056e1a44347831f0b06145c31984931e02121c14c422783720bb449d82d7036e0b5413e41238b923c0a08cc11501820464203837103720bb40e0818704560a7c1b786490542089c30b81230d1218bc49e893909da11fc2a082c90fae127c077862d10ed0b2686e86b68547034c7d8412383720bb40e08187053e1924150829d044e185c01c815f0b861a3c31e89430a16048c7ff866f10ee225c3ad8abf0ec50a8632481c1030e00e40db8be112350a7e0dc82ed0382061c01c85c3001a06dc4a282d505ae0a7c4978583056e18cc3478493029216d214fc1b7037209f62bb8eea845703041b881b905da07040c381150b8606dc34882b7045625144a78293125d08ae060837103720bb40e081870b861a5c0a481b70d220adc08c800d0c92089c31784930c5a08aa123c719192d08ae0dc82ed1272246c337887701de1532113c0390cfa0f6485341dd83ba0a941538eca83bb2c34750417b836e14dc2b881b7054a14da08ac371018204540bd84c509a2170c00681b905da3c340e08493030e142c01c8bf50cf905ee08a80c102320dc40af800703720bb40bd83df07c207040c3867507de10fc3378f0f01a63c2a0e0c6430c8e25120c3c9830c9225020bdc1b905da3c240b5866f128a190c316894082d706e478482dd1f31052600383df0a1e0f4a08ac11912f203041b8814912f206e4176893b0c8a25d401c811501f606dc776814d8b923c3a0a4c1b905da24ec32290a912e90456091888081e3001c00584b103b9030608c840706e2057c0dc80f11f4203047898601022a0404164888112f213e441f86f102920b647e2814d02f639940b581871f96014c05981c103bb0f544b141c1800e002c21580ad033311ec2fb418782be001c005818714ca10ac209840f015a14bc23a80b2830f06dc7bc8019217e384a0b5c1b71ef20f8c508801b1d85053606080f106e23c4c3008119022a0404440840712f213e4421874d21b6023c0dc8fa104b6244c37c82c9107e1bc4091814989d6144c3368974822b03c41b8800701823c4c08c893b0cde04547a38c771fa2131c7e283df0a220b6208ac371023203c4060800d1e2605244a2893b0cde170c093814d112e04ac49e868902d6250c7e28553098e12f43fb8fd108aa416408a414d82be27fa0a4c93b0cde170c3488697126205ac7e284c71fa231dc7a381290766225a078c11906e205240e08199063e00342e18493080e06e41768187128a24e449d866f09f2210c3a680f121b60534263847f127a05ac6828fa882d7001c123414d837234147da40f1880e06e4176894509f220f4842819b06de24ec0c38939063e00342e18493034e057c0db812702f603c47da8f911cee2a5c12982550bfa07742248451123605341a28529127a04ac44b40f1863e11fc14d893d0efa1de434487350dce40344a181350a960d0c35880f115b605aa0ccc00d0b860524249811906e2057c0dc83030aaa03ec08082d3110206640bd8e5d07860f0420a84710a222a8c0598faf0a5e111c2ca41998232101c1b881c1063e1554080897909f2210c3a681b703720b4c7b68367034e436c113801b0331089e3718a692062095c0ee829883f71b9c4f441c186e2052408c81c103f6)) (q (ReplayFast.packedGroup 6 0x21c20a4c1b7112217ac18c412b836e25dc481810112a9024e35d8092823704f434a4093825a024a080c3c70631027607f812a8127024c01c83f50bad024e2d480470706067c02383830c12040404e846908e22fc42fd85db0502024a04ec04707061824080800b036e027408a80b106a6021c125411584fe0a1c39d864e813b011c04a83830c120404120809d027e04c40af83a702ed027602380950c2e0e0c09a809c812b18242db867d198a176404a846b050217ea04ec00b0116182463b8127008e0404003910908aa06dc04e811b0292056c44e88491122102408a415b86d61d6c26188331592218a0a4c1270c1216dc13583910162044c04a83590cfa18cc2a486a1106620d41eb8741029208642618231109d05264538795109104062378101014217ea09ac00d00161a0c3408158823706dc4bf886712be046c4814115863201b408a4129925a248447787611129048e1ae83ea823701b42f38319022b389c2628e20820306e4237822b0bf5031e37987c707ae031c219841903d503ee16786d881e316842a1880a81a310f4003800b04c2035c05740c19f8a131c7e8409d92e6217c4bb8795114620140cd875a812b18240dc81b70bb2175c1fe82208127001c0dc81b70bb608843168050808f06e4078809d008e024c17685550c5a048a049c6bb0181013602688b3012a212a026c09701262142023c1150182170c0948135023602740038115221216dc07881b905da048c07d8317213a00ac026804701a2040449988550bae11b42a7893681a3034445b88c911760bec2eb845508da22fc1e3835a826b001c08a80c1001604d208dc1150182001c005811b026b12c40a485f10bad046e08a80c10372046c1c08269050203ea08dc135013a04542db80f1037206dc0b582ed1e263be4783815b1212242c459891706ce0bec14983250af213c42548907031e1d248208727023621ca0b5c1150182170c094c6bf0251056e0dc8f0704b6390a0a4c007001602ac23780b4826b045406085c306ee02742aa81298cbe408c18580fa81a313c42778952813b190400381152212115407880c10b8600340dc82ed01a211f463b901118d2124c28b86810d1604d409184d1099e12fc0a4809d02d63d0445b89310252225a04ec1b705ae22dc4a189310d96225c094809d02763d220a4d117074a306a09ac64108aa06e40db814902b63bf477f8ee319123bec77584bb099604ec4f483250e6a253404e813482b706dc16a8f0b02763c3a0a4c1b905da001c00588b71262052449b85f508de242442a80ab0122274a0a4c8b706c206e40a489d3012e08ba0a4c8b70af2001c005808f0962064c499874909de0f1c3ee84d281a319040dc82ed000e045488480f10182002c0db8151025e22dc0a4815b098a074449b823b015a034418c824b11e108ee0dc8e3d04b608be049890910aa0e04115c28304d107460dc82ed000e002c2fa846f121202ac12d8e3c82b706e40a882ed000e002c78a815b12660f1c49b85f508de2424055825b1c7d056e45b8007001612c423c846b02b638fa0a4c8b7000e045488480f10016199c2688149077e12c423c846b1cce056e42a8093126d052620e8fd901a63f7a08ac11502b633e40a441518b6a05447d484c71f6905260a480c082a313242688fa2825f0b5416e872c825706e42da87310aa90456060815f000e04541ef83f1070d04560a880c1022a02ec078812302b617742eb828f045604bc278812a825f08ac0a8815b0bae030408a80bb01e2048c0dc822f03a204bc77e422f82a2056c2eb80c1022a03c4091812f1e11074616a8f19025f17bc0e8412b83f206e40db864705f63c4c7838ef91e3219b416788190e3204bc436887b0af20f1c0c9812b04b6286a097c66d10461cac40c81b9036e128408d82a5005604bc1108311116908ae08a815101e2056c49985d70182048c0a48515045617bc49b422b836e0f1c77785cb095a3c5a0a4c15f0291081678882d51e51056e0ad80c083173c8c16a8f0c82b7057c360856882a303040af90a902931b0405940bb82be170c35e80bb0cbd04be2bc87190326096c254412b8326432c04988730bea21f2091c66f0c0221b208ac0c102be06e408a803906160bb435e81198dae02ca08ac0c106fa408a07dc5dd08ee1762078c0c10d76046408a8947001a06e400581b705da24ec07d8975025603c41498927064a089c66b815081e3045407d89750182048c340812b128e25dc19b86cb0292145c0dc82ed1276230c1b081a7036e3c4c7768efb1e120b2c09781291146056c07887190f2609ac1178cdb11f5056e0dc808f04b6244c1c085f504d20a0c4b1809310bd03c60dc8f1305da24ec461815f0b86003471d820512c641a407880bf20ba3c32097c51706c23b94193853b0f1a3c2c3a68aeb031504ae0dc82ed04a9048e0dc82ed1276251c461800d001625c40ad8123025608ea07dc1b905da24ec08c8115128e230c060800d001608ac07d868112e2056c091812b825e2c3a07dc66503720bb449d89470b8625dc07d89270c720a4c30d812a81f725dc46181b905da24ec07d88810cca251c2e1800d001634b42ce896d0c6e0544451861902522c3c7a2422b823204544a388c301820034005823b0d02095c115859d02a21a6c451422b92ee19942e1822b124d095e0dc82ed1276) (ReplayFast.packedGroup 6 0x4fc0388c770b8606e405180a905ce197c54985ef047619ec2ff80c3013a23ec4a382231225030e49d88f11262242449f893d10aa24e4199835f0ada150423380c2825706e44408877025e054206fc1ad01bd02860238241019e046c038809302be03fc05980a10a1604062f785d68143024c0af80ff0166028428a40df8356211a067c357023501c6049815f01fe02cc85480708143024c0af80ff0166057c33b86ac80e306e402381a3032a014c1738aa518ee049c049815f01fe02cc27580a1040a037c12081010162033c2de858f00e225d4451897912c623ec13a895a8203170c354855a81bf081405086170b8606e402381a3032a014c00383e10126057c07f80b309d606dc1308113016204c419786a9027e18dc286850901be08842eb85b30202052409585f10aa608ec183818281bf024c07f80a10b86011c0d1819500a6098405886a90c6e057c06f42058142170c02381a3032a014c13080b106aa0d3431c40a180a6081405085f70353170c14a828b02261a42050c1b9008e068c0ca805305ce08140c3809302be03fc05984eb014225d449d897912c60bec1b4857b04e102860238205048206e40d1819500a60b9c5528c77024e024c0af80ff016601c421480cf0b5a43fc36b4071800e0f840dc85c30cbe05440c384eb0016022c13d827300da02840d48901115201c44ae41a98016022c00383e10372054413984eb0d9a0bec13688f7112223b447a89050af606a41b284570aa22802136c00707c206dc18c826d0bd6144404e886a84db06a419f807112b2243c4b0857b06ca09b429e427b928224dc4a2889711e224d413ac6cd0af6115c3c04205836e0aec102412f825e09ce6f682d31c2508ee48b894b04462402102c20501fe024c0af80b3047614442eb423b8346011c07f81950372014c17382730236001c1f08c770126057c059827d0233170c32f8118840b011c02981a3032a03fc2e181b905ce197c139811b04c2044c0588359000e0f8463b809302be02cc0db85f1049640a41c285dd2182142408cc119040a08ea130c00700160984663427382be04d41ab86ac8347011c34c81a281d304b407488748347011c07f89eb034504a60dc8be881ff014c04980470b8606e400585a70b22161c2c985e908261a3c1ba834b065a04f43db819705ce198c07f81870cfa18bc2fb85cf078103fe2fb815f00160a4414a808501fe10a403640ff8372381c17b8e1e80a7024c023815f03720e741d6805301fe09cc2888129016509ce029831702f503fe1d2839d053e011a077c5c30cbe08ec077888710ea21fc43b861f025a09ca077c0ff1282246c49c861f01de3b8207fc1b9036e03fc78385590e0a03a444a423b92ea24ec4b689270c3e11341394205813a250448d89390c3e03bc7658e8b09a23b820e0c449154904662e1865f03722204443887510fe21dc0a8861f0c8e3fa47fd84c70409014e01c83a5075a0e74049804702be001c00581b70492014c13d86e90382164c2f885ef023202cc18583110ba613ac0cf8699024e31dc09f813d154a02bc2b285ff035609d411d828284eb250449e89350d9a123449b423b800e0f840dc8151036e04bc07f8f191df23c4c11d85588383011c0e082748233024c01c804702be164c08c428392ea25c44b1895b0d9a123213dc053074a011c0af827b0d5a09d408d830e84f7014c1d2839d008e09ec1418241053f32f42f4819e8507170c01c83110c76024c023815f0b2602cc13ec5090bad09ee01c85d883fb221443885e51111037e06f80b2825b11342df887e80a70e941d6839d008e170c0dc812d00a505ee01c85dc81bf14242ee405380a6024c0af80b300721b5a029c39d008e014c06f85910abd037e1d283ad008e0e742e181b901be04b62c385930d2e0cb4094c19704d234da06fc00707c206dc1d283ad0492011c049831100a6037c18585c30072197c1ce815f0166067c0d18c77019a01e41fb8499036a04a413d81fd0b9206e40db8563025a3d843338f72825b06dc2b181b902f604b43338e9c84f706e4493891b025e0542096c1b9036e15c42b182a90cce3daa094c00707c206dc0948f831b263e447558ef900261fe2094c1290b9207f2094c00707c223bc5c582371fcd037e1d6821f01bd014e188830b0b8600e432f81b7074a0eb4124839d0126011c005808500a616440d1812d00da04a40c38e270b92380a096c15f0a7d014e00581b7074a0eb41248085073a024c023815f00a610a42098aa50a5e067a029c00b036e0e941d68249010a170c01c865f0126011c0af81b900da103c0948275030e1ab47038e1f0c76014c0da41298b8606dc1878127026a04a431c86310a420aac6fb4093825a024a13ac3a5073a170c348868f029e0cb212bc47909290406080887c838309041d9419b836e4312049c04701260702036c06d033623d212ac3850bb509062e1813f027a1a5a0e0c1b90bf217dc21e837f08d609a414085da830f07040c3897484770a945c541c1838225e4322893a84630c1c2504101836e220443d810110e1074644888ef01ce21c20cdc06d03362242036c06d00d20742036c84900da2272117c8550526215a10cc15f0c5e1ab20f5c3a70a51046e2e1813f0235074642d819b898601c4427419388e2176a0b5c2870bb504ae0db824b025625a20adc84f0076)))) (q (q (q (ReplayFast.packedGroup 6 0x2da042c08500e21a62042c0a3008e16340af85c30d2e0214059803b08f611e405d81130072175a05dc47b08f20a342ed40b781b6036414681b0815f06e41154085808e140c2c68084814701c4023858d0b86068485883750d2d01c6023858d00e2140c042c5b7023d01c601d80470b1a057c059847908f6035c06a80b6807701c4023858d02be00ec28380b3018618242eb40718c5a00ee06180470b1a057c2e181b7007602141a780a30072141403882b701660e5434883832162034405840a38186001c028808517362fba050c1b91b96373416a8dd2810b00ec061804702be170c0428357014609040578e4d0142141432984390c1902be01d808506ae057c356804700761634042825d06ae030c0af862f02ee002c0578bf1011102be14a85d6814700ec1d980858076030c08d804702be170c0b889ff0d2a06bc1df403b800e030c02880470b1a057c00581b70076021c04280af051611cc12480b3074a141405140af82d6001c05d4093837206dc057403b812600ec00380c30177014405bc1b9036e175c057c0392175024e06180470b1a057c0498501016611cc1df409381860f0201dc03b000e030c023858d02be002c1cf81a101260a3c14280af08da02cc054c5050bb9024e01d80470b1a0e7c0d080c302be175c28280d1016501a62e48d6a8077001c0618051012606e40db8127015200e4038803b10ee211c435887505ea0cec05b822d04ee01a4074820710de17441108281110a0e9c43986cf06ca167c1c480bb043207f205bc03b036e092c438403b818602a40388047012600ec05b85bd019619c401c800700a2033c14a8254819f001c02881b711e623bc0ad83ae8197011c28280390b1a1b7472684e2816f011c28280390186170c329845b026a10e431e84ab0c1901c602385050b1a06dc15d82b70c6616f472686530872137a01dc58d02be141405984550072001c02880df0076247c48d889510a601c417c80691812032a01dc039024e001c02880b70076226c0348858807716340af8505016608b4036846908e60ce417f845501be04ac27e80cf007601a408c81290da2227c45382cf05aa194c82288ac819f0ce4093884910c6217407386cf025e08bc0a788610a8e15bc8748166816f0ce417f800700a206e40db80cf025603a401f803b109a212411080e704d602da074c1b70232350c1528d3e819f0ce417f81b91266226c42c80e704ee02de613812f1bb60b3c2cf40a9800e030c02880930372033c07780fb17da0a3c1d28311049a03fc054895310f624cc44d8859123e01a4073812f025a376a054c0930186033c07780fb000e01445f68311051e0e9412680ff0152221c43288a901d224ac13b80b68153024c00380c300a2049c06780ef01f62fb41798311051e0e9412680ff0256037c36684fb020204dc423813110ea09dc0918879029e220c13c888b026a02a430d8888826f06e40db803b1092214c073812f025a376c11a8e9c825f06dc6ee82351d3d04b616982d5046104ae43b8855112e246c0738784820304a408c84fb0d9a037c080884710d611940654129837206dc6c282351a8904660db8d87046a351a080c2d305aa2b8207fc00700a206e40db88f1120223cc0e888ef10e2056c6b08d631aca0a9c16987e881f7001c02880df036e239c46a88d910de213444786cd060e00ec23280cb0496233a065c1b9067e09dc03480cb1a8a03ec6a340ef818643d2074c1b710ca22a4034824b1201033e2eb80c3808e057c2c685030b7502ee09680e9112902a6444836b10d5024e023858d02be06e417680930a060af40594093808e06e4176837b05ce0c2c32b85dc80a7001c21d83dc808f024c02980ff008e057c2e1819d061e2bb4054844915e102a618789eb033d024e029809302be03fc05980470b86003424984a5033e0c3c576839b15cd02760ee8fc314663dba038c02b007e00ec4698853051a43fa029c04700e209041c18053013a0d4c058828702360a54049815f01fe02cc054850f0bb502a6023807104820e0c029809d06a602c4143826f023501c604e809302be03fc0598053008e170c0db80a900e2143c28490a10c7602ec374812901de1a640c340bb8126057c07f80b300e214242878053013a06dc05490a11526030a051c3850bb901c604e8053000e02a4038804707be033c0518051070a176c2f781a88153024c0af80ff01661444054409d8126057c07f80b3000e02741f883de813b0274049815f01fe02cc02985c3036e02ec288850f0a12030c5f582ba818706e40298047019e06541738c770b8618ec08c40bb8372014c023809d019e065417380930b86030c05d8662818702740388047019e028c049815f01fe02cc85380c2819f01c407f8093001a002c229853b0725030e02380c300a604a40c380a90126057c07f80b30a2a126404e8071085631dc003800b036e021402880cf056a0404098812b1df23c4c4e88e8c825704ac097413190d621c40348846825f37045228db4825700440868edb0ff23b32080c12b1bda353c0868de8819f057c006800b0652056412f83be8187040403840a98126057c07f8cf901650276049815f01fe02cc02980470b86046c067809d0a26143409b80a18c761ab204ec04704821a64049815f01fe02cc05085090a1e011c120838300a6033c058826b027a) (ReplayFast.packedGroup 6 0x17425b40a3886e028a095c0a9202504a60038a8a8247157411f411f87d2046e1a6824c823312ac307848e822f0a2c2ef41158a021372089c1131c4208d47c64113847a08dc6fe4105816604062538ab8808b2d140a0804481ff1c7c5a240fb862a2e8a078c0e9094e103430283be81df001c35a40e9884213d2073c061092d037e00b80190022358206dc5c91c41036611e8a9a814f0fb41e08441014d035e105820d042e0acc05840d187da012a067c3c120de0efa065c4c51039031e00980c3898a126c51f40bf898a229205dc4c7021102de0038c6e8103020452540af80be02d2056c25b14d502a6004905b217e418c21a85090147111c05940a1863e0e8a04bc3b7020d0256211863e812728dc3898bf681230dec0cf408b8c220e2a042c2f905c101f6587822680e30c24175406d95021f42029c60b0cb5013630a831a8097113c2d5404783fe080a01fc6710c1618dc1a88b1a807711e40258b66807300141d4400da01e00341e7400b8faa002c37540358b9238ca006d00321b2041c01f81e48017005400987cd098e003401a8e9f001631bc7554035806a00de0028208806b1f342638013006a3ab4005800d18de3ada01ac01320064364807800500120f3c1e88037006a10ac0f281e3020a0b4c1298179012e02d4716400ba1b2403c1e782d7006a041a003c047000e022c28285c30a0218ec31b86a90a0606dc5cd82b4800f002c01c81170016001c047804702be02cc042807f037201f201cc00b012a001c0478053011600ec0af81b908e602cc0388085007220e403e804c8073207c1fd80a88017011c0af800b019e02ca005c0950b5243e42ba8046800f014c023815f012600ec023815f000e06e4005803900da11cc05985570b160214061807f04860dcc2b28285012209a2036c03900a6011c0af80cf032602ca01cc0530076011c0af8007001601b40488039019e028c2ed4039801600ec003806d016a099c0af809104c2011c23d85f1016615ac2c0808501ae0cb4058812700720362036c04702be06e403680b3010a033c03f807d86e61fea036c07d001600ec0af81b9036e115430490f90bee17ec36186f9077202bc13482e9011209ac05688b111ee213c47f88f511e215f406380a106ce1d2c0368191024e05d2056c651046a08dc6e840a98c5e177204ac053008e057c049c10f0b12118203fc589095d014e023815f0796014c01d804702be001c00585fd0bee0a042e8851b016615ac2c0808501ae030c0658373065a02c40478091024e087c054905500fe02da029c03b008e057c00381b90016162c36186bb0166024c14082690962014c273409382be011c2c580b30c9e057c023858b0166043c1ea408b808e02ec045858b0d7602b41d680948117022c05d80930076011c05f85fd0b12037a045c0bb012600ec140808b015a02fc06180de815b02ec01d804702be162c36186bb0159022e0498281017600ec023815f011614a406d80d10b161b0c05640d18126057c04580bb0076034206dc0bb01261aec05f811300720c2c06d408b81760e9406b808b0d760252068c0bf01a2037a045c39b011502560af80950165037e0af8007001602cc07380df019706e406540e7887a066404840cb86e616ba061c0470b12035c06580c2817f170c34b80850076011c0af80b3017e0e6c1d382db0b6e057c056c0070372002c056843909cd024e0db82bb012502b60878503014602cc056847704d217ea06cc0a9016f22f44b081bd0309024e0af80b7012502a606c80a903221d2c3a687c710861adc4b585a112f5036645f88c50a861684200902f0f8902a60d3838d06de0d9c4b5898312f6251422b80f1061a13fc445409382be011c04985030166002c0878477000e0af401d84b10bf61be404a409382be024c1d3870d0d5a01c405480b2819f16243b340a98152011a049c0470126141c06780d701b1033e02380930a0e057c0bd80b10d86039c0598589019d039e36180bf06e6037e2fc846d0bf902fe0af80be81b7170c4d640c38076011c006800b0b02030a067c08501970dcc2fe40938126032c06780b1008e035c05480d982be1c3405940d780e20d2c042408b86ae022a067c0390639024e067800700aa024c2ec40cf8d860e6c065804702be170c067865d0a0a182405980d18d5a01c2067c39d008e2e8c2ee40cb808e19a42ee40c382ca021205fc5c315cd02de03888150109028e28184790165021602385c30b022f1203ec04702be170c25c8085010201f4051850308f202cc2c0858b05121a5a051c4b9010a02041df4085808e02142818505000e141c02885dd0a0614141c285d7074a0962042c1b7010a0a541aa841702be06dc2fd85f9017e04541244091815a114433f40858972057c00581b700e202cc0428473145a1e8a042c15f00e202cc01d80070372002c0cd808508d202b42cc85fa8117170c34785250d21021600581b7097201c404383530492057c08a80b280e3011c2e185810d45013602688bf10ba0244488403b807601c40238085000e057c2c682570145021603880850cf200ec023858d02be002c05d80b308ea02dc045813f034242c41cd8304816f011c2c68071016e066c0d040b7807602dc00380470b1a057c05d80b308f20f74042853909c102ee84d8046816f057c023803b08de0582051c0b30a0e)) (q (ReplayFast.packedGroup 6 0x37246f7825b154a10ac6fb825104050266096811d03022a94215809903ea2994262819e81330604552842b00c604b408e800704b6036400881af04a206c411e8a6700ce1d9437682cf05a6403c80488a5079a026404d84c1096a02f40c783e70f561d220d8c1d11f2906be7ba8a670eca2ba477640d984b6036453686e70ed6299c77a40d981b23dd20c0c11d000e06040d3c0171d1d0606003811d1c8a096c0c0419b816e3cda0c0c6e70ed6299c799412d823a001c096844303823cb2096c11d025a029c18c8135153504b672a85c701de395a08ec12d038206040968007023a02dc03080190dd6172445284c51eb90606096800708860602096c12d033606fc552842b035e02dc0d3825b04a206c20dfc19b000e371c0b0c16104b61b9c3b58afd1be1066e09681bf154a10ac00c8a65098a066c2e48e7b03a303bc04541bf800e05ce00c819b01de172c724412d814e066409680a706322a6c6e7412d814e066c0c8400788fa0744096847d03a2027c09380070372038c0b8400782e611f400381d100c2027c1928b630dd61b9c3b5877d05360b040df8229047a080e05b8e0282e7027c23e81d102e6110c09a4173800e027c5b1817283a3064c0e841fd990239520f5cd9300263aaa0e8c1d1013e07ac6e481f5802e38aa0f5c00714e2074404f80b71c06005c75541d1800e027c373876b16c6067c5b98006837f22944008f94833f02dc72c4173814e06da003c127033e001c0b941b981be350c0098dd8836f02dc7c1419f832605ce0b9809f1ee637dc05b8f79034a1bac0bfc0171d3d05ce04f80a71edd04d66fc80171d4104b60938006813f04d40938007026a0174093812c800f017421190630be605fc003809f096d04b621190630be605fc0ef812d160a03760a181eb01b904d60db8173037e067c03080b70372006c37381350efa38344048e228373378c09a81b9002a34fa0dfc19f036e05cc03080b7037e006c37586e7017e1df4709832521cd06fe6ee8de900de0c9428b905682e7067c0db81730032018405b813500321b9c3b5818316c62bd47fc41358f4204d20b9c1b7033e006411a80610dd602fc36f8701016e05cc80b84150c7d05ce76187ff01de02dc77041358a6a185466e813502e506de0db80b7037e37346e982d5166637420dfc1b7003202dc07781bd16c61ffc73e41bd8b9239820dcc6150d8e04d440f41b7816e039c0d78a710363172471341af8b92383a0d5c615026b10742ae85350356002409a41ad8b923b5a0d5c53509d2404408a81a98b1628920d3c5c91ba106963ea87a9034733645cb8488834300542e48d4c833f029c0cf40e78032066a054c42301ce02a20cfc0ef033b172c2e48fe4833300640cc419b846a2a6a0ccc5c91c2d065654d81bf0159064e85f842320c603940bf41918b9239a20c3c5c91ce506161e08239091d060e2e48fcc828f13140a34165804605920bdc0270751012e0258b130ba62a820bbc2d715e5014e05b805282570a9414b4007800e04aa0bac007055905c60038f2a82d7001c80a4167800e1fca0b2c0072025003e003800e82c3006c6eb415f898a32aa0aac5c91b05053e880904d0b2e324a029c05301de05262e58154827f17247ab40539e6e014c006408d83862bca029c13b1e6500360a7808d05de08440298f55027e3d24177808d001a08440eb8ee7053a3d0c027c04f172e2d6a09fc2ef011a00c61088030827b1f2c3888bf6811b001c637808c80a70bbc0eb829d206a075430582b106da19c47a1828b0bba02c41f183ed0d8a3d24029865d09660b046fa83ce8243131c16981208233131c16987028223001c502408d811a04440068f3d1eaa3d0c07d80211e910446797808d001a3d5440f802109323d2424487d50dd6006c74b408d9eaa023417740fb96aa03ea046cd8102223d4c0468f491d2e031c006408d9e7a003441383a909320094773808d04b6391a088cf431e7a003408881f90b461d643d3905301f63d24413849919823b9a088cf3d001a075c14e87570eee403c07d8f4907da2f7c41340fb94422e5c66c407d89920b745a2907b07e5015e16a8b22807f001c3c1400d801a3d3c01f87450222053a006c0fb001a3d3c377881f1a5a015a006cf431eaa03ec03e8f491b02003479e8ee705ae134474b8b4521b208443bb8a16801b03ec6c08f431eaa01f47a482d51dce13440068777162a1d6438f813c80af087436383fb0c5228ec091847500ad03ee7978f4f01f600fc3a2813f022304646698c7d00a6161408840fb9e5e3d0c7aa813f00fa3d247a78cd31d2e0f8c1528ee7009f0b5c609403f9e9e00fc30990a505dd00fe177804f1eaa00fc0a4807d1e9208440eb8ee7053a03ec69283e318263d0a027c2ef02923d3c0278208807f00fc7a18f4f1dce0b5c7aa86132149056e30780070b8900fe797813f05823d0c7a784ab009e05240fa82151dce0b5c7aa803f056a2c6a0a4cf3d0292053e7a985c71ea105267a781491eaa12ac1e184f7078105267a7860f00fa3d24255881f034a3a5c6c081730f4a3b9c83c8141821a029203ec07d1e8504fe2e58f5280fb3d3c41383bd0042126425583a91b023a5c7a98027055201f41dd8ee6827b2d1474b4137800e401a028c50d0a12014209ac615085212ac251824f144904c60cb83e5016504be2e58ec0825b) (ReplayFast.packedGroup 6 0x3dc42e585c901de3fc201ec76d007a003c03e8052807b1db41328fa720ce0b040118165016e00f4029832505361df402290011bf6380c0698dfe808b362c5b880d31b1d00d629780a28017131c00580350089013e152804e8123008c132906700de1124830814b1a6e0242055c0db1ee500f601181f714260dec02f8023015e02ac01e81f284a304345044217842e176a127c4d1168909362e585c91e49073e0e7824b815202f2124cc650785045662f8f7e820b3a840098d88805b184c070802d0946045483f852d020a074621283aa822b136c08a83a0814302844fc81d1155d090e24c82cc822b0fd408a400f8046017c00742418026073211fcf871f1108ee59e8aba8473058402942379c36287c567423595122b6a051c0610146104a119cf770b8e3dd204bc2d31482131c04b42319f2a171c7cb422f9d563cdc8158e028187005c061422b802e32aa114cbf91ed1089602d8427163108564138499191610543758a3f0f7a12cc201842b0e3906261128d8c811b062404640db81fa036c0108d8d02f63d9c7798229156e1df410a422981fa036c752421581fa0b4c20580ef1f1d036e010817b042a08a40ff801501fa036a114c17b01fa089e2e48fb0842b03f410a422580263a9210ac0191b31078616981e0804b113c012418b966e062c780407f80fe3d82103c207054a0852110cff50b8e3fca10fc0bd202108662e38fc6842f0f642ec41b99de2006477f41a18342004c00b8d46834335940088ddc81ab03546b280151d3d035600d80d481bf06e406f81a0842b0aa47b542079d3a0a9c75a420584b608920f2c2d503ca019a101c81103cb08b45b041dd838a353c00b8d6e838b00440098de8837f35c40098e7e83130b540e281cb0df6168a0bfcd8500263a720b9c01b002a35ba0a7cea90b8e3a9a0a6c2d516c104c671a85c71c6504be0648a310b4502b654d8755015904b60eb8cd503b103f655480fc82473c3c2e38f1081fb0ef40a7882701fa182409140fd829e182407e40f1894603c2091c4a309b100660dd8018821710942f040fd8e3a322c2258123104d01fe2e48f9c804b009454985fd00fe1aec65440ed816e3de2075c4c901b303b4381848301d6268a06ac0131b0d0336002812e812f1e948079079012d02d624c810a80830434020407d833607ea01cc23505e100d65cb8fe0803300e400a801b003203f403e8035016a0b4c0f240b5800a37546af80cd103e0fec55a862a807303f406c807d000a002401a8007007207ec02980e1037e02340c486c7103e0fec20a855d159e10ac0968a6d18e6094c0fc82bf016a015406a8130825b02dc7914039807203f40e6808d0b9603bc028c0b71e5100e603e8005006a00e409680190036005410180511bbd04be55a8606825b01f401c80fd01de07745818b6e81fb04a407e8182821f1b1c40f8ab520dd0146066881f07f6014430340fd81de03f40a684c7021e04ba07ec0ef00fa00e407e410f803632aa06cc00701b2043c09480b71fdd043e06c812d01de01f4003817300a60384087417390122d8c3bb9003038a168a06cc0ef00fa001401a800708fa0364363881f0aba41bc2db8ab50851047602f811c80fb04a403e40d981b208140bf81ff0b720b4c0b942058b963b4a0f2c1c5039640e20f1c0b71afd071e05b8f18837f00540ff80db98e6172c0778f2080fb01f401a80db00be04740df85c9038e006c6b541c79ad60a945818d7a837f07fc00a86e70ea21d643b5877d03c607940df81c7052608a2101c01b01a2359a0e6c4c7195501f60c1803501b6017c08e85cb0b92369c0ff80ef016e3b04788807d1fad06fe69881cc832b070c0f2417984a605e405740db832a036c01a8129002a006c00c818902d6378a0cac129032906ae2e48fda832b036c003805303f6060a0a3c0d11fbd036e003805301b6066c06d800703f6014a08ec01d001d036e23e800700a600d406d8019002a065406881ab02c206fc6ba40db800e014c06d811d0a3e051c05b85c0823b03bc05b811c81b7001c01a8053040603bc06d80fc840703447de41bf898e1f3a0cace0b02d6368a0c0c181032900d60df8203003600d2101c181037d07d605b8db4837f06540df80b701de17520dfc08d037d07460bc8b7c839302dc6d541b18b9206c20dfc5c901de06c62e58fd2825b001c09641af816e37020c7c18f1cc506ae6d081611f7d069e73885c71cdd067e0778fdc811b1b6c80182d5011a168a0cdc1c903960bc20c7c5c71cc106262e48dbc830f3ca42e38f26830b02dc78f4181839207143b7417f8b9636ea0b9c5cb1e3905863638233103d0516375813f8f521ef426b412d8b923f1a08ecfcb1f92030c75d40e78b92039a087c5cb1fd9039e2e58ff681cb17242e58e7881b7122c0a240d98b963f22003c129000d02f630a85350012337405e8412813705fc6fb4007800e026c077809f9f1e171c7c6409b813e070404d409f8136018406c809f000e04fa06cc5350c2a33742099021088e048c0c2409b8326001c06c8aa515f614ec04d8187000e036429d8aa515f6026c07380da81b3027c06c81731b8d036604f817302c102f60d584210782043c247409b81c20622003c1e9000d026607290be800f02640e0811d000e37bc0d38007023a0264030812d0dd62294262819a813304b408e80070132))) (q (q (ReplayFast.packedGroup 6 0x17c05680d11aad017e02280250342368402f81291b49017e0af81c8804b04a402280251a96017c69f8d41012202dc6a7405f970e3502012c05f002e35a400b81131ace357c0f0825304b600946a8405f80be2e1c05680d11aa5017e02f8067970e35dc07d81e280bf35a453f9003025e06ba024cd5b0b8e3572022c0490342011407a80d1015a063a024c04501ea034409f8172808b04a402281a101ea02dc09a80491d723af40af8ec280931b6c86c86eb0092013402f80c30229017e7e8823b1e2501367eb81a51f9d01267df80ed199e3c22022c0f500be028c0248615017a01140264049816e012407380e905aa053407d822d00ce38c2074c1dd015a38da073ce2f03ca3b32024c0b700261b9c3ac877d025e039c0ae82a913c601244fd80ad1c95012618f8aa515f614ec2158445084203a470d90a907c61b5c2eb81f90bde29ac851869304460122051c0f500be073c05180b702aa00440e28ddf01f6378a051c1cf00262b345c386e70faa1d643be812f00a227ec05b806f0382145c5778f5880bf017c07a8185028200446f08dc50146377a0a0c1410dce1d640978162830b017c07a817b802605ce3738759025e05740b1c0ad0b8e02dc73d415d815a02dc73e405f81ea017c00980111bbe02dc0e280fb0252378a02fc05f02ab1b9c5c38759025e02dc746405f80be1b9c3ac877d025e05544fd85c7016e3d720aac64b016e3d7a02fc05f00021b9c5c387110eb204bc02882a913c60c7c0c2815501c2393429c8159093205720aac6e70efa102c1548b870eb204bc0e380010e221bac40787d503b608dc217842d0b8e02dc0c5849b151a01f407c8a55096a146432c87bb0c4d053e2e38ed68287050c76541498b8e3b420a1c5c71d9105067698e3501463b2a09fc0130022379c2e38de4826b3824706815f1c25045675e8fd102823c32089c0fb016e077203cc0e9036a01e207fc2d3098e03fc05740f183660752076c0b71f8900d62d2803481d7171c70c40bf817e39a2073cfe90b8e3f9a072c5c71f9900d62d3803481bf0c9410140a3827e412437680a3221503767f685c71fd5036e1928205034d02e605c8fda815702ac7e040d584323f22065cdbd0b8e36fa063c21d07f600741cb40bf8b8e39aa05cc5c71fb902be3ac877d162902ae2e38fc28153171c78e40a38eaa2dea021c0110085028607281fc813716c4112409982e607aa012c0fd0049024616b80ea8117066409a404f8152013a042c00b1ecd012e025801480d3063400a400b80160052003c0ef03fa04a4003806901563df2003c069002a001c7b18085004205fa042cf63014e08547b2400781de01a408a8007047e04a401083ed1916209c05b80cf082a1264728842b08061ee43de904f0dd6120c0f584c9037d01f656687d515dd01a60778129013e0054114806900e60212034c007047d010610980b0802b0054034804102b608ca020c091002a01a472780411ee23dcc03980ec808301a4020807d003e035203ec04100d20054051809a808300540348f730122393c0208003003e3bb46c381931eea42dc6fb823d0a2e058c53b404180d2005472780a300fa1b6c37e86e70ed637dc05c8f7514ce094c0f98e9f03f20104776407d80ea361a034c01500d201f40948e5280fb01d400a8069012235540778e57016e39640638e2a80d301d4094806880e710c40394069811600540c4806900fa005407780b7047e026477c813b1de90266048801501de01a4045807d016e08fc2188099000600140f58aaf05ae02842408cac8133005405b80ef0132004c0a740999b1e034c6c9408b80d20054048808b032605147c2408b812200540af80ef010b02dc118407d8846017420f8afb03be036a034c0df00d101ce2628243055d01a6048807d002a1b7c82f80731bfa01a47c64073812201f436d900f002a10c406580b7010a380c0398d92810b005405b8f9480fb024400a80ef00fa3e146fd8ea31f12030c05b8f8a80fb005407786e70dbe1df4380807d1b1a3e3c6fe8ea513f63cc457d841502261da203ec091002a1bac077807d1bb235840428e8f00c602fc0458eaa810b0c9411a8ea680fb1b9c3be80ef03b60264371904f0e261bac05791190936102c55d82a9151a29541608299096612d4191870700fa0212057cf3500c602fc0458f9681330c944fd8d911c0208d47c94069886220a200ac075002901162538535043e06a4078401580d227b407285cb012200540a28044802b00541cc80e501ce024400a80990dd6018c57d80bf082a26242e58afb0846022c71440998b96026200ac0ef03620374057801502a903760cd80ae81b703745058142815f03bc0fd81488147013c09b40998b92370a034c01b002a01a2048c0ef012205ec08a409181de05ec0ce40438172010a03ec2a90936024c77c404f8012418c21180990821012e094800a808b17247f8403d81221db2005c04b0015008e00d80151ad1002e01e800b00462d640734023816e02447c28f9102763e32005c03d001602dc5ac80910362008c0518f70801700f40058b59016e419c160819d1f023bbc7508ab1153d002e00580b716b2172c2e4824d1ffa013c76e400b816e2d6455081f920ce0b040488023046201d402283b5052e053c0058562807b00f43b6807d004603bc0d880b701473dd40698f7880fb) (ReplayFast.packedGroup 6 0x145c4408f800a0472044c005026d01fe002817480f700140b84079800a05aa037c00502b1013e10680d08047008c0c4404796c600ea022cb5d007500de00080ae8037023c003400980163d8a002c01b000a0ea400480e1008a00dc23e804f01de014405b8151008e01bc1548a9f01ce1b52037c0e10012019e07780d4808f013c00480e1003600141d48d971d5e043401b804508fa0bb40a88fa909ca0b5c0508a9500de029c860401b81de00dc0278045103e126400d8fe10faa1dfc263804707f60024070847d01c6033c10382bb024e13ac285850d0a022d6c381829917ce26dc162866d0272052c40d8b1117ca42142a3833502d21d3c00b87f880ab0584057401b808e00141d4800901c2006c7b14047800a34d200dc0e1000a0ea40268009808a00dc033804f008e025c00283a905a60024095801b054a17242dc877d03f207fc38a80551b610026022803700ce013c0238097000a0ea400080791b120fec0044079800200141d48045006e019c0278047012e0b4c0868013135203bc7c0404780ce00dc23e804f01c60114169800100f2131c03d8121079e41943d2854120f240c408180bb020e0a5c14d836105fe18940e183310762318c0234079800a0ea403c406787c6002600283a900ce002203dc045009e0b4c01b8005098e3f8452287cd0faa10ac86c90030efe04240f38179011100261e08499006e013c0008045000a002403c81191fc229140e687cd0856072c86c9003000e02dc03d8eaa80f3000400c8ea080cf0f0400283a9008a013c169800100ce01bc579801b020a022c066800680df03bc04e4067808a00dc02780a30399011601d80e100fe038400280451a6a3652022c0e1000a0ea405c8037009e09047564037825200dc03380e3035a2b7a01bc04500ce00dc758806f0109019e00080ef000a019c10480c480cf0014033404580f203bc0948044811b004c1698b3904a22cfc63984cd01e60d84100824680f304a4037c18300de06ec005822680df013c16985b903fe07e4152801b052e1df42e487151b7a015600283fb103e02d402a406784120142027c129016e01e40ed80670002013c0378f26809f01e4027800103b600640dc813b1df101e6027800500f2037c0574079800a01e406f8f0280f302dc00280d3006e3c1a033c03b1df5013e033804f016e3c9c78780e900df023477a4067809e0014076404f800a031c02780b700de0004033812900f101be2e385c9000e3bdc31f806f0496038c298802881db00041048f0281d3012c78140e1800a031a06fc209001500de01b800a81bb01442e38fa481b7082c0e94071842201c206bc4c505aa14aa008c12f0021035602885c71d65034685685d8819700ec05740c78412012a062c5c71f6102e601d8f988167171c02840b197423e92028c1291f6602dc7dd8f9f00a202c46ce405180a200947b540b19d6a323c78240af81de3eb42e38faa815b04b405840a1899202b201fc22d2035009e05080011cb61a1c6ae8027002638d2013c0a10002396c10881d7053a08240138e6b1c82073473a803f1cfa05dc73140ad85ae20ea055c05b174900561048014814f0c4c18b81d6813f2b1406b80f0812b0834562845f00e307c403881d6811300041698007032a0a5a03ecc8f1d6501e61e28f011bd605441158e8080cf3bf402cc059014e3bfa02cc0211ae603f4780821500263a0202bcd9b0b8e3672028c5c91f6d01362e48fa480770064000803b00930344003403b809a000401d8048809b000401d81bd000d01260c080068077006401d80011ee63dbc74f8049012a01bc6fb8517002e42dc776404980023dc405b8f7902763dd2022c001013d00ee0ad81b1000208ca016c05d084642fc01d80888053107403c400181de0002012c21d0dde0fec5c680c6800300040f48024800304fc0008029034e045c06240298052012400080c501ba034405c80a901fe0452014c049000201140ed80fd005a036c006802902cd00b607e80490002011405480b903a204043a280b300b20b4c0578b6101be1e9c00680e1005a14b40cb822102a6178c041812480930354000c0450c52013400080490262096c0f0811280930134000817b0092096c0f080ec80030114094804d00ce02ac00080d1028500060328013159a2e1c02f800100ae1f5419283210e22014415485c7028e126c03e8a8d01f203dc28e851909e605a42b384d48157034422e40678252013405580670026044c05787a720a632fc074406780ce04f2055c04d170e015c05b818680cf0f1406580fb00ce028c0f1404d808a013431481350156171c6d380ad1cc102ae6d480ad1cc501360948045009a0074087404d809a0344055404d825204d405b804d0b8e369c78782411f9901366d48acd009904fe3148044827b35ac2e38d6c826b3afc2e38ec0825f004c00b8d48825b086c0ea828b042d021e043803b077d031e06380808023359c0088dde823f09241df4117822a02b600980ac815302a478d41159b76171c6dc41139d12171c74540ed9af6171c6be40e9829e3b62073c49b027a2aea062c1491da5030e096834f1c71009601280bd843a031437783fb103e047c08d8633022d020610e80c50dde0fec363881f01021882051c2d3098e0362022c0450049017e4f182d11a5d0116062811f0ddd009602280250342)) (q (ReplayFast.packedGroup 6 0xc02480f50002002402880070006171c0008009004201640058d9b1f7201f47ce400b825200040048fb0800f001c012800a800f04a4003800b00f2023c03d8053001a003c7528f911bfa005c023400f800e002c015801d00f60034009808f00a60c9403c851f20ae08ba006c129000e01ec047805300120154042400b82520044006800b001e00546c68d931ac20b542628a9f01de364200ac129001e002c00a8ea51f22332c779401580160044006800f003600547558cdf19c6011477c401581ae1b6a009c1291f0a3e2c75184c505aa2a7c0778f88801f002400580111eda04a40af8084801700440068001001604a40048fb51e02003c035400d8252002401d800c8023002400980110165004e0948013002a008c04c82d5098a06940df80d90e42412453e80a50066358200ac00902fd004e000801301ea002402b4013802600040048066802300040048d9500263ab2006cf9b02be3e82005c0010012057c0e68f06801304a4005901b00120034094800b0422055c346400d8252002c122800d158a0024020400d8252002c3438129001a002400582110d1a075c81a80c7053a0ae406690ad009e17c400880270262171c73080c51ab50046094800b042217741f18009058e000c05a87650ed6403c20d83cf015212cc2688a410cc23fba006c12901a10026094800b08c604a400580310252002c040800d00120b040088003002a07340914015825203947e740118252000c37190790022369475e8f0d168a134408880c0802307340af8b851e25003600680090252002c00882e305ca068410880f0802304a40058011041208440f79035012a02b2008c12900160de4038400d8252002400182c10016068404f839f05ca139400680131aae36946d58073009603346d1400d8252002c7168ebd1d063b0c6b284c7005e06943908107042201a401989c2801304a400182c100160024562801100ca027c172801f001a00540148013005a106c3be864b052e0a740eb81d903da01fc051808302fa3a62016c12900162b1404f801f05ca00a4009839f041204a4160800b03da075c14e82970efe03340948ed5034a3b3a014c1290016027c1cf82c10052012c0eb829d052e1ddc3be900f20a603346db8cbf1af100a6094800b0582106c016400d825200240058011158a003400fc1290016025c00f820f00510036094800b0022000c16080150dce0514579864b053a075c0f680890019005609480090016004404f82e505820054016c77d052e0a7460140158252000c3d3871f20a6029c65f8e771ab2093c718401180120044094800b170a02ea008c1ed00290026094800b00120c2415c8211206900260948c03001500162e5802c800704a4001800b016203bc001801900760014045809d019206da002c005003204a40028003000e3df475080791b123bbc66781b6800b04a4001800900160132001c129000200d47d280031fb6004470b80371f823f7c5488f4b000a39a420a83bf07c602dc0368db1008607e405d4037825200d47e08fdf0022385c0008fa500063f6c5488f4b000a39a40368db1007e29da01ac003006a171c0cf40358002003c2318687006a03bc22c4035806a106411e8a7701de02fa01ac01101de03aa014ca3d00ee3472008c129000200447d18075042236bc0eb8fbf053a03147634011800600040088037015e36b410881d71f7a0a740628ec48023004405c8001002200a477e402d81de0142014c01100023abc3148d97191e02dc7d44011802208440eb829d00ea3c246bb80c51d09004610881d7053a01d40088eb91b42024c24d80ef1f850046094821103ae0a74050807515220f2418f80111d2a026c077811f00b614cc085401180ea03140fa809102ed000e001801103d23822008c003005a00441ff80371b4200f47e08e5f047a02ac0fc8034802302e4001c01100520ffc01b8001000600e46cb8f3b0026017c18f81e9018500e60168211006b2e1401a400380520004001806304123cea008c3ff006e07a40088eb900523a54031805f063e030a016c02d042202dc01ac1e9017500b600080dc805300a405c89ed00523f0c2e38fc100530ffc01b800100520c9409383c900be004402e842320b600b4043849d048a14a2004c129001100a6030803d1f4a171c0288035005100de0158075011a01ec037808f019600dc0298f7b00720a94762408d8102001c03a808d160a06aa046c007063201340cc8a9b03210076046801d00f202f200ec129011a033c01d800b015e00740478238811b00ec069812900160232069c03b08c6365200ec1290076033c00e8d9901a3118c005401d80f202f4094801d00163ed415180ae819f00ec03d803d1b29031e094800b04fe036a041ce9b014637a2037ce1500f236b202dc12900b601bc0b7816d023e020c06381d8818714ec06140c58252002c00980c4819b07540eb81e9023500a601481328187030c03740418252002c34682630081012e108804a818f41ac15c400d81460032062c6e715e61dac16080b480d71b9c40b84d105ae05dc3268b2509fe187403585cd104102ee80d81d71862046a05ac68d153a406a046cd850b92366a022c2d300262bcc022808c816700ec7b040ab94ee287c02140a79c7a38fc0d18e42801f03bc0594005800a003a051c005015502860028164812f) (ReplayFast.packedGroup 0 0x60064000400380120014000c0b7000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31558 : (runProg 6 (evenMask 217) (s31558,get4 s31558 0) p31558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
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
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h74 h75 h85 h89 h98 h116 h118 h119 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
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
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31558 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3823,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z995,Z4905,Z995,Z995⟩,⟨Z1873,Z5883,Z1873,Z1873⟩,⟨(R (R Z2862 u52 52) u55 55),Z6956,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z289,Z4098,Z289,Z289⟩,⟨(R u96 Z1232 96),Z4982,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6228 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u125 Z3134 125),(R (R Z7175 u74 74) u75 75),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z531,Z4358,Z531,Z531⟩,⟨(R u32 Z1426 32),Z5096,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3375,(R Z7325 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z738,Z4718,Z738,Z738⟩,⟨(R u96 Z1607 96),Z5286,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z6785,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3564,Z7536,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z4926,Z1036,Z1036⟩,⟨(R u98 Z1955 98),Z6022,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u50 Z2964 50),(R Z7017 u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z334,Z4162,Z334,Z334⟩,⟨Z1310,Z5004,Z1310,Z1310⟩,⟨(R Z2162 u34 34),(R Z6285 u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3181 u61 61),(R Z7206 u74 74),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4434,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u21 Z1471 21),Z5145,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2318 u61 61),Z6604,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3430,(R Z7380 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z774,Z4756,Z774,Z774⟩,⟨(R u96 Z1646 96),Z5379,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2466 48),(R Z6830 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3644,(R Z7586 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3884,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1121,Z4942,Z1121,Z1121⟩,⟨(R u119 Z2015 119),(R Z6102 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2999,(R Z7065 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z360,Z4226,Z360,Z360⟩,⟨Z1360,Z5030,Z1360,Z1360⟩,⟨Z2200,Z6338,Z2200,Z2200⟩,⟨(R u125 (R u119 Z3251 119) 125),(R (R Z7245 u74 74) u89 89),(R u125 (R u119 Z3251 119) 125),(R u125 (R u119 Z3251 119) 125)⟩⟩,⟨⟨Z650,Z4502,Z650,Z650⟩,⟨(R u32 Z1534 32),Z5198,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),(R Z6715 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3456,(R Z7435 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z897,Z4790,Z897,Z897⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5442,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2487 112),Z6867,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3677,(R (R Z7700 u89 89) u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1184 119),Z4960,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2044 48),(R Z6178 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3050 u115 115),(R (R Z7123 u89 89) u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u65 Z450 65),Z4290,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1385,Z5063,Z1385,Z1385⟩,⟨(R Z2237 u75 75),Z6394,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3322,(R Z7290 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z688,Z4618,Z688,Z688⟩,⟨(R u32 Z1575 32),Z5241,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),(R Z6750 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3514,(R Z7490 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4818,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1817 u97 97) u115 115),Z5592,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u50 Z2746 50),(R Z6909 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3733,Z7779,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1015 u52 52),Z4909,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1899,Z5955,Z1899,Z1899⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z6983 u89 89),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R Z296 u66 66),Z4114,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1241 96),Z4988,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R Z6243 u75 75),Z2110,Z2110⟩,⟨(R u125 Z3141 125),(R (R (R Z7183 u74 74) u75 75) u118 118),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4374,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5106,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z6526 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3394,(R (R Z7344 u75 75) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z742,Z4736,Z742,Z742⟩,⟨(R u32 Z1628 32),Z5303,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2432 112),Z6797,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3589,Z7543,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3868,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4930,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1974 u118 118),(R Z6036 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2973,Z7034,Z2973,Z2973⟩⟩,⟨⟨Z346,Z4178,Z346,Z346⟩,⟨Z1317,Z5010,Z1317,Z1317⟩,⟨Z2168,Z6294,Z2168,Z2168⟩,⟨(R u125 Z3191 125),(R Z7212 u74 74),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨Z621,Z4454,Z621,Z621⟩,⟨(R u125 Z1502 125),Z5158,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2330,Z6622,Z2330,Z2330⟩,⟨Z3436,(R Z7395 u75 75),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4761,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5422,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z6836 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3651,Z7603,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z185,Z3978,Z185,Z185⟩,⟨(R (R Z1143 u85 85) u118 118),Z4946,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u119 Z2019 119),Z6118,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3018,Z7079,Z3018,Z3018⟩⟩,⟨⟨Z378,Z4242,Z378,Z378⟩,⟨Z1368,Z5035,Z1368,Z1368⟩,⟨Z2205,Z6351,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7260 u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z654,Z4534,Z654,Z654⟩,⟨(R u96 Z1548 96),Z5209,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),Z6722,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3463,Z7453,Z3463,Z3463⟩⟩,⟨⟨(R u50 Z902 50),Z4801,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5460,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6887,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3688,(R Z7709 u89 89),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z261,Z4046,Z261,Z261⟩,⟨(R Z1195 u85 85),Z4968,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2058 112),(R Z6184 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3056,(R Z7140 u118 118),Z3056,Z3056⟩⟩,⟨⟨Z472,Z4306,Z472,Z472⟩,⟨(R Z1408 u89 89),Z5067,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2241 u75 75),Z6414,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3326,(R Z7305 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z695,Z4642,Z695,Z695⟩,⟨(R u32 Z1579 32),Z5258,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2399,(R Z6757 u74 74),Z2399,Z2399⟩,⟨Z3522,(R Z7496 u118 118),Z3522,Z3522⟩⟩,⟨⟨Z967,Z4850,Z967,Z967⟩,⟨(R u98 Z1845 98),Z5658,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 Z2753 50),(R Z6915 u74 74),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3756,Z7794,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3852,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1019 116),Z4913,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z5966 u75 75),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u125 (R u113 Z2930 113) 125),(R Z6989 u89 89),(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩⟩,⟨⟨Z308,Z4130,Z308,Z308⟩,⟨(R u96 Z1247 96),Z4994,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2131 u97 97),(R Z6258 u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u125 (R Z3153 u117 117) 125),(R Z7189 u74 74),(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨Z569,Z4390,Z569,Z569⟩,⟨(R u96 Z1450 96),Z5121,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),Z6574,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3412,(R (R Z7350 u75 75) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z748,Z4743,Z748,Z748⟩,⟨(R u32 Z1633 32),Z5314,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),Z6803,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3613,Z7550,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z154,Z3876,Z154,Z154⟩,⟨(R u21 Z1098 21),Z4934,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1990,Z6048,Z1990,Z1990⟩,⟨Z2985,(R Z7046 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z350,Z4194,Z350,Z350⟩,⟨Z1348,Z5015,Z1348,Z1348⟩,⟨(R Z2185 u74 74),Z6314,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3232 u55 55) u61 61),(R Z7220 u74 74),(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4470,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5178,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2336,Z6644,Z2336,Z2336⟩,⟨Z3445,Z7404,Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4766,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5433,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R Z6851 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3660,(R Z7613 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3994,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1147 u118 118),Z4950,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u119 Z2023 119),Z6142,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3028,Z7086,Z3028,Z3028⟩⟩,⟨⟨Z383,Z4258,Z383,Z383⟩,⟨Z1373,Z5046,Z1373,Z1373⟩,⟨Z2209,Z6366,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7267 u74 74) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z665,Z4566,Z665,Z665⟩,⟨(R u96 Z1558 96),Z5216,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z6731 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3495,(R Z7463 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z930 u66 66),Z4805,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5470,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2672 116),(R Z6896 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3703,(R Z7716 u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z267,Z4062,Z267,Z267⟩,⟨(R u32 Z1209 32),Z4972,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z6198 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z3080 116),Z7149,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z477,Z4322,Z477,Z477⟩,⟨(R (R Z1412 u75 75) u89 89),Z5071,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6430 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,(R Z7312 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R Z719 u74 74),Z4674,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1599 96),Z5262,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R Z6765 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3530,(R Z7514 u89 89),Z3530,Z3530⟩⟩,⟨⟨(R Z984 u115 115),Z4870,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u116 Z1852 116),Z5733,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u119 Z2822 119),(R Z6941 u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3761,(R Z7809 u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,Z4922,Z1027,Z1027⟩,⟨Z1934,(R Z5986 u89 89),Z1934,Z1934⟩,⟨Z2958,Z7006,Z2958,Z2958⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4146,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4999,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2136,(R Z6266 u75 75),Z2136,Z2136⟩,⟨Z3158,(R Z7195 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z588,Z4418,Z588,Z588⟩,⟨(R u96 Z1457 96),Z5140,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2300,Z6590,Z2300,Z2300⟩,⟨Z3424,(R Z7368 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z766,Z4752,Z766,Z766⟩,⟨(R u32 Z1642 32),Z5353,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z6811,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3617,(R Z7579 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨(R u21 Z1103 21),Z4938,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u119 Z2009 119),Z6070,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2994 u114 114),(R Z7053 u75 75),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z354,Z4210,Z354,Z354⟩,⟨(R (R Z1356 u74 74) u89 89),Z5019,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2193,Z6319,Z2193,Z2193⟩,⟨(R Z3236 u55 55),(R (R Z7239 u74 74) u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z645,Z4486,Z645,Z645⟩,⟨(R u32 Z1530 32),Z5186,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u125 Z2340 125),(R Z6682 u118 118),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3451,(R Z7412 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4775,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1749 98),Z5437,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2482 112),(R Z6858 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3666,(R Z7625 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u21 Z1159 21),Z4956,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2035 48),(R (R Z6170 u74 74) u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3044,Z7093,Z3044,Z3044⟩⟩,⟨⟨Z401,Z4274,Z401,Z401⟩,⟨Z1377,Z5059,Z1377,Z1377⟩,⟨Z2226,Z6376,Z2226,Z2226⟩,⟨Z3317,(R Z7275 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z669,Z4590,Z669,Z669⟩,⟨Z1570,Z5230,Z1570,Z1570⟩,⟨(R u112 Z2377 112),Z6741,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3505,Z7472,Z3505,Z3505⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4809,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1809,Z5490,Z1809,Z1809⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6903 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3708,Z7769,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z282,Z4078,Z282,Z282⟩,⟨(R u32 Z1218 32),Z4977,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R Z6206 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z3093 116),(R Z7164 u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z484 u9 9),Z4342,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1419 32),Z5089,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z6444,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3341,(R Z7318 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z724,Z4690,Z724,Z724⟩,⟨(R u96 Z1603 96),Z5266,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),(R Z6771 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3557,(R Z7520 u89 89),Z3557,Z3557⟩⟩,⟨⟨Z989,Z4877,Z989,Z989⟩,⟨(R u98 Z1859 98),Z5746,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6950,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨Z3780,(R Z7825 u118 118),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,Z4906,Z997,Z997⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5895,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2864 u55 55),Z6957,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z293,Z4102,Z293,Z293⟩,⟨(R u96 Z1235 96),Z4983,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6234 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u125 Z3135 125),(R (R (R Z7177 u74 74) u75 75) u89 89),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4362,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5097,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z6522 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3384,(R (R Z7327 u75 75) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z739,Z4726,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5287,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R Z6788 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3566,Z7537,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1044 21),Z4927,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u98 Z1957 98),Z6030,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2965,Z7020,Z2965,Z2965⟩⟩,⟨⟨Z335,Z4166,Z335,Z335⟩,⟨Z1312,Z5006,Z1312,Z1312⟩,⟨(R u98 Z2164 98),(R Z6286 u75 75),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3182 u61 61),(R Z7207 u74 74),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4438,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u21 Z1477 21),Z5146,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2319 u61 61),(R Z6610 u118 118),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3432,(R Z7381 u75 75),Z3432,Z3432⟩⟩,⟨⟨(R Z775 u75 75),Z4757,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1647 96),Z5380,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R Z6831 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3645,Z7598,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3885,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1133,Z4943,Z1133,Z1133⟩,⟨Z2016,(R Z6106 u75 75),Z2016,Z2016⟩,⟨Z3005,(R Z7066 u75 75),Z3005,Z3005⟩⟩,⟨⟨Z365,Z4230,Z365,Z365⟩,⟨Z1362,Z5031,Z1362,Z1362⟩,⟨Z2202,Z6342,Z2202,Z2202⟩,⟨(R u125 (R u119 Z3252 119) 125),(R (R Z7246 u74 74) u89 89),(R u125 (R u119 Z3252 119) 125),(R u125 (R u119 Z3252 119) 125)⟩⟩,⟨⟨Z651,Z4506,Z651,Z651⟩,⟨(R u32 Z1535 32),Z5202,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),Z6717,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3458,(R Z7436 u89 89),Z3458,Z3458⟩⟩,⟨⟨(R u50 Z898 50),Z4793,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5454,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2519 113),(R Z6875 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3680,(R Z7702 u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u119 Z1192 119),Z4961,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2047 48),(R Z6179 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3051 u115 115),(R Z7125 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4294,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨Z1395,Z5064,Z1395,Z1395⟩,⟨(R Z2238 u75 75),Z6395,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3323,(R Z7294 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z692,Z4626,Z692,Z692⟩,⟨(R u32 Z1576 32),Z5242,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),(R Z6751 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3517,Z7492,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4820,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5603,Z1818,Z1818⟩,⟨Z2748,(R Z6910 u74 74),Z2748,Z2748⟩,⟨Z3735,Z7780,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,Z4910,Z1016,Z1016⟩,⟨Z1912,Z5958,Z1912,Z1912⟩,⟨(R u113 Z2921 113),(R Z6984 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z298 u66 66),Z4118,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1242 96),Z4991,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2113,(R Z6244 u75 75),Z2113,Z2113⟩,⟨(R u125 Z3147 125),(R (R Z7185 u74 74) u75 75),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z565,Z4378,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5107,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R Z6528 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3395,(R (R Z7345 u75 75) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z745,Z4737,Z745,Z745⟩,⟨(R u32 Z1629 32),Z5304,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2433 112),Z6798,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3591,Z7544,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4931,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1977,(R Z6038 u75 75),Z1977,Z1977⟩,⟨Z2978,(R Z7039 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z347,Z4182,Z347,Z347⟩,⟨Z1327,Z5011,Z1327,Z1327⟩,⟨(R u98 Z2170 98),Z6296,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u125 Z3194 125),(R Z7213 u74 74),(R u125 Z3194 125),(R u125 Z3194 125)⟩⟩,⟨⟨Z622,Z4458,Z622,Z622⟩,⟨(R u125 Z1508 125),Z5159,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u125 Z2333 125),Z6624,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3437,Z7398,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4762,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5423,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z6837 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3654,(R Z7607 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,⟨(R (R Z1144 u85 85) u118 118),Z4947,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u119 Z2020 119),(R Z6126 u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7080,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z379,Z4246,Z379,Z379⟩,⟨Z1369,Z5036,Z1369,Z1369⟩,⟨Z2206,Z6352,Z2206,Z2206⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7262 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z657,Z4542,Z657,Z657⟩,⟨(R u96 Z1549 96),Z5211,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),Z6724,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3464,(R Z7456 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u50 Z903 50),Z4802,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5467,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6888,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3697,(R Z7710 u89 89),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z262,Z4050,Z262,Z262⟩,⟨Z1201,Z4969,Z1201,Z1201⟩,⟨(R u112 Z2061 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3075,Z7142,Z3075,Z3075⟩⟩,⟨⟨Z473,Z4310,Z473,Z473⟩,⟨(R (R Z1409 u75 75) u89 89),Z5068,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨Z3327,(R Z7307 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z697,Z4646,Z697,Z697⟩,⟨(R u32 Z1580 32),Z5259,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,(R (R Z6759 u74 74) u118 118),Z2401,Z2401⟩,⟨Z3524,Z7498,Z3524,Z3524⟩⟩,⟨⟨Z968,Z4854,Z968,Z968⟩,⟨(R u98 Z1846 98),Z5681,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2754,(R Z6919 u75 75),Z2754,Z2754⟩,⟨Z3758,(R Z7798 u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1022 116),Z4915,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5970,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u113 Z2933 113),(R Z6990 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z309,Z4134,Z309,Z309⟩,⟨Z1255,Z4995,Z1255,Z1255⟩,⟨(R Z2133 u97 97),(R Z6260 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u125 (R Z3155 u117 117) 125),(R (R Z7191 u74 74) u89 89),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨Z574,Z4398,Z574,Z574⟩,⟨(R u96 Z1451 96),Z5122,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),Z6576,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3417,(R (R Z7351 u75 75) u89 89),Z3417,Z3417⟩⟩,⟨⟨Z749,Z4745,Z749,Z749⟩,⟨(R u32 Z1636 32),Z5318,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),Z6804,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3614,(R Z7558 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z155,Z3877,Z155,Z155⟩,⟨(R u21 Z1099 21),Z4935,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2001 u55 55),Z6050,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2988,(R (R Z7048 u74 74) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z351,Z4198,Z351,Z351⟩,⟨Z1351,Z5016,Z1351,Z1351⟩,⟨Z2189,Z6315,Z2189,Z2189⟩,⟨(R (R Z3233 u55 55) u61 61),(R (R Z7222 u74 74) u118 118),(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4474,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5183,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u125 Z2337 125),Z6646,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3446,(R Z7406 u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4767,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5434,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6853,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3661,Z7615,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3998,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1148,Z4951,Z1148,Z1148⟩,⟨Z2025,(R Z6150 u118 118),Z2025,Z2025⟩,⟨Z3031,Z7088,Z3031,Z3031⟩⟩,⟨⟨Z385,Z4262,Z385,Z385⟩,⟨Z1374,Z5055,Z1374,Z1374⟩,⟨Z2211,Z6367,Z2211,Z2211⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7269 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z666,Z4578,Z666,Z666⟩,⟨(R u96 Z1559 96),Z5217,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R Z6732 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3500,Z7465,Z3500,Z3500⟩⟩,⟨⟨(R Z931 u114 114),Z4806,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1796,Z5473,Z1796,Z1796⟩,⟨(R u116 Z2673 116),Z6899,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3704,(R (R Z7724 u89 89) u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4066,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1210 32),Z4973,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R Z6200 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z3086 116),(R Z7153 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z478,Z4330,Z478,Z478⟩,⟨Z1413,Z5072,Z1413,Z1413⟩,⟨(R u48 Z2249 48),(R Z6432 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3335,(R Z7313 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R Z720 u74 74),Z4678,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z5263,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),(R Z6766 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3533,(R Z7515 u89 89),Z3533,Z3533⟩⟩,⟨⟨(R Z985 u115 115),Z4871,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R u116 Z1854 116),Z5743,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u119 Z2823 119),Z6944,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3762,(R Z7810 u118 118),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1028 116),Z4923,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1950 u34 34),Z5996,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2959,Z7007,Z2959,Z2959⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4150,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5000,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R Z6268 u75 75),Z2146,Z2146⟩,⟨Z3176,(R Z7200 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z590,Z4422,Z590,Z590⟩,⟨(R u96 Z1458 96),Z5141,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2304,Z6594,Z2304,Z2304⟩,⟨Z3425,(R (R Z7372 u75 75) u118 118),Z3425,Z3425⟩⟩,⟨⟨(R Z771 u75 75),Z4753,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1643 96),Z5368,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2459 48),(R Z6813 u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3618,(R Z7581 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨(R u21 Z1104 21),Z4939,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2010,Z6074,Z2010,Z2010⟩,⟨(R Z2996 u114 114),(R (R Z7057 u75 75) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z356,Z4214,Z356,Z356⟩,⟨(R (R Z1357 u74 74) u89 89),Z5020,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2197,Z6322,Z2197,Z2197⟩,⟨(R u125 (R u119 Z3248 119) 125),(R (R Z7240 u74 74) u89 89),(R u125 (R u119 Z3248 119) 125),(R u125 (R u119 Z3248 119) 125)⟩⟩,⟨⟨Z646,Z4490,Z646,Z646⟩,⟨(R u32 Z1531 32),Z5195,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u125 Z2341 125),(R Z6684 u118 118),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3452,Z7414,Z3452,Z3452⟩⟩,⟨⟨Z883,Z4776,Z883,Z883⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5438,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2483 112),Z6860,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3668,Z7630,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4014,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 Z1160 21),Z4957,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2038 48),(R Z6174 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3046 u115 115),Z7104,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z403,Z4278,Z403,Z403⟩,⟨Z1379,Z5060,Z1379,Z1379⟩,⟨Z2227,Z6390,Z2227,Z2227⟩,⟨Z3319,(R Z7276 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z670,Z4598,Z670,Z670⟩,⟨Z1572,Z5235,Z1572,Z1572⟩,⟨(R u112 Z2378 112),(R Z6743 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3506,(R Z7480 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z936,Z4810,Z936,Z936⟩,⟨(R (R Z1812 u97 97) u115 115),Z5499,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6904 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3710,(R Z7771 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z283,Z4082,Z283,Z283⟩,⟨(R u32 Z1219 32),Z4978,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z6207 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u116 Z3098 116),(R Z7165 u118 118),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z518,Z4346,Z518,Z518⟩,⟨(R u32 Z1420 32),Z5091,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R Z6498 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3351,(R (R Z7321 u75 75) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z735,Z4706,Z735,Z735⟩,⟨(R u96 Z1604 96),Z5267,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),(R (R Z6774 u75 75) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3559,Z7531,Z3559,Z3559⟩⟩,⟨⟨Z990,Z4878,Z990,Z990⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5800,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6951,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨Z3810,Z7830,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1011 u52 52),Z4907,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5903,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z6966 u118 118),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z294 u66 66),Z4106,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1236 96),Z4985,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6238 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u125 Z3137 125),(R (R Z7179 u74 74) u75 75),(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4366,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5101,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),(R Z6524 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3385,(R Z7329 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z740,Z4730,Z740,Z740⟩,⟨Z1624,Z5293,Z1624,Z1624⟩,⟨(R u112 Z2430 112),Z6793,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3572,Z7539,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4928,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u98 Z1963 98),(R Z6034 u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u50 Z2966 50),(R Z7028 u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z336,Z4170,Z336,Z336⟩,⟨Z1315,Z5007,Z1315,Z1315⟩,⟨Z2165,(R Z6287 u75 75),Z2165,Z2165⟩,⟨Z3184,(R Z7208 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R Z616 u75 75),Z4442,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u21 Z1483 21),Z5147,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u125 Z2327 125),(R Z6612 u118 118),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3433,(R (R Z7389 u75 75) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z777,Z4759,Z777,Z777⟩,⟨(R u96 Z1648 96),Z5391,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R Z6832 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3647,(R Z7600 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3886,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1138,Z4944,Z1138,Z1138⟩,⟨(R u119 Z2017 119),Z6110,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3006,Z7068,Z3006,Z3006⟩⟩,⟨⟨Z366,Z4234,Z366,Z366⟩,⟨Z1363,Z5033,Z1363,Z1363⟩,⟨Z2203,Z6349,Z2203,Z2203⟩,⟨(R u119 Z3255 119),(R Z7257 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z652,Z4510,Z652,Z652⟩,⟨(R u96 Z1546 96),Z5203,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),Z6718,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,(R Z7441 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u50 Z899 50),Z4799,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z6884 u74 74),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3682,(R Z7703 u89 89),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z247,Z4038,Z247,Z247⟩,⟨(R u119 Z1193 119),Z4966,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2048 48),(R Z6180 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,(R Z7126 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z470,Z4298,Z470,Z470⟩,⟨Z1404,Z5065,Z1404,Z1404⟩,⟨(R Z2239 u75 75),(R Z6406 u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3324,(R (R Z7296 u75 75) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z693,Z4630,Z693,Z693⟩,⟨(R u32 Z1577 32),Z5252,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3519,Z7493,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4840,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u52 52),Z5638,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2749,(R (R Z6912 u74 74) u118 118),Z2749,Z2749⟩,⟨Z3739,(R Z7788 u118 118),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z4911,Z1017,Z1017⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z5962 u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u125 (R u113 Z2924 113) 125),(R Z6985 u89 89),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩⟩,⟨⟨(R Z299 u66 66),Z4122,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1244 96),Z4992,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2116,(R (R Z6250 u75 75) u89 89),Z2116,Z2116⟩,⟨(R u125 Z3150 125),(R (R Z7186 u74 74) u75 75),(R u125 Z3150 125),(R u125 Z3150 125)⟩⟩,⟨⟨Z567,Z4382,Z567,Z567⟩,⟨(R u96 Z1445 96),Z5110,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),Z6570,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3397,(R (R Z7346 u75 75) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z746,Z4740,Z746,Z746⟩,⟨(R u32 Z1631 32),Z5305,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2434 112),Z6799,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3595,(R Z7547 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z152,Z3874,Z152,Z152⟩,⟨Z1095,Z4932,Z1095,Z1095⟩,⟨Z1978,Z6042,Z1978,Z1978⟩,⟨Z2979,(R (R Z7042 u74 74) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z348,Z4186,Z348,Z348⟩,⟨Z1328,Z5013,Z1328,Z1328⟩,⟨(R u98 Z2176 98),Z6298,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3210 u118 118),(R (R Z7216 u74 74) u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z628,Z4462,Z628,Z628⟩,⟨(R (R Z1513 u85 85) u89 89),Z5163,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2334,(R Z6636 u118 118),Z2334,Z2334⟩,⟨Z3439,Z7402,Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4763,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5431,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6848,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3656,Z7609,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z187,Z3986,Z187,Z187⟩,⟨(R (R Z1145 u85 85) u118 118),Z4948,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2021,Z6134,Z2021,Z2021⟩,⟨(R (R Z3023 u51 51) u57 57),Z7082,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z380,Z4250,Z380,Z380⟩,⟨Z1370,Z5042,Z1370,Z1370⟩,⟨Z2207,(R Z6358 u89 89),Z2207,Z2207⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7263 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z658,Z4546,Z658,Z658⟩,⟨(R u96 Z1556 96),Z5213,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R Z6726 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,Z7459,Z3465,Z3465⟩⟩,⟨⟨(R Z904 u17 17),Z4803,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5468,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R Z6890 u89 89),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩,⟨Z3699,(R (R Z7713 u89 89) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z263,Z4054,Z263,Z263⟩,⟨(R u32 Z1203 32),Z4970,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R (R Z6191 u74 74) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3077 u52 52),Z7143,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z474,Z4314,Z474,Z474⟩,⟨(R (R Z1410 u75 75) u89 89),Z5069,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2243 48),Z6420,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R (R Z7309 u75 75) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z705,Z4650,Z705,Z705⟩,⟨(R u32 Z1581 32),Z5260,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),(R Z6761 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3525,Z7499,Z3525,Z3525⟩⟩,⟨⟨Z970,Z4857,Z970,Z970⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5712,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R Z2758 u53 53),(R Z6930 u75 75),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3759,Z7800,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3855,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1024 116),Z4916,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨(R u125 (R u113 Z2936 113) 125),Z7001,(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩⟩,⟨⟨Z310,Z4138,Z310,Z310⟩,⟨(R (R Z1275 u9 9) u17 17),Z4996,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2134 u97 97),(R Z6262 u75 75),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u125 (R Z3156 u117 117) 125),(R Z7193 u74 74),(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨Z579,Z4406,Z579,Z579⟩,⟨(R u96 Z1452 96),Z5127,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2292,(R Z6582 u118 118),Z2292,Z2292⟩,⟨Z3418,(R Z7363 u75 75),Z3418,Z3418⟩⟩,⟨⟨Z764,Z4746,Z764,Z764⟩,⟨(R u32 Z1638 32),Z5323,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2453,(R Z6807 u89 89),Z2453,Z2453⟩,⟨Z3615,(R Z7559 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z156,Z3878,Z156,Z156⟩,⟨(R u21 Z1101 21),Z4936,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u119 Z2006 119),(R Z6058 u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2991,(R Z7050 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z352,Z4202,Z352,Z352⟩,⟨(R (R Z1354 u74 74) u89 89),Z5017,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2191,Z6316,Z2191,Z2191⟩,⟨(R Z3234 u61 61),(R Z7224 u74 74),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4478,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5184,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u125 Z2338 125),Z6648,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3447,Z7408,Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4769,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5435,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),Z6854,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3663,Z7616,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4002,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u21 Z1149 21),Z4952,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2030,Z6158,Z2030,Z2030⟩,⟨Z3032,(R Z7090 u118 118),Z3032,Z3032⟩⟩,⟨⟨Z386,Z4266,Z386,Z386⟩,⟨Z1375,Z5057,Z1375,Z1375⟩,⟨Z2214,Z6372,Z2214,Z2214⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7270 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z667,Z4582,Z667,Z667⟩,⟨(R u96 Z1560 96),Z5224,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),Z6734,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3501,Z7466,Z3501,Z3501⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4807,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1798,Z5476,Z1798,Z1798⟩,⟨(R u116 Z2674 116),(R (R Z6901 u74 74) u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3706,(R (R Z7725 u89 89) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4070,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1212 32),Z4974,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R Z6202 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3087 116),Z7155,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z479,Z4334,Z479,Z479⟩,⟨(R u32 Z1414 32),Z5077,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2253 48),Z6438,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3337,(R (R Z7315 u75 75) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z721,Z4682,Z721,Z721⟩,⟨(R u96 Z1601 96),Z5264,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),(R (R Z6768 u75 75) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3553,(R (R Z7517 u89 89) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R Z986 u115 115),Z4873,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5744,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u119 Z2833 119),Z6946,(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3763,Z7815,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1031 116),Z4924,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u98 Z1951 98),Z5998,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u50 Z2961 50),(R Z7011 u118 118),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z328,Z4154,Z328,Z328⟩,⟨Z1307,Z5001,Z1307,Z1307⟩,⟨(R Z2158 u34 34),(R (R Z6274 u75 75) u118 118),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3179 u61 61),(R Z7202 u74 74),(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨Z591,Z4426,Z591,Z591⟩,⟨Z1463,Z5143,Z1463,Z1463⟩,⟨Z2306,Z6596,Z2306,Z2306⟩,⟨Z3427,(R Z7374 u75 75),Z3427,Z3427⟩⟩,⟨⟨(R Z772 u75 75),Z4754,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1644 96),Z5375,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),Z6815,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3619,(R (R Z7583 u89 89) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,⟨(R u21 Z1105 21),Z4940,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u119 Z2013 119),Z6076,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2997 u114 114),(R Z7059 u75 75),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z357,Z4218,Z357,Z357⟩,⟨(R (R Z1358 u74 74) u89 89),Z5021,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2198,Z6324,Z2198,Z2198⟩,⟨(R u125 Z3249 125),(R (R Z7241 u74 74) u89 89),(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z647,Z4494,Z647,Z647⟩,⟨(R u32 Z1532 32),Z5196,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2343,Z6702,Z2343,Z2343⟩,⟨Z3454,Z7415,Z3454,Z3454⟩⟩,⟨⟨Z894,Z4778,Z894,Z894⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5439,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2484 112),(R Z6864 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3670,(R Z7697 u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4018,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 Z1162 21),Z4958,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2039 48),(R Z6175 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3047 u115 115),Z7105,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z404,Z4282,Z404,Z404⟩,⟨Z1380,Z5061,Z1380,Z1380⟩,⟨Z2229,Z6392,Z2229,Z2229⟩,⟨Z3320,(R (R Z7284 u74 74) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z671,Z4610,Z671,Z671⟩,⟨(R u32 Z1573 32),Z5236,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z6745,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3510,(R Z7481 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z941,Z4812,Z941,Z941⟩,⟨(R (R Z1814 u97 97) u115 115),Z5503,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z6906 u74 74) u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3719,Z7773,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z287,Z4090,Z287,Z287⟩,⟨(R u32 Z1221 32),Z4979,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,(R (R Z6216 u74 74) u118 118),Z2083,Z2083⟩,⟨Z3101,Z7170,Z3101,Z3101⟩⟩,⟨⟨Z519,Z4350,Z519,Z519⟩,⟨(R u32 Z1424 32),Z5093,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),(R Z6502 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3352,(R Z7323 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z736,Z4710,Z736,Z736⟩,⟨(R u96 Z1605 96),Z5272,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R Z6776 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3560,Z7532,Z3560,Z3560⟩⟩,⟨⟨Z991,Z4889,Z991,Z991⟩,⟨(R u116 Z1863 116),Z5860,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6952,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨Z3816,(R Z7846 u118 118),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u52 52),Z4908,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5954,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2866 u52 52),Z6969,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z295 u66 66),Z4110,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1238 96),Z4986,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6242 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u125 Z3138 125),(R (R Z7181 u74 74) u75 75),(R u125 Z3138 125),(R u125 Z3138 125)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4370,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5104,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R Z6525 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3392,(R Z7330 u75 75),Z3392,Z3392⟩⟩,⟨⟨Z741,Z4733,Z741,Z741⟩,⟨(R u32 Z1627 32),Z5298,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),(R Z6795 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3575,(R Z7541 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4929,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u98 Z1968 98),(R Z6035 u74 74),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2969 u57 57),(R Z7029 u118 118),(R Z2969 u57 57),(R Z2969 u57 57)⟩⟩,⟨⟨Z345,Z4174,Z345,Z345⟩,⟨Z1316,Z5009,Z1316,Z1316⟩,⟨(R u98 Z2167 98),(R Z6288 u75 75),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u125 Z3190 125),(R (R Z7210 u74 74) u118 118),(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩,⟨⟨Z618,Z4446,Z618,Z618⟩,⟨(R Z1489 u61 61),Z5157,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u125 Z2329 125),Z6618,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3434,(R (R Z7390 u75 75) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4760,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5418,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R (R Z6834 u89 89) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3649,Z7602,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z184,Z3974,Z184,Z184⟩,⟨(R Z1142 u85 85),Z4945,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2018,Z6114,Z2018,Z2018⟩,⟨Z3009,Z7074,Z3009,Z3009⟩⟩,⟨⟨Z377,Z4238,Z377,Z377⟩,⟨Z1364,Z5034,Z1364,Z1364⟩,⟨Z2204,Z6350,Z2204,Z2204⟩,⟨Z3264,(R Z7258 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z653,Z4530,Z653,Z653⟩,⟨(R u96 Z1547 96),Z5208,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),(R Z6720 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3462,(R Z7442 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u50 Z901 50),Z4800,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1770,Z5459,Z1770,Z1770⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6886,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3684,(R (R Z7707 u89 89) u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z258,Z4042,Z258,Z258⟩,⟨(R u119 Z1194 119),Z4967,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2050 48),(R Z6182 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3055,Z7138,Z3055,Z3055⟩⟩,⟨⟨Z471,Z4302,Z471,Z471⟩,⟨(R (R Z1407 u75 75) u89 89),Z5066,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2240 u75 75),(R Z6408 u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3325,(R Z7299 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z694,Z4638,Z694,Z694⟩,⟨(R u32 Z1578 32),Z5253,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R Z6755 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3521,Z7494,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4843,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5640,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2750,(R Z6914 u74 74),Z2750,Z2750⟩,⟨Z3741,(R Z7789 u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3849,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1018,Z4912,Z1018,Z1018⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z5963 u74 74),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u113 Z2927 113),(R (R Z6987 u89 89) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,Z4126,Z300,Z300⟩,⟨(R u96 Z1245 96),Z4993,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2130 u97 97),(R (R Z6252 u75 75) u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u125 (R Z3152 u117 117) 125),(R Z7188 u74 74),(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨Z568,Z4386,Z568,Z568⟩,⟨(R u96 Z1446 96),Z5116,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),Z6572,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3399,(R (R (R Z7348 u75 75) u89 89) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z747,Z4742,Z747,Z747⟩,⟨(R u32 Z1632 32),Z5306,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),(R Z6801 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3596,Z7549,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z153,Z3875,Z153,Z153⟩,⟨(R u21 Z1096 21),Z4933,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1988,Z6046,Z1988,Z1988⟩,⟨Z2984,(R Z7044 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z349,Z4190,Z349,Z349⟩,⟨Z1333,Z5014,Z1333,Z1333⟩,⟨(R u98 Z2179 98),(R Z6306 u89 89),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3211,(R Z7218 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z634,Z4466,Z634,Z634⟩,⟨Z1519,Z5176,Z1519,Z1519⟩,⟨(R u125 Z2335 125),Z6642,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3443,Z7403,Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4765,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5432,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z6849,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3658,Z7610,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3990,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4949,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u119 Z2022 119),Z6138,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7084 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z382,Z4254,Z382,Z382⟩,⟨Z1371,Z5044,Z1371,Z1371⟩,⟨Z2208,Z6365,Z2208,Z2208⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7265 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z660,Z4550,Z660,Z660⟩,⟨(R u96 Z1557 96),Z5214,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),Z6729,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,Z7461,Z3467,Z3467⟩⟩,⟨⟨Z920,Z4804,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5469,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2671 116),Z6892,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3701,(R Z7715 u89 89),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z265,Z4058,Z265,Z265⟩,⟨(R u32 Z1206 32),Z4971,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3078 u52 52),(R Z7147 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨(R Z1411 u75 75),Z5070,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2247 48),Z6422,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3331,(R Z7311 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z706,Z4666,Z706,Z706⟩,⟨(R u32 Z1582 32),Z5261,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R Z6762 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3528,(R Z7513 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z979,Z4868,Z979,Z979⟩,⟨(R u98 Z1848 98),Z5727,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u119 Z2821 119),Z6932,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3760,Z7801,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3856,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1025 116),Z4921,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1933,Z5978,Z1933,Z1933⟩,⟨Z2946,(R Z7004 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z320,Z4142,Z320,Z320⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4997,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2135 u97 97),(R Z6264 u75 75),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u125 (R Z3157 u117 117) 125),(R Z7194 u74 74),(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨Z581,Z4410,Z581,Z581⟩,⟨(R u96 Z1456 96),Z5132,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R Z6584 u118 118),Z2295,Z2295⟩,⟨Z3422,(R Z7367 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z765,Z4751,Z765,Z765⟩,⟨(R u32 Z1640 32),Z5342,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2457 48),Z6809,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3616,Z7564,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z157,Z3879,Z157,Z157⟩,⟨(R u21 Z1102 21),Z4937,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2007,Z6066,Z2007,Z2007⟩,⟨(R Z2993 u114 114),(R Z7051 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z353,Z4206,Z353,Z353⟩,⟨(R Z1355 u89 89),Z5018,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2192,Z6318,Z2192,Z2192⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7225 u74 74),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4482,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5185,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2339,(R Z6680 u118 118),Z2339,Z2339⟩,⟨Z3449,Z7409,Z3449,Z3449⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4773,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1658 96),Z5436,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),Z6856,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3665,(R Z7624 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4006,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u21 Z1151 21),Z4953,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2032 48),Z6162,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,Z7092,Z3035,Z3035⟩⟩,⟨⟨Z389,Z4270,Z389,Z389⟩,⟨Z1376,Z5058,Z1376,Z1376⟩,⟨Z2217,Z6374,Z2217,Z2217⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7273 u74 74) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z668,Z4586,Z668,Z668⟩,⟨(R u96 Z1561 96),Z5225,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R Z6737 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3503,(R Z7469 u118 118),Z3503,Z3503⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4808,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1800,Z5483,Z1800,Z1800⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6902 u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3707,(R Z7730 u89 89),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z276,Z4074,Z276,Z276⟩,⟨(R u32 Z1215 32),Z4976,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R Z6204 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z3092 116),Z7156,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z483 u9 9),Z4338,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1418 32),Z5078,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2254 48),Z6442,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3339,(R Z7317 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R Z723 u74 74),Z4686,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z5265,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),(R Z6770 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3555,(R Z7519 u89 89),Z3555,Z3555⟩⟩,⟨⟨(R Z988 u115 115),Z4875,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5745,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6948 u89 89),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z3764,(R Z7824 u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1035 116),Z4925,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1954,Z6002,Z1954,Z1954⟩,⟨Z2962,Z7014,Z2962,Z2962⟩⟩,⟨⟨Z333,Z4158,Z333,Z333⟩,⟨Z1309,Z5002,Z1309,Z1309⟩,⟨Z2159,(R Z6282 u75 75),Z2159,Z2159⟩,⟨(R Z3180 u61 61),(R (R Z7204 u74 74) u89 89),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4430,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1466,Z5144,Z1466,Z1466⟩,⟨Z2313,Z6602,Z2313,Z2313⟩,⟨Z3428,(R Z7375 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R Z773 u75 75),Z4755,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1645 96),Z5376,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2463 48),Z6816,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3620,(R Z7585 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨Z2014,Z6094,Z2014,Z2014⟩,⟨(R Z2998 u114 114),(R Z7061 u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z359,Z4222,Z359,Z359⟩,⟨(R Z1359 u74 74),Z5029,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2199,(R Z6330 u118 118),Z2199,Z2199⟩,⟨(R u125 Z3250 125),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z648,Z4498,Z648,Z648⟩,⟨(R u32 Z1533 32),Z5197,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2348,(R Z6714 u74 74),Z2348,Z2348⟩,⟨Z3455,Z7421,Z3455,Z3455⟩⟩,⟨⟨(R u50 Z896 50),Z4779,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5440,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2485 112),Z6866,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3675,(R Z7698 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4026,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u119 Z1181 119),Z4959,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2041 48),(R Z6176 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3049 u115 115),(R Z7119 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z405,Z4286,Z405,Z405⟩,⟨Z1383,Z5062,Z1383,Z1383⟩,⟨Z2236,Z6393,Z2236,Z2236⟩,⟨Z3321,(R (R Z7285 u74 74) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z676,Z4614,Z676,Z676⟩,⟨(R u32 Z1574 32),Z5239,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),(R (R Z6748 u74 74) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3512,Z7486,Z3512,Z3512⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4817,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5537,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6908 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3724,(R Z7777 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z288,Z4094,Z288,Z288⟩,⟨(R u96 Z1229 96),Z4981,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,(R Z6226 u74 74),Z2084,Z2084⟩,⟨(R u125 Z3132 125),(R (R Z7174 u74 74) u75 75),(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨Z522,Z4354,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5094,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),(R Z6506 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3372,(R Z7324 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z737,Z4714,Z737,Z737⟩,⟨(R u96 Z1606 96),Z5277,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R Z6777 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3561,(R Z7534 u118 118),Z3561,Z3561⟩⟩,⟨⟨Z992,Z4904,Z992,Z992⟩,⟨Z1871,Z5879,Z1871,Z1871⟩,⟨Z2840,(R Z6954 u118 118),Z2840,Z2840⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31558 ok31558)
