import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32229 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 3490133) (lf 8560181047596826542106) (lf 1122313)) (node (lf 25841409253391) (lf 9371927859933582409756) (lf 25841409253391) (lf 25841409253391)) (node (lf 6375989263) (lf 882794046778015752) (lf 6375989263) (lf 6375989263)) (node (lf 138554573168812) (lf 135249057988616) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 6493974569610265067656) (lf 3539325) (lf 1044943972181000234) (lf 6493974569610265067656)) (node (lf 3825639465) (lf 9372080983420424912926) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 141297176625172) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086116386258998) (lf 129751768203276) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 120409073901723) (lf 9372026932528314974224) (lf 8560199086184591867974) (lf 120409073901723)) (node (lf 17114325175) (lf 9297978763947629002798) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 1044926383820439590) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186634616894) (lf 7748515294555805351950) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 161631833538599) (lf 6346391615862070296604) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595147973) (lf 9372026955618059157562) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105567) (lf 1157554862176436328) (lf 2105567) (lf 2105567)) (node (lf 3162407) (lf 891802890870751254) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1269901) (lf 3195235) (lf 1062939679261016100) (lf 1269901)) (node (lf 3288702993) (lf 7379481342685233922078) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 141296639590412) (lf 5436416017) (lf 5436416017)) (node (lf 7584194641) (lf 639588114377064460) (lf 7584194641) (lf 7584194641))) (node (node (lf 5704687637) (lf 9297843639466133225488) (lf 1126029657402867754) (lf 5704687637)) (node (lf 33539064422427) (lf 9371783751342576058408) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038939215151126) (lf 17247322134) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 81373390077966) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230805) (lf 7600770210677578252312) (lf 9076897078030818508882) (lf 121506572230805)) (node (lf 1548473) (lf 8043708253324154880046) (lf 1548473) (lf 1548473)) (node (lf 6241869853) (lf 127554154201130) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 9224317870850037137422) (lf 2105585) (lf 2105585))) (node (node (lf 97318121824421) (lf 7895963154052764991516) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246156383649867) (lf 9372062992111659581512) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1908903) (lf 7453115184498247565320) (lf 1908903) (lf 1908903)) (node (lf 3391789) (lf 13153894422) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11611119757) (lf 3285391) (lf 891803990382428198) (lf 11611119757)) (node (lf 11363464596172608667668) (lf 9297996769550045495326) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7718215763) (lf 1157559254048997388) (lf 7718215763) (lf 7718215763)) (node (lf 66528306159669) (lf 1044912086343401484) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 47830836387863) (lf 8043492064049366286352) (lf 135253218738246) (lf 47830836387863)) (node (lf 4094074909) (lf 9298239969427482083368) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 1157516374034399258) (lf 8120901719) (lf 8120901719)) (node (lf 69827243696187) (lf 8559982882616152113166) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 86441664369572614550798350) (lf 9297942723055982067736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178126521466949) (lf 8043618184630142189620) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353181) (lf 16375881844) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 7305604288900155785236) (lf 3293453) (lf 3293453))) (node (node (lf 32438747504683) (lf 7600878299267658596380) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114897932) (lf 9372081009808703979598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016073) (lf 1062924286098063368) (lf 16712016073) (lf 16712016073)) (node (lf 3440961) (lf 1126015363751493654) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10671497359) (lf 3424633) (lf 8560235097389424853030) (lf 10671497359)) (node (lf 65424767508519) (lf 9371873817837565493278) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762089264516544363790356) (lf 17248141326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138555110105268) (lf 747674506776330252) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1269787) (lf 7822320286348798918672) (lf 137454523727976) (lf 1269787)) (node (lf 1564735) (lf 9371783753541599313964) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1157560354500165658) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 891790796242894862) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1351717) (lf 7822347312344609701912) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 9298113876334496874550) (lf 14430101703) (lf 14430101703)) (node (lf 14967038111) (lf 1157554859894734918) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 127553281785876) (lf 3522841) (lf 3522841))) (node (node (lf 130304007577765) (lf 8043699236229295472668) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 88520082333708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8255266859) (lf 8560036922513145774088) (lf 8255266859) (lf 8255266859)) (node (lf 3424585) (lf 1062934181702877210) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 40134926082057) (lf 3539287) (lf 8560235090792355086362) (lf 40134926082057)) (node (lf 3154436111) (lf 9372080982320913285148) (lf 3154436111) (lf 3154436111)) (node (lf 8191291231262545068174) (lf 909815644542287880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523751531) (lf 7453376393276635529224) (lf 8523751531) (lf 8523751531))) (node (node (lf 7674638256168252833928) (lf 3441023) (lf 1126008766681628714) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 7527055300772736909352) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406036) (lf 17248190484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130775) (lf 7305793435686459179020) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 6420169582758764707864) (lf 9224317901636362715206) (lf 15944730714125)) (node (lf 516153) (lf 8043618181331607306286) (lf 516153) (lf 516153)) (node (lf 138003676356763) (lf 1107976778603741222) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153061709118619870) (lf 8560181040999756775438) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12282355879) (lf 7526983236581629083676) (lf 12282355879) (lf 12282355879)) (node (lf 114912455598217) (lf 9298077857433082495048) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105565) (lf 1157559260491448428) (lf 2105565) (lf 2105565)) (node (lf 3309863) (lf 11140382742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1663131) (lf 3342691) (lf 115459727441956) (lf 1663131)) (node (lf 7583703057) (lf 8855220868584682405918) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 1157515273583230988) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011597586640) (lf 7453124193896525578252) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 46732801187861) (lf 7379400270195359711248) (lf 111063828348996) (lf 46732801187861)) (node (lf 11585104751533025091610) (lf 9371846801737359360040) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122609976631495) (lf 107762944606230) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554777) (lf 78068144324622) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8117414157133615890572) (lf 8855148807692109463576) (lf 9224480056511715786868) (lf 8117414157133615890572)) (node (lf 1515697) (lf 9371873826633658515502) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 141304022384682) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 747678904554274836) (lf 3318163) (lf 3318163))) (node (node (lf 128104447402121) (lf 6420241642551826022428) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214411) (lf 9371900864724097204300) (lf 13893214411) (lf 13893214411)) (node (lf 135255501095078) (lf 639585916695986184) (lf 135255501095078) (lf 135255501095078)) (node (lf 3424565) (lf 15570108438) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112710479126669) (lf 3441009) (lf 107763280150566) (lf 112710479126669)) (node (lf 101716973625493) (lf 7896107270340352737310) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718264915) (lf 141296773808142) (lf 7718264915) (lf 7718264915)) (node (lf 68727597867061) (lf 84671790792716) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 9371720687753653223440) (lf 129755928952906) (lf 5838921751)) (node (lf 8389107741) (lf 6862972516317008347180) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 882794047985975322) (lf 5973385241) (lf 5973385241)) (node (lf 114248139091603013227069498) (lf 6125057700878335901710) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 999903581619609754) (lf 8855256894083166552088) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14228717765) (lf 9372062981116543303732) (lf 14228717765) (lf 14228717765)) (node (lf 6376054863) (lf 891820489163980868) (lf 6376054863) (lf 6376054863)) (node (lf 3293455) (lf 7305649324896429572116) (lf 3293455) (lf 3293455))) (node (node (lf 1417261) (lf 9297978754052024352796) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 9372026969911710318676) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803241) (lf 7231817306008113594376) (lf 136905372803241) (lf 136905372803241)) (node (lf 3547567) (lf 7748371185964799000602) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11745353871) (lf 3187075) (lf 14093533226) (lf 11745353871)) (node (lf 135802102669479) (lf 9298113863140357341214) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 909815644944941070) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982617780) (lf 9395585036) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 3959660571) (lf 9298059812248247402512) (lf 135256305746036) (lf 3959660571)) (node (lf 8523341883) (lf 8855355984270085161004) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978123) (lf 1044925280483049505) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792886373586534460) (lf 1107963581577904142) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 160532187643941) (lf 7896161310237346398232) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166964805) (lf 9372026953419035902006) (lf 48933166964805) (lf 48933166964805)) (node (lf 778333) (lf 1157562556476244038) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 137448886583316) (lf 3473693) (lf 3473693))) (node (node (lf 130303739076749) (lf 8855364982673246896156) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1157502079175065608) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 891787497708011528) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 107762474844186) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 110512261177481) (lf 3375457) (lf 91270471270436) (lf 110512261177481)) (node (lf 96768768655502) (lf 8043537107742221467678) (lf 96768768655502) (lf 96768768655502)) (node (lf 999912930287337614) (lf 1157554855733985288) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7583948847) (lf 8560199052099731406856) (lf 7583948847) (lf 7583948847))) (node (node (lf 221207) (lf 5829855753602429288464) (lf 1098989367538040874) (lf 221207)) (node (lf 16711622839) (lf 9297942731852075089960) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587159) (lf 1157552657516003348) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050661371592886) (lf 8707754992490189996044) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 51129237069837) (lf 7822122132363240767512) (lf 9076743951245441122378) (lf 51129237069837)) (node (lf 1056825) (lf 7600959373956556062766) (lf 1056825) (lf 1056825)) (node (lf 138003407790235) (lf 2105386) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 8707773007988211138574) (lf 2105473) (lf 2105473))) (node (node (lf 31338833174565) (lf 8043492070646436053020) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 9298086864632337252424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1777825) (lf 1157562559563251828) (lf 1777825) (lf 1777825)) (node (lf 3457321) (lf 1044926379994693654) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42333143965709) (lf 3309929) (lf 137449960325156) (lf 42333143965709)) (node (lf 11879686313) (lf 9371756724247253647390) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 9395511308) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 9224011624975863758860) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117110136348821) (lf 8855139796094808195088) (lf 134153572876356) (lf 117110136348821)) (node (lf 137451705696443) (lf 9298086847040151207976) (lf 137451705696443) (lf 137451705696443)) (node (lf 999917878962176198) (lf 141302814277654) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302006923448) (lf 909805195020648462) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52228882915351) (lf 7895963151853741735960) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 9371900848231422787630) (lf 2105521) (lf 2105521)) (node (lf 14832853197) (lf 13557047370) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 909808493555531796) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160357) (lf 7600842270470639566876) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 7896161339924160348238) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 7453124191697502322696) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 16778215446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171471) (lf 3539313) (lf 127554489745446) (lf 1171471)) (node (lf 134702322458773) (lf 8043699237328807100446) (lf 134702322458773) (lf 134702322458773)) (node (lf 14363033811) (lf 1157515273717448718) (lf 14363033811) (lf 14363033811)) (node (lf 13724936103172250681396) (lf 9076491715581447454732) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 84628054252200188107210772) (lf 7822203192758487072784) (lf 127557442535506) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 8855220876281263800364) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 1157536165243994138) (lf 14564384981) (lf 14564384981)) (node (lf 139654890217690) (lf 7231871352502177021966) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 270367) (lf 7527172385566955733016) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 9371846809433940754486) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 1157554859760517188) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 9932455956) (lf 3457297) (lf 3457297))) (node (node (lf 24741897609229) (lf 9371783744745506291740) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 9372062999808240975958) (lf 130306155323589) (lf 130306155323589)) (node (lf 893035) (lf 7305649318299359805448) (lf 893035) (lf 893035)) (node (lf 3293509) (lf 7748380193164053757978) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1187857) (lf 3309947) (lf 16509747242) (lf 1187857)) (node (lf 135252682408119) (lf 9298122870339612098590) (lf 135252682408119) (lf 135252682408119)) (node (lf 121510330785941) (lf 1157554856136638478) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827109511223) (lf 945832893065019404) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6107160603) (lf 9150512881256066826256) (lf 8560181070686570725444) (lf 6107160603)) (node (lf 4228243487) (lf 9298140892434703007788) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 91270269976614) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131196) (lf 111060204470286) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11544101029) (lf 8855401009271242670104) (lf 11544101029) (lf 11544101029)) (node (lf 48933166948361) (lf 8043699252721969889338) (lf 48933166948361) (lf 48933166948361)) (node (lf 729169) (lf 1157554860163170378) (lf 729169) (lf 729169)) (node (lf 3440927) (lf 84665214124054) (lf 3440927) (lf 3440927))) (node (node (lf 1062946280693858444) (lf 8043735265026314502172) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523106831) (lf 88519813021704) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314407980) (lf 1107960283043020808) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342667) (lf 127553684439066) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 109962438246537) (lf 3490145) (lf 11006197796) (lf 109962438246537)) (node (lf 1450033) (lf 7527046288075924013086) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 1125988426656464904) (lf 5436465169) (lf 5436465169)) (node (lf 1648379043382935598) (lf 8707809033486695284744) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 1946361877) (lf 7600743184681767469072) (lf 1098993765584617514) (lf 1946361877)) (node (lf 12416524441) (lf 7896026211044618059816) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 90170758299670) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 8707809035685718540300) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663781805736280076) (lf 9371648634557661675544) (lf 9003056058540317540434) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 7600977388355065577518) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029609626) (lf 141300532297770) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 8560235084195285319694) (lf 1056881) (lf 1056881))) (node (node (lf 57727112224777) (lf 6715371533333206204444) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 8855401035659521736776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 942187) (lf 6051162634893771505672) (lf 942187) (lf 942187)) (node (lf 3195179) (lf 127550328487958) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1207006484530069517) (lf 3309933) (lf 8707755005684329529380) (lf 1207006484530069517)) (node (lf 16174686353) (lf 8043600158137004769310) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1157536164304470028) (lf 1728595) (lf 1728595)) (node (lf 8255365235) (lf 747674506507763724) (lf 8255365235) (lf 8255365235))) (node (node (lf 116560313417877) (lf 6346391609265000529936) (lf 115462009143366) (lf 116560313417877)) (node (lf 4094124077) (lf 9371900844932887904296) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568553951430) (lf 135250735710230) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827377979451) (lf 1107963581577740302) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696838159) (lf 7600842268271616311320) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 9298239972726016966702) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 15570108449) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 6125012668180596998164) (lf 3211529) (lf 3211529))) (node (node (lf 8560081976655523119240) (lf 8855220867485170778140) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59929625469003) (lf 9371927887421373104206) (lf 59929625469003) (lf 59929625469003)) (node (lf 1621357445551554600) (lf 693629111150755848) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506491) (lf 1044943972181000214) (lf 3506491) (lf 3506491)))) (node (node (node (lf 43433863667727) (lf 3211639) (lf 137450094542886) (lf 43433863667727)) (node (lf 1098979476296204436) (lf 8043708244528061857822) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327135158341) (lf 141296773971982) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 7305649320498383061004) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 828750302635262088) (lf 9371765723749927010320) (lf 137453047332946) (lf 828750302635262088)) (node (lf 12684992669) (lf 7527109346167288709164) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 1157554856941944858) (lf 14564368585) (lf 14564368585)) (node (lf 138555311210682) (lf 8560036925811680657422) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1319071) (lf 8855337958876459368472) (lf 1319071) (lf 1319071)) (node (lf 179226167328839) (lf 9298086854736732602422) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587355) (lf 909835987185123398) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 107762072190996) (lf 3408153) (lf 3408153))) (node (node (lf 59926403915789) (lf 8855337961075482624028) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 9372081016405773746266) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007723) (lf 91268592222216) (lf 1007723) (lf 1007723)) (node (lf 3227975) (lf 10335109146) (lf 3227975) (lf 3227975)))) (node (node (node (lf 82209907429036952849072136) (lf 3416479) (lf 1098986069003108394) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 9298140884738121613342) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771141) (lf 1157560353694859278) (lf 134704738771141) (lf 134704738771141)) (node (lf 65428660084791) (lf 108861046964236) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14698127515) (lf 8855391997673941401616) (lf 9224434994127162933316) (lf 14698127515)) (node (lf 12819325103) (lf 7600869301964008489006) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961242) (lf 882796797234806822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 134149948997646) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 9298239960631389061144) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 8855419042361449857082) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106390194915959185433296928) (lf 1157562556744679498) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 1044919782924828694) (lf 3195173) (lf 3195173))) (node (node (lf 1433647) (lf 9298122869240100470812) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 747686057956655112) (lf 6375989323) (lf 6375989323)) (node (lf 139104396091565) (lf 115457848393736) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293523) (lf 137449289236506) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 22541666230281) (lf 3539285) (lf 9002902905366661087258) (lf 22541666230281)) (node (lf 3154468903) (lf 9298239962830412316700) (lf 3154468903) (lf 3154468903)) (node (lf 114912858300615) (lf 1157532865501102088) (lf 114912858300615) (lf 114912858300615)) (node (lf 131957301805228) (lf 137448081276936) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 1062958370958917674) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 7822194198753371848744) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 9932382228) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114800375) (lf 134149814779916) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698373275) (lf 9372062961325334003728) (lf 9002920943954426413126) (lf 14698373275)) (node (lf 17114325167) (lf 9371765740242601426990) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356819) (lf 1157552658723962918) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889951) (lf 8560172033800502018062) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 100617059377319) (lf 6420178592157042720796) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 9372062984415078187066) (lf 110514274869385) (lf 110514274869385)) (node (lf 1826977) (lf 1099005863232700520) (lf 1826977) (lf 1826977)) (node (lf 3211559) (lf 945846087204503574) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1663117) (lf 3228003) (lf 107763145932836) (lf 1663117)) (node (lf 7583703085) (lf 7600842271570151194654) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 1157509776025010188) (lf 7583965201) (lf 7583965201)) (node (lf 7584194609) (lf 639588115719241740) (lf 7584194609) (lf 7584194609))) (node (node (lf 29139004497941) (lf 5829873768000938803216) (lf 1108019656671526954) (lf 29139004497941)) (node (lf 34638576050203) (lf 7527172394363048755240) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215052822) (lf 270358) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 7231790287708884205582) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117288054694580748428) (lf 7822131139562495524888) (lf 9224471030620763357266) (lf 8117288054694580748428)) (node (lf 1548465) (lf 8855364992568851546158) (lf 1548465) (lf 1548465)) (node (lf 6241820749) (lf 141302814277674) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 9224416950041839468558) (lf 3187075) (lf 3187075))) (node (node (lf 101716168335525) (lf 8043537106642709839900) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486246157188956235) (lf 9372081006510169096264) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2023623) (lf 7748263089678137262088) (lf 2023623) (lf 2023623)) (node (lf 3506477) (lf 13288128534) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13758603405) (lf 3309935) (lf 1044926379994726438) (lf 13758603405)) (node (lf 11363716799950966136868) (lf 9371783745845017919518) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 63228026216531) (lf 1157562552583929868) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329415253) (lf 1062926485121318924) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832447000599) (lf 9371657637358869921808) (lf 137452242026566) (lf 47832447000599)) (node (lf 8389107765) (lf 9372026945722454507560) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 88521021145114) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 9002704740385986658318) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550765582) (lf 7379517368183718068248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 7822338320538517733428) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 17248977012) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 8559982885914686996500) (lf 3326221) (lf 3326221))) (node (node (lf 1342130966160048171) (lf 7822239228152575868956) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 114912724082885) (lf 8855401042256591503444) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016041) (lf 1125974681820774408) (lf 16712016041) (lf 16712016041)) (node (lf 3473729) (lf 90170288537626) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11745239183) (lf 3449251) (lf 13153894442) (lf 11745239183)) (node (lf 65425170161703) (lf 7896161313535881281566) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632852) (lf 1157532865903755278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982617780) (lf 91268860657676) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 2080612379) (lf 7896107262643771342864) (lf 134156257230956) (lf 2080612379)) (node (lf 4228341815) (lf 7527172396562072010796) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 1157562553523453978) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419804) (lf 909805195020812302) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29140078370853) (lf 7896134288639582126104) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570236615) (lf 9371900852629469298742) (lf 117661570236615) (lf 117661570236615)) (node (lf 17114587343) (lf 1098987171535028294) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 129752305074196) (lf 3375389) (lf 3375389))) (node (node (lf 130304007577741) (lf 9371864809538799108124) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 141302814277665) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7181262891) (lf 9076545756577952743432) (lf 7181262891) (lf 7181262891)) (node (lf 3457353) (lf 1098962979258712090) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1188989886728896521) (lf 3473755) (lf 9224317877447106904090) (lf 1188989886728896521)) (node (lf 4228243471) (lf 6715371534432717832222) (lf 4228243471) (lf 4228243471)) (node (lf 936862535504150670) (lf 1157540562082611208) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584178223) (lf 8560181037701221892104) (lf 7584178223) (lf 7584178223))) (node (node (lf 188437) (lf 3506559) (lf 945866977925742634) (lf 188437)) (node (lf 8120639513) (lf 7600842277067709333544) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834291348) (lf 1157532866306408468) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775308983) (lf 7453376395475658784780) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537051025429) (lf 6715317487938654404632) (lf 9224434995226674561094) (lf 33537051025429)) (node (lf 499745) (lf 8855274920576303972398) (lf 499745) (lf 499745)) (node (lf 138003407855819) (lf 1157562554328760358) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 9076689875064563744782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100067236446375) (lf 7600770212876601507868) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107668906181) (lf 9371864833728054919240) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810593) (lf 1157560360003092588) (lf 1810593) (lf 1810593)) (node (lf 3326247) (lf 882796790993436694) (lf 3326247) (lf 3326247)))) (node (node (node (lf 111061010333836) (lf 3178857) (lf 127554355527716) (lf 111061010333836)) (node (lf 11879702701) (lf 9297942726354516951070) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1157516373094875148) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011597586608) (lf 7748272099076415275020) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 99516339658901) (lf 7600761199080276983824) (lf 115461874925636) (lf 99516339658901)) (node (lf 138001394393243) (lf 9371864816135868874792) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068499) (lf 108856349040662) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238745) (lf 9529638926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1302559) (lf 9297870665461944008728) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 7896161322331974303790) (lf 1515681) (lf 1515681)) (node (lf 6241755165) (lf 13154656324) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 81366679207956) (lf 3350935) (lf 3350935))) (node (node (lf 97318121808009) (lf 7527046286976412385308) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698520779) (lf 9372026965513663807564) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 78074452492296) (lf 1908841) (lf 1908841)) (node (lf 3506485) (lf 15838576662) (lf 3506485) (lf 3506485)))) (node (node (node (lf 112711552868493) (lf 3457393) (lf 108862791794726) (lf 112711552868493)) (node (lf 134702591025317) (lf 8043681222930297585694) (lf 134702591025317) (lf 134702591025317)) (node (lf 12470512453668972429395) (lf 725164211931660302) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528305913909) (lf 7305604284502109274124) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447049751) (lf 6862972500923845558288) (lf 134153975529546) (lf 47832447049751)) (node (lf 12685107381) (lf 7527055302971760164908) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1157532866709061658) (lf 8120901705) (lf 8120901705)) (node (lf 114248065300118170422165562) (lf 90169483231246) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 8191210140627843104910) (lf 9297978751853001097240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14228750533) (lf 9372080995515052818484) (lf 14228750533) (lf 14228750533)) (node (lf 8523604055) (lf 1157533969039278148) (lf 8523604055) (lf 8523604055)) (node (lf 3326223) (lf 747678904822841364) (lf 3326223) (lf 3326223))) (node (node (lf 26941055131685) (lf 9371765730346996776988) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 9372081013107238862932) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 7305604282303086018568) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178821) (lf 747682203357724698) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13892837519) (lf 3219847) (lf 15570108458) (lf 13892837519)) (node (lf 135802505322663) (lf 9371900839435329765406) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530389) (lf 1157536164438687758) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 882782497342308364) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 9371864802941729341456) (lf 137455329034356) (lf 6107144219)) (node (lf 4228309039) (lf 9371864818334892130348) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905995) (lf 1157552658589745188) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067245805) (lf 1125977980355821582) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 160532187676709) (lf 8855392002071987912728) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259987013) (lf 9372062982216054931510) (lf 57729259987013) (lf 57729259987013)) (node (lf 778329) (lf 1157540566511796298) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 7748542319452104507412) (lf 3490077) (lf 3490077))) (node (node (lf 130304812884109) (lf 9298086840443081441308) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 725157614459142152) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 909801896485928968) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195211) (lf 108861986488346) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 110512261243017) (lf 3408225) (lf 7231871364596804927524) (lf 110512261243017)) (node (lf 104465417232526) (lf 9297915704756752678942) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 1098966828892192776) (lf 1712209) (lf 1712209)) (node (lf 8523472943) (lf 8707773004689676255240) (lf 8523472943) (lf 8523472943))) (node (node (lf 679959) (lf 6420151563962208682000) (lf 1107996566926999594) (lf 679959)) (node (lf 12416622761) (lf 9371729708147047514152) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907539) (lf 1157554856539291668) (lf 65427317907539) (lf 65427317907539)) (node (lf 2039929) (lf 9224263826554996965388) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 7895909108658213191704) (lf 9224317903835385970762) (lf 51129237020685)) (node (lf 1056817) (lf 7822320302841473335342) (lf 1056817) (lf 1056817)) (node (lf 9224371956933029675210) (lf 141300398063658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 9002920913168100835342) (lf 1056895) (lf 1056895))) (node (node (lf 22542605918217) (lf 8855148809891132719132) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 7896161336625625464904) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105553) (lf 1126035157578367094) (lf 2105553) (lf 2105553)) (node (lf 3506473) (lf 1107976775717404694) (lf 3506473) (lf 3506473)))) (node (node (node (lf 42334217707533) (lf 3342697) (lf 8560172045895129923620) (lf 42334217707533)) (node (lf 11879686289) (lf 7379517371482252951582) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 10805673996) (lf 14027399313) (lf 14027399313)) (node (lf 7986913395) (lf 5682263784414951669772) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966516727957) (lf 9297861653864642740240) (lf 135253084520516) (lf 98966516727957)) (node (lf 1126004373065261210) (lf 9371873823335123632168) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108007568621101266) (lf 141303082745878) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854496202495295672) (lf 945833992576483342) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636696870927) (lf 9297915701458217795608) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 9298122879135705120814) (lf 2105505) (lf 2105505)) (node (lf 16980353243) (lf 14093533217) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 945837291111366676) (lf 3514795) (lf 3514795))) (node (node (lf 128104447385737) (lf 7822203199355556839452) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162635) (lf 8855392031758801862734) (lf 59928820162635) (lf 59928820162635)) (node (lf 66527500509225) (lf 8559928836122088685576) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 945863679390810134) (lf 3391803) (lf 3391803)))) (node (node (node (lf 25840603766799) (lf 3178869) (lf 129753513033766) (lf 25840603766799)) (node (lf 846777897163456660) (lf 9371864810638310735902) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14631469267) (lf 747686058359308302) (lf 14631469267) (lf 14631469267)) (node (lf 13724918087124272185396) (lf 9224065668171392303116) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 84628054252200188107210760) (lf 8855220860888101011472) (lf 129756465823826) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 9297942734051098345516) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 1157540563290570778) (lf 14564384969) (lf 14564384969)) (node (lf 139654890217658) (lf 7305658328797149446158) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 270365) (lf 7600959361861928157208) (lf 270365) (lf 270365)) (node (lf 1468220762757857351) (lf 9371864823832450269238) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 1157559257807093828) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 1062930883167993876) (lf 3490065) (lf 3490065))) (node (node (lf 59926403964965) (lf 7600959364060951412764) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 9372081014206750490710) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255283307) (lf 7748371176069194350600) (lf 8255283307) (lf 8255283307)) (node (lf 3342661) (lf 8560036932408750424090) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9346855575561) (lf 3342715) (lf 16778215466) (lf 9346855575561)) (node (lf 135252279746726) (lf 9371909846634584522782) (lf 135252279746726) (lf 135252279746726)) (node (lf 134704470319301) (lf 1098966829294845966) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 1107962482066276364) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738740763) (lf 9298086833846011674640) (lf 9076843027138708570180) (lf 50031738740763)) (node (lf 8523341871) (lf 9372026947921477763116) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 141298384584742) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345000124) (lf 115458251046926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12080971941) (lf 9298122867041077215256) (lf 12080971941) (lf 12080971941)) (node (lf 57729259970569) (lf 8043708259921224646714) (lf 57729259970569) (lf 57729259970569)) (node (lf 729121) (lf 1157559258209747018) (lf 729121) (lf 729121)) (node (lf 3490079) (lf 10334978070) (lf 3490079) (lf 3490079))) (node (node (lf 1062952877965025420) (lf 8855392004271011168284) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232104534087) (lf 141296371154952) (lf 52232104534087) (lf 52232104534087)) (node (lf 13429734148749316948012) (lf 107761266884616) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391821) (lf 129752707727386) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 109962438312073) (lf 3514795) (lf 891802890870800420) (lf 109962438312073)) (node (lf 3288719401) (lf 8043555122140730982430) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 1157503178955145228) (lf 7583965261) (lf 7583965261)) (node (lf 1648386739964330030) (lf 9002956938666584981512) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 5704458261) (lf 7822104113566684741648) (lf 1108000964973576234) (lf 5704458261)) (node (lf 16711622825) (lf 9297978760649094119464) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 141298250317846) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306077785) (lf 8707908114877520871436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736230924) (lf 6198817661073102192664) (lf 9224416987425234813010) (lf 85837127663781805736230924)) (node (lf 1564849) (lf 8855355985369596788782) (lf 1564849) (lf 1564849)) (node (lf 6241869909) (lf 111061479538730) (lf 6241869909) (lf 6241869909)) (node (lf 2105599) (lf 8707809036785230168078) (lf 2105599) (lf 2105599))) (node (node (lf 57728185999369) (lf 7379454319987958022172) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 9298122893429356281928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 23757471850) (lf 6124949611188743929864) (lf 23757471850) (lf 23757471850)) (node (lf 3244331) (lf 129749620178966) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1207006484530167821) (lf 3342701) (lf 8707809048879858073636) (lf 1207006484530167821)) (node (lf 1482805) (lf 9297978755151535980574) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 1157540562351046668) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896979) (lf 76968632696844) (lf 7986896979) (lf 7986896979))) (node (node (lf 954862087519273109) (lf 7379409277394614468624) (lf 127556637229126) (lf 954862087519273109)) (node (lf 4094124061) (lf 8855401018067335692328) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 141303753916438) (lf 1777753) (lf 1777753)) (node (lf 68727732068411) (lf 84671925010446) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 52228882882575) (lf 7822203197156533583896) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463857270853) (lf 9372026949020989390894) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832803997) (lf 15570575464) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 693635709294297108) (lf 3293449) (lf 3293449))) (node (node (lf 8560118005452542083208) (lf 9297942725255005323292) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710733) (lf 9298239990318203011150) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361843598065704) (lf 9126985736) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3350935) (lf 945866977925742614) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1216014782356914191) (lf 3252619) (lf 7748515307749944885286) (lf 1216014782356914191)) (node (lf 1098981675319459988) (lf 8855364983772758523934) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327672045637) (lf 9529729038) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641074869) (lf 7453223273088327909388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972878685320454292) (lf 8043618164838932889616) (lf 129757942218856) (lf 972878685320454292)) (node (lf 16980091053) (lf 7600896322462261133356) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 1098966830100152346) (lf 16711885013) (lf 16711885013)) (node (lf 139654822838458) (lf 9076545759876487626766) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1319069) (lf 9298059816646293913624) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 9371873831031705026614) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 1157536168196784198) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 108861583835156) (lf 3424537) (lf 3424537))) (node (node (lf 90671650296583557193433100) (lf 9298059818845317169180) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 9372063014101892137072) (lf 130305886822541) (lf 130305886822541)) (node (lf 876619) (lf 7231871349203642138632) (lf 876619) (lf 876619)) (node (lf 3293511) (lf 882790193923702810) (lf 3293511) (lf 3293511)))) (node (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 1126007667169984554) (lf 82209907429036952849055752)) (node (lf 3825655849) (lf 9371927861033094037534) (lf 3825655849) (lf 3825655849)) (node (lf 119311307415701) (lf 1157562552718147598) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975031351) (lf 111060070252556) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073885339) (lf 9298113855443775946768) (lf 9076897070334237114436) (lf 120409073885339)) (node (lf 12819325087) (lf 7600878309163263246382) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 891803996489564198) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523833463) (lf 135249460641806) (lf 8523833463) (lf 8523833463))) (node (node (lf 1324087980348211239) (lf 9372026936926361485336) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485861384) (lf 9150566947541339553850) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827037) (lf 1157552661676752978) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 1125984577425457174) (lf 3227941) (lf 3227941))) (node (node (lf 3288719403) (lf 8855419025868775440412) (lf 3288719403) (lf 3288719403)) (node (lf 52232104534031) (lf 88519813185544) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057627309) (lf 127552476479496) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391829) (lf 7305793443383040573466) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 40133852274697) (lf 3359063) (lf 9224263834251578359834) (lf 40133852274697)) (node (lf 4228243499) (lf 9372026939125384740892) (lf 4228243499) (lf 4228243499)) (node (lf 122609439695047) (lf 891801246032773128) (lf 122609439695047) (lf 122609439695047)) (node (lf 138554371571884) (lf 7305793433487435923464) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 1098987168514752554) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 6715398561528040243240) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 10805739540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 135249326424076) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983952629915) (lf 9372080975723843518480) (lf 9076707920249398837318) (lf 981886983952629915)) (node (lf 17114325151) (lf 7527109347266800336942) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066907) (lf 1098969579348983846) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889919) (lf 8707745986390446866446) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11745435815) (lf 6715326497336932417564) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147913) (lf 9372080998813587701818) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810649) (lf 1157559260223012968) (lf 1810649) (lf 1810649)) (node (lf 3227943) (lf 1044925280483049494) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1269903) (lf 3260771) (lf 108862657576996) (lf 1269903)) (node (lf 3288670225) (lf 7822203200455068467230) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 738667307118895116) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 78074720927756) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 46731190542357) (lf 6198808649475800924176) (lf 1126035154961088554) (lf 46731190542357)) (node (lf 67624193450011) (lf 7600959370658021179432) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748167) (lf 1318934) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 7453151216593801478158) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117414157133615939732) (lf 7895918115857467949080) (lf 9224480037820018114642) (lf 8117414157133615939732)) (node (lf 1548449) (lf 9150512897748741242926) (lf 1548449) (lf 1548449)) (node (lf 8389369941) (lf 141303082745898) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 9224434964440348983310) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 9297915703657241051164) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246157188972619) (lf 8855365009061525962828) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2023591) (lf 9224002615577585745928) (lf 2023591) (lf 2023591)) (node (lf 3375413) (lf 13556596758) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13758734477) (lf 3342703) (lf 1062940778772643878) (lf 13758734477)) (node (lf 11363716799950966136852) (lf 7600959365160463040542) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107619411) (lf 1157506477624295438) (lf 6107619411) (lf 6107619411)) (node (lf 64329148440629) (lf 6125012663782550487052) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3691241495) (lf 6420223621556246741008) (lf 115462277578826) (lf 3691241495)) (node (lf 4094009373) (lf 9372062974519473537064) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 10805788698) (lf 5973385289) (lf 5973385289)) (node (lf 67627683373115) (lf 9076491716680959082510) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 122608365592731) (lf 7600878297068635340824) (lf 122608365592731) (lf 122608365592731)) (node (lf 116561924391109) (lf 9371864822732938641460) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376087631) (lf 16778535034) (lf 6376087631) (lf 6376087631)) (node (lf 3211535) (lf 9224065672569438814228) (lf 3211535) (lf 3211535))) (node (node (lf 1342130966965354539) (lf 7896026204447548293148) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 130306155323595) (lf 9298122900026426048596) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638012073) (lf 6125012661583527231496) (lf 15638012073) (lf 15638012073)) (node (lf 3506497) (lf 7231862351899992031258) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13892722831) (lf 3473785) (lf 13288128554) (lf 13892722831)) (node (lf 65424633159703) (lf 8043735266125826129950) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400518164) (lf 891801246435426318) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136355885252788) (lf 7305658327697637818380) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 32437673631771) (lf 8043681215233716191248) (lf 135255768875116) (lf 32437673631771)) (node (lf 4228341807) (lf 7600977387255553949740) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 747687708901818404) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 945833992576647182) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315079681447624741) (lf 8855364980474223640600) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 9371909859828724056118) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 1157559257941311558) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 134150351650836) (lf 3391773) (lf 3391773))) (node (node (lf 103915460010125) (lf 7822347314543632957468) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 141303082745889) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 9127149576) (lf 1941613) (lf 1941613)) (node (lf 3490121) (lf 1107970178647670810) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1188989886728962057) (lf 3539291) (lf 9224416956638909235226) (lf 1188989886728962057)) (node (lf 855780697969049742) (lf 7600815249972386922526) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378728590) (lf 1044923633363648520) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523751503) (lf 9076689871766028861448) (lf 8523751503) (lf 8523751503))) (node (node (lf 221205) (lf 3539327) (lf 1044946171204288554) (lf 221205)) (node (lf 12416639157) (lf 7822203205952626606120) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1157533965818052628) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 7748524300655548481548) (lf 17114783959) (lf 17114783959))) (node (node (lf 51129237069845) (lf 7526974227183351070744) (lf 8560235117180634153034) (lf 51129237069845)) (node (lf 1056829) (lf 9297996778346138517550) (lf 1056829) (lf 1056829)) (node (lf 120410684874907) (lf 344097) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061709118423230) (lf 7748542316153569624078) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1384489) (lf 7822131141761518780444) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 7822347338732888768584) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777873) (lf 1157562559026380908) (lf 1777873) (lf 1777873)) (node (lf 3408169) (lf 891803990382395414) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1155085) (lf 3211625) (lf 134151425392676) (lf 1155085)) (node (lf 11879702697) (lf 9371729702649489375262) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 88520081621004) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011597390000) (lf 8559928838321111941132) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117108525703317) (lf 7822122127965194256400) (lf 127556503011396) (lf 117108525703317)) (node (lf 138001528610971) (lf 7822347321140702724136) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116164807) (lf 111061479538710) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641107641) (lf 882783596853772302) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 17044242358287) (lf 6420223625954293252120) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 8855392014166615818286) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 13288874054) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 9932292116) (lf 3416479) (lf 3416479))) (node (node (lf 128104984289445) (lf 9371720694350722990108) (lf 128104984289445) (lf 128104984289445)) (node (lf 14698537163) (lf 9372062994310682837068) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642313) (lf 7231763262812585050120) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 16375513110) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552966797) (lf 3482023) (lf 111061815083046) (lf 112711552966797)) (node (lf 103915996881045) (lf 8855337962174994251806) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410953392339) (lf 1157509776159227918) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 8707556834106585333772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 7379481334988652527632) (lf 135253487173706) (lf 1253401)) (node (lf 12685107373) (lf 7600842279266732589100) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 1157533966220705818) (lf 5973286937) (lf 5973286937)) (node (lf 114248139087094465260372026) (lf 7305649321597894688782) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 999903581619609742) (lf 9371765728147973521432) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 8043618185729653817398) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 1044942876494856260) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 91269397528596) (lf 3408145) (lf 3408145))) (node (node (lf 59926672416811) (lf 8043618171436002656284) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629963) (lf 9298239994716249522262) (lf 130306960629963) (lf 130306960629963)) (node (lf 136904835670185) (lf 8559982879317617229832) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195205) (lf 91269800181786) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13892968591) (lf 3244411) (lf 15838576682) (lf 13892968591)) (node (lf 104465954168998) (lf 8043744273325080887326) (lf 104465954168998) (lf 104465954168998)) (node (lf 121510330785989) (lf 1044923633766301710) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440377399) (lf 891789696731267084) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 50031738724379) (lf 7822347307946563190800) (lf 137455463252086) (lf 50031738724379)) (node (lf 4228309023) (lf 8855364991469339918380) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195851) (lf 1157554857613033508) (lf 67626341195851) (lf 67626341195851)) (node (lf 139105067180253) (lf 107761669537806) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1315079681447624741) (lf 9298113859841822457880) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 9372080996614564446262) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 1044946175029739594) (lf 761945) (lf 761945)) (node (lf 3522845) (lf 738675003700232214) (lf 3522845) (lf 3522845))) (node (node (lf 846773498580074636) (lf 9371873816738053865500) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 1157503178686709768) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792233005) (lf 1044909887320309768) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244363) (lf 111061009776666) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 92369178460297) (lf 3440993) (lf 7305658340891777351716) (lf 92369178460297)) (node (lf 855780697969049742) (lf 6420241643651337650206) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465225) (lf 1157559253780561928) (lf 5436465225) (lf 5436465225)) (node (lf 1648386740367212622) (lf 9076707886164538376200) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 679963) (lf 7379382255796850196496) (lf 1126010965704917034) (lf 679963)) (node (lf 12416622745) (lf 7379517376979811090472) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470487) (lf 1157559254585868308) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440393833) (lf 8707773006888699510796) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127537679366701088780) (lf 8043483061248158040088) (lf 9076861044835752968266) (lf 85837127537679366701088780)) (node (lf 96718788214909369626001440) (lf 8855337970971087274030) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8191345281055680184474) (lf 108862456250410) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 9076707889463073259534) (lf 1056893) (lf 1056893))) (node (node (lf 57727112241189) (lf 9371657643955939688476) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 8855392028460266979400) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1712289) (lf 5239505895649074839560) (lf 1712289) (lf 1712289)) (node (lf 3522857) (lf 344086) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42334217805837) (lf 3178861) (lf 7453376408669798318116) (lf 42334217805837)) (node (lf 16174686381) (lf 7600878300367170224158) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 9396297740) (lf 16174948497) (lf 16174948497)) (node (lf 8255348851) (lf 666609713483513868) (lf 8255348851) (lf 8255348851))) (node (node (lf 116558702772373) (lf 9371648630159615164432) (lf 137452107808836) (lf 116558702772373)) (node (lf 1126004373065261210) (lf 7896161319033439420456) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108004270019068102) (lf 134151224066070) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056315) (lf 1044913185855029262) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 9371702677753190219800) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 8855419035764380090414) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853149) (lf 14094180434) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 1107966880112623636) (lf 3547567) (lf 3547567))) (node (node (lf 6789194545579406164104) (lf 7895990175650529263644) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 9150548944137946316878) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621361844068098120) (lf 666607513118081032) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440955) (lf 1044942872669356054) (lf 3440955) (lf 3440955)))) (node (node (node (lf 43432789811215) (lf 3277173) (lf 134151559610406) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 7822347315643144585246) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14631485651) (lf 1157516373229092878) (lf 14631485651) (lf 14631485651)) (node (lf 13724936101522781667380) (lf 6125057699778824273932) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 84628054252200188107194376) (lf 9297942718657935556624) (lf 134154512400466) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 9371729710346070769708) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 1044923634571608090) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 7453232281387094294542) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270361) (lf 7822320290746845429784) (lf 270361) (lf 270361)) (node (lf 179225630408775) (lf 7822347328837284118582) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 1157560357318737988) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 1098959680723828756) (lf 3522833) (lf 3522833))) (node (node (lf 59927477723179) (lf 7822320292945868685340) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323533) (lf 9372026973210245202010) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742795) (lf 8560027915313891016712) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 9002758790178584969242) (lf 3162439) (lf 3162439)))) (node (node (node (lf 44531361882121) (lf 3375485) (lf 909834881834975274) (lf 44531361882121)) (node (lf 1107989974287311014) (lf 8855419026968287068190) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 117112149942421) (lf 1157559254183215118) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260759) (lf 1125976880844193804) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6107389979) (lf 9371873810140984098832) (lf 9224416979728653418564) (lf 6107389979)) (node (lf 8523341855) (lf 9372062976718496792620) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 11141390374) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513899808129212) (lf 127552879132686) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12081004709) (lf 9371909843336049639448) (lf 12081004709) (lf 12081004709)) (node (lf 99135754527527676485877828) (lf 9371873833230728282170) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1056849) (lf 1107996569813041226) (lf 1056849) (lf 1056849)) (node (lf 3522847) (lf 891797393312530454) (lf 3522847) (lf 3522847))) (node (node (lf 1062952877763625100) (lf 9371900838335818137628) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302214727) (lf 1157509775756574728) (lf 5302214727) (lf 5302214727)) (node (lf 13429788191944845393964) (lf 108860778528776) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3490125) (lf 134150754304026) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 900812294652559497) (lf 3539297) (lf 909817289648717860) (lf 900812294652559497)) (node (lf 3288719377) (lf 9371720695450234617886) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 1157506477490077708) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 9224317867551502254088) (lf 1974385) (lf 1974385))) (node (node (lf 3557007381) (lf 7895891089861657165840) (lf 1126015363751493674) (lf 3557007381)) (node (lf 16711622809) (lf 9371765736944066543656) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907479) (lf 91270269943830) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528306077753) (lf 5682263785514463297550) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 6420178589958019465240) (lf 9003074072938827055186) (lf 86322065875085)) (node (lf 1564833) (lf 9371864819434403758126) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 141300800765994) (lf 6241869901) (lf 6241869901)) (node (lf 2105597) (lf 9002956941965119864846) (lf 2105597) (lf 2105597))) (node (node (lf 89464347826477860678582280) (lf 7600815248872875294748) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1663051) (lf 9298239987019668127816) (lf 1663051) (lf 1663051)) (node (lf 2023657) (lf 630578717441228808) (lf 2023657) (lf 2023657)) (node (lf 3309867) (lf 134148203560982) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11611021453) (lf 3211631) (lf 11140415526) (lf 11611021453)) (node (lf 64325524299813) (lf 9371765731446508404766) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839167571) (lf 1157552656979132428) (lf 5839167571) (lf 5839167571)) (node (lf 8255332435) (lf 9395421196) (lf 8255332435) (lf 8255332435))) (node (node (lf 2080579607) (lf 7526983229984559317008) (lf 129755660517446) (lf 2080579607)) (node (lf 8389107771) (lf 9298122875837170237480) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 738675003700289562) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 7305604285601620901902) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52231030431767) (lf 7895990173451506008088) (lf 52231030431767) (lf 52231030431767)) (node (lf 178125984563269) (lf 9372080992216517935150) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353229) (lf 17248878696) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 84672327663636) (lf 3178765) (lf 3178765))) (node (node (lf 8560118009301034123400) (lf 9371729701549977747484) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551661581) (lf 9372026966613175435342) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081641) (lf 909801896485765128) (lf 16712081641) (lf 16712081641)) (node (lf 3375425) (lf 1062960569982205974) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1216014783430656015) (lf 3277175) (lf 7748524314949199642662) (lf 1216014783430656015)) (node (lf 9002857885867424645268) (lf 9150512888952648220702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995510293) (lf 10805690382) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 7748371178268217606156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454280) (lf 7527172381168909221904) (lf 134155988795496) (lf 972878685320454280)) (node (lf 16980091037) (lf 8043618180232095678508) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 1157559254988521498) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 9529802766) (lf 2072701) (lf 2072701))) (node (node (lf 1319065) (lf 7822338305145354944536) (lf 1319065) (lf 1319065)) (node (lf 13893181639) (lf 7896161326730020814902) (lf 13893181639) (lf 13893181639)) (node (lf 14967038159) (lf 1044943976006484038) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 111060607123476) (lf 3473689) (lf 3473689))) (node (node (lf 90673421238059478307651596) (lf 9371846795140289593372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629901) (lf 9372081028500401651824) (lf 130306960629901) (lf 130306960629901)) (node (lf 876587) (lf 7305658325498614562824) (lf 876587) (lf 876587)) (node (lf 3342663) (lf 891797393312661530) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79724190736521) (lf 3473789) (lf 909835981346619434) (lf 79724190736521)) (node (lf 3825655833) (lf 9372026940224896368670) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771093) (lf 747686058761961492) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798732086666477846614) (lf 115458116829196) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 12550660251) (lf 9371900831738748370960) (lf 9224471022924181962820) (lf 12550660251)) (node (lf 17114325179) (lf 7822239238048180518958) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 909818394999078950) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523800671) (lf 137448483930126) (lf 8523800671) (lf 8523800671))) (node (node (lf 161631296618535) (lf 9372062965723380514840) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455614661) (lf 9298140900131284402234) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827033) (lf 1157554860700041298) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 11006148630) (lf 3309861) (lf 3309861))) (node (node (lf 3288719399) (lf 9150566931048665137180) (lf 3288719399) (lf 3288719399)) (node (lf 5302214671) (lf 141296371318792) (lf 5302214671) (lf 5302214671)) (node (lf 139104127393965) (lf 129751499767816) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424597) (lf 8560172040397571784730) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 40134926016521) (lf 3424599) (lf 9224281848650087874586) (lf 40134926016521)) (node (lf 3154468879) (lf 9372062967922403770396) (lf 3154468879) (lf 3154468879)) (node (lf 999913480378728646) (lf 1157533965012746248) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135039063399170220) (lf 7453367386077380771848) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7674638256168252850312) (lf 3408255) (lf 1107994367903711274) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 7379481348182792060968) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 9933168660) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204444672183) (lf 137448349712396) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1286173) (lf 5829873772398985314328) (lf 8707809067571555745862) (lf 1286173)) (node (lf 9371806279240076607646) (lf 7600896323561772761134) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003676356811) (lf 1157559255793827878) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578693311) (lf 7748524301755060109326) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 12282306727) (lf 6862900449926877265948) (lf 12282306727) (lf 12282306727)) (node (lf 128107132035269) (lf 8855355999663247949896) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810641) (lf 1108013062487457896) (lf 1810641) (lf 1810641)) (node (lf 3260711) (lf 91262283989014) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1663119) (lf 3309923) (lf 111061680865316) (lf 1663119)) (node (lf 7583703081) (lf 8043564129339985739806) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 738678858970333196) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856721) (lf 7305550241306580729868) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801155093) (lf 6420169578360718196752) (lf 108864805060676) (lf 46732801155093)) (node (lf 67623924883483) (lf 7896107275837910876200) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804250415315) (lf 2105366) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 747675606019391502) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414157133615939724) (lf 8043492068447412797464) (lf 9224471044914414518380) (lf 8117414157133615939724)) (node (lf 2105533) (lf 9298086850338686091310) (lf 2105533) (lf 2105533)) (node (lf 6241820701) (lf 141303619682346) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 693635708220522516) (lf 3252619) (lf 3252619))) (node (node (lf 128104447402149) (lf 9371702679952213475356) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416455883) (lf 9298086866831360507980) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630375) (lf 6124958618387998687240) (lf 1630375) (lf 1630375)) (node (lf 3391797) (lf 14093533206) (lf 3391797) (lf 3391797)))) (node (node (node (lf 95118293082253) (lf 3408241) (lf 1107976775717437478) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 7822320294045380313118) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718232147) (lf 88520215674894) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867093) (lf 693631311247785996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838725143) (lf 7895963147455695224848) (lf 127556905664586) (lf 5838725143)) (node (lf 8389107757) (lf 9372080988917983051816) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 17248239642) (lf 8120901717) (lf 8120901717)) (node (lf 114248139091603013227069530) (lf 9224065669270903930894) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 999887088878043278) (lf 7822239225953552613400) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13691846853) (lf 9372026952319524274228) (lf 13691846853) (lf 13691846853)) (node (lf 6376087583) (lf 17249026170) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 90169885884436) (lf 3244303) (lf 3244303))) (node (node (lf 1342130966965370923) (lf 8855256896282189807644) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 121509793849541) (lf 9298239993616737894484) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803273) (lf 84671522357256) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522881) (lf 7305649328194964455450) (lf 3522881) (lf 3522881)))) (node (node (node (lf 113810124972175) (lf 3506553) (lf 13556596778) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 8855392005370522796062) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 1157533965415399438) (lf 119311307530437) (lf 119311307530437)) (node (lf 138554908508340) (lf 8560036924712169029644) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 50029859676187) (lf 8855337954478412857360) (lf 137454792163436) (lf 50029859676187)) (node (lf 4228341791) (lf 8043699245025388494892) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278219) (lf 1157516374705487908) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 1062927584633110542) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 160531650773029) (lf 9371873814539030609944) (lf 160531650773029) (lf 160531650773029)) (node (lf 44535120453701) (lf 9371927874227233570870) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587295) (lf 1107994370789785670) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 135249863294996) (lf 3440925) (lf 3440925))) (node (node (lf 130304812884133) (lf 7896134290838605381660) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 141303619682337) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 882780298319052808) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539273) (lf 1125984577425588250) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 110511187435657) (lf 3318163) (lf 9224470999834437779482) (lf 110511187435657)) (node (lf 104465417232550) (lf 7895963155152276619294) (lf 104465417232550) (lf 104465417232550)) (node (lf 999913480378695822) (lf 1157552656710696968) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8523751471) (lf 7748542312855034740744) (lf 8523751471) (lf 8523751471))) (node (node (lf 679957) (lf 5756068777307456864272) (lf 1062960569982205994) (lf 679957)) (node (lf 12416639145) (lf 7895990182247599030312) (lf 12416639145) (lf 12416639145)) (node (lf 65426915254355) (lf 1157540562887917588) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577650871) (lf 8560181039900245147660) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537051025421) (lf 7600761203478323494936) (lf 8707809069770579001418) (lf 33537051025421)) (node (lf 466993) (lf 9371783754641110941742) (lf 466993) (lf 466993)) (node (lf 138003407855771) (lf 1318954) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153061708849987774) (lf 8560199055398266290190) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 26940786663461) (lf 7895918118056491204636) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 8855365006862502707272) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105561) (lf 1157560360539963508) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 945847186716147734) (lf 3424553) (lf 3424553)))) (node (node (node (lf 24740957921293) (lf 3228009) (lf 135250937036836) (lf 24740957921293)) (node (lf 11879702673) (lf 8043591150937750011934) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 141296639754252) (lf 14027432081) (lf 14027432081)) (node (lf 1153054011328954544) (lf 8707502790911056789516) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117110136316053) (lf 7895909104260166680592) (lf 129755526299716) (lf 117110136316053)) (node (lf 104466222637210) (lf 7896134297435675148328) (lf 104466222637210) (lf 104466222637210)) (node (lf 9076798002144061571270) (lf 127554154201110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 891790796242731022) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696870935) (lf 6715371531134182948888) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 9298113871936450363438) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 13557309514) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 891794094777614356) (lf 3449251) (lf 3449251))) (node (node (lf 101716168319113) (lf 6862972507520915324956) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860593524939) (lf 9372081008709192351820) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528037642281) (lf 7305550239107557474312) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 16509747222) (lf 3424567) (lf 3424567)))) (node (node (node (lf 918828892453732493) (lf 3506545) (lf 115459861659686) (lf 918828892453732493)) (node (lf 134702859460773) (lf 9298059819944828796958) (lf 134702859460773) (lf 134702859460773)) (node (lf 119861130461395) (lf 738678859104550926) (lf 119861130461395) (lf 119861130461395)) (node (lf 13724936103172250681428) (lf 9002704739286475030540) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13745439023113) (lf 7600842263873569800208) (lf 137452510462026) (lf 13745439023113)) (node (lf 12685107357) (lf 8043564137036567134252) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 909815645750247450) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 91268994875406) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1318945) (lf 8043618169236979400728) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 7896107283534492270646) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 1157552660737228868) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 7748380189865518874644) (lf 3440913) (lf 3440913))) (node (node (lf 33538124898341) (lf 9297996768450533867548) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871693) (lf 9372026971011221946454) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117024664621220008) (lf 7231862342004387381256) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227973) (lf 7305658335394219212826) (lf 3227973) (lf 3227973)))) (node (node (node (lf 927837191354318991) (lf 3277179) (lf 16375513130) (lf 927837191354318991)) (node (lf 1107989974287311014) (lf 8855401012569777553438) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206611) (lf 1157552657113350158) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 909804095509184524) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3959676955) (lf 7896134284241535614992) (lf 7748524331441874059332) (lf 3959676955)) (node (lf 8523341879) (lf 9371873825534146887724) (lf 8523341879) (lf 8523341879)) (node (lf 52232909840411) (lf 1157559255659610148) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067180221) (lf 108861181181966) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413531813) (lf 9371900836136794882072) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 8043681238323460374586) (lf 57729259986953) (lf 57729259986953)) (node (lf 761937) (lf 1157552661139882058) (lf 761937) (lf 761937)) (node (lf 3359007) (lf 747682203089190934) (lf 3359007) (lf 3359007))) (node (node (lf 1062952877965025444) (lf 7896161312436369653788) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535523139599) (lf 1157506477221642248) (lf 44535523139599) (lf 44535523139599)) (node (lf 13429788193594314408012) (lf 1098953083654062088) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3293515) (lf 115459056353306) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 109961364504713) (lf 3473761) (lf 8560036937906308562980) (lf 109961364504713)) (node (lf 104465350049934) (lf 6862963501421172195358) (lf 104465350049934) (lf 104465350049934)) (node (lf 7583965263) (lf 1107974028146950152) (lf 7583965263) (lf 7583965263)) (node (lf 1648386740367212590) (lf 8560235080896750436360) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 1220629) (lf 7526956208386795044880) (lf 1062964968028782634) (lf 1220629)) (node (lf 16711622837) (lf 7822239234749645635624) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 1157560354097512468) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 8560235083095773691916) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85837127663781805736280084) (lf 9297861658262689251352) (lf 9224434997425697816650) (lf 85837127663781805736280084)) (node (lf 1564861) (lf 9298059828740921819182) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675162) (lf 108860308766762) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 9224281842053018107918) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241161) (lf 6420223628153316507676) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 9298113886230101524552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9445732885817342951584) (lf 630578716099051528) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162411) (lf 115454224187414) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1207006483456327693) (lf 3244397) (lf 8560181053094384680996) (lf 1207006483456327693)) (node (lf 16174686377) (lf 7822239229252087496734) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 17248124940) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852679251) (lf 81373255860236) (lf 7852679251) (lf 7852679251))) (node (node (lf 116560313385109) (lf 6198817656675055681552) (lf 111063962566726) (lf 116560313385109)) (node (lf 4094124085) (lf 8855392010868080934952) (lf 4094124085) (lf 4094124085)) (node (lf 1108007568621101254) (lf 141303619682326) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979483) (lf 1062927584632946702) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52231030431771) (lf 7527046284777389129752) (lf 52231030431771) (lf 52231030431771)) (node (lf 1613893) (lf 9371927869829187059758) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 14093918290) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 6051225691885624573972) (lf 3383707) (lf 3383707))) (node (node (lf 8560118009301034123428) (lf 8043564128240474112028) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 9371909873022863589454) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098088) (lf 81372987424776) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473723) (lf 945864778902454294) (lf 3473723) (lf 3473723)))) (node (node (node (lf 43433863553039) (lf 3309941) (lf 135251071254566) (lf 43433863553039)) (node (lf 1098981675520925844) (lf 7896134291938117009438) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1744981) (lf 88520215838734) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 90169349013516) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119307280490633) (lf 9371729694952907980816) (lf 135254024044626) (lf 119307280490633)) (node (lf 16980091061) (lf 9371765739143089799212) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 1157552657918656538) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 7748380186566983991310) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270353) (lf 7896107267041817853976) (lf 270353) (lf 270353)) (node (lf 179226167279687) (lf 9150512902146787754038) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 1157562556342026308) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 1125981278890704916) (lf 3375385) (lf 3375385))) (node (node (lf 59926403964941) (lf 7896107269240841109532) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 9372063002007264231514) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742763) (lf 747672307753074696) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 9076545766473557393434) (lf 3211591) (lf 3211591)))) (node (node (node (lf 82209907429036952849072140) (lf 3391869) (lf 1062957271447273514) (lf 82209907429036952849072140)) (node (lf 135252682399910) (lf 9150566932148176764958) (lf 135252682399910) (lf 135252682399910)) (node (lf 134704470319253) (lf 1107974028549603342) (lf 134704470319253) (lf 134704470319253)) (node (lf 69826975260727) (lf 107761535320076) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12550643867) (lf 7896161305839299887120) (lf 9076861041537218084932) (lf 12550643867)) (node (lf 12819325111) (lf 9372080991117006307372) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 17248337958) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872510601273245884) (lf 129751902421006) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368103) (lf 9298140881439586730008) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 8043735281518988918842) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 663585) (lf 1157560357721391178) (lf 663585) (lf 663585)) (node (lf 3178789) (lf 945840589646282774) (lf 3178789) (lf 3178789))) (node (node (lf 8707709976289488437388) (lf 8855401011470265925660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 43435743043599) (lf 747672307484598280) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091597) (lf 111059801817096) (lf 139104396091597) (lf 139104396091597)) (node (lf 3277139) (lf 135250265948186) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1171597) (lf 3162467) (lf 1044925280483098660) (lf 1171597)) (node (lf 7583703087) (lf 6715398556030482104350) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 88520081457164) (lf 7583965257) (lf 7583965257)) (node (lf 7584194665) (lf 5460875833932270125068) (lf 7584194665) (lf 7584194665))) (node (node (lf 5704491029) (lf 8855121781696298680336) (lf 1108015258624950314) (lf 5704491029)) (node (lf 1531963) (lf 8043618178033072422952) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 10804871190) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950943288) (lf 666610812995141646) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186389) (lf 7379409281792660979736) (lf 9224435001823744327762) (lf 103914386186389)) (node (lf 2105535) (lf 7822347324439237607470) (lf 2105535) (lf 2105535)) (node (lf 8389369947) (lf 141301337702442) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 9076743918260092289038) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678565896) (lf 7822176177757792567324) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50033081294923) (lf 9372026963314640552008) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908935) (lf 76974940848136) (lf 1908935) (lf 1908935)) (node (lf 3326251) (lf 135247849406486) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13758505101) (lf 3244399) (lf 882796790993469478) (lf 13758505101)) (node (lf 64324987297813) (lf 8043618172535514284062) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107603027) (lf 1157554856002420748) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 909804095509020684) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 7822131135164449013776) (lf 134153707094086) (lf 30238650343447)) (node (lf 4094074925) (lf 9371909852132142661672) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 747686059164614682) (lf 5973401673) (lf 5973401673)) (node (lf 69827243696219) (lf 7453178238191565750286) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 86441664369572614550798358) (lf 8855220865286147522584) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178126521434181) (lf 9371765743541136310324) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832738461) (lf 17248911468) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 7231817312605183361044) (lf 3244301) (lf 3244301))) (node (node (lf 8560118009301034107016) (lf 7379517370382741323804) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947084) (lf 9372062995410194464846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 1044909887320145928) (lf 16175145161) (lf 16175145161)) (node (lf 3408193) (lf 1107996566926999574) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1216014783430770703) (lf 3408249) (lf 9076707902657212792870) (lf 1216014783430770703)) (node (lf 1499191) (lf 9298086841542593069086) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9530515470) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555110105300) (lf 8560027917512914272268) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 7969822190145161560200) (lf 7600959357463881646096) (lf 135255500439656) (lf 7969822190145161560200)) (node (lf 9298010295745849426076) (lf 9297996777246626889772) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 1107974029354909722) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084845) (lf 882783596853936142) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319057) (lf 9371864807339775852568) (lf 1319057) (lf 1319057)) (node (lf 14430052551) (lf 8855392018564662329398) (lf 14430052551) (lf 14430052551)) (node (lf 17114587351) (lf 1157552660871446598) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 115458653700116) (lf 3490073) (lf 3490073))) (node (node (lf 90673421238059478307602444) (lf 7822338307344378200092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132676) (lf 9372081032898448162936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255266891) (lf 7748380183268449107976) (lf 8255266891) (lf 8255266891)) (node (lf 3408201) (lf 1044919782924959770) (lf 3408201) (lf 3408201)))) (node (node (node (lf 114908697059465) (lf 3506557) (lf 945864778902454314) (lf 114908697059465)) (node (lf 8120639543) (lf 9372062969021915398174) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 1157516373631746068) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798705064518622036022) (lf 127552744914956) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14698143899) (lf 9298239956233342550032) (lf 9224480030123436720196) (lf 14698143899)) (node (lf 12819292319) (lf 7896026214343152943150) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139035) (lf 1157536166049300518) (lf 138003542139035) (lf 138003542139035)) (node (lf 8523800639) (lf 7305793436785970806798) (lf 8523800639) (lf 8523800639))) (node (node (lf 161631833489447) (lf 9372080980121890029592) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125765) (lf 9371927876426256826426) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827025) (lf 1157559258746617938) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 882795691481792534) (lf 3326245) (lf 3326245))) (node (node (lf 34637770743847) (lf 9298140883638609985564) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302181903) (lf 10805641224) (lf 5302181903) (lf 5302181903)) (node (lf 138554573168844) (lf 134149546344456) (lf 138554573168844) (lf 138554573168844)) (node (lf 3473749) (lf 7748524308352129875994) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p32229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c31f864904ae2cfa645d13903890cee38d871f16d607f454e828908721c8438e85ff0c02488c5b687110b1e0ccc1968c8b16c60cec6c78d910d4a192459f91a122f6355c46c8003129a02bc06f4d578b260ccc1988d56a2f72fbc607847522f5468638d872116d2089c38f8b6b0512488c2f287110002067c3c787910e5e1cc4424875d0c4a15dc20f842301aa2d4446c800f12993646388871d0e362db438f8b6b244610e40fe8a9d0512322c19d8b630e422da411385ff0bca164c2c785710982132c3128b6516a221241a1872f0f1e0d7c0cf80010725363e38d872116d2089c38f8b6b05121c742ff860124461794388859306660cc443088650e5e1cc442487910c4a067c211800111b2355e02580889917191c26385250d4a118c8f4885e867707f4390871d0bfe0ec430081c924461c6c38f8b6b16da2d8c19d8c9108ee11d46c28d4f0c9246841a0433b8e362d8c38f8b6b07621c745b687210b3a173c1b28343067608ec3248661243636442ec8d8e86770cec645916b2436354c6ab85d9234e207c391877702d50cee19d91a18fa6463c0b541fd8e421c74300871f065a0c9c0fe866122d605bc129477f8efa095640787d083fb1c6c91987210e3a180419681fd04a905966758d4f02ca1dfc8d0834083fb1c6c38f8b6b16a2132c3908b69083e1c7491185e516da1c44198831f0c920a146c286a50b422184683872f109218940fe820f160548ce2e2871b0e421c7430085ff2466488c38f8b6b16da0cb46c2864904ab095459f52338e3e1c742c9858f0cbe0d0c2e29234a4471c6c38f8b6b0e422da438e85930b1e16ac2d785ad153a2d4491186010bfe197c91983430721488e38d871f16d61c745b6872116d216bc54e832d0c020954911523990c621ea04cc71d0e362db438f8b6b16c6191c3908b690b5a2d442d78a9d0026477405b80988ec31cd43b052378252272a91ac39124671c7c38e8331065a19842d3923182de06da917c3430cbd48b631f8256992f325c34a8c90a45716bc69e52298e3e1c741288660a44f03b435e8ce2a44b14b408d5223967e19246a14d8f9b1e354c6c8863924430cf43e5c59b0f96487e434881e99db349461f81d119d9026664a871b064e162419981291396487404c894ca43b163c199832d01b535a61fa8d689afb35f40498cb2a2cf0edc8b3521b8e3a1c6c368850f22f9486611f816aa42f1c6c2b18596a42b14d407c812681fb0bec07e814aa42708c40b781b4a40b10ac9025211a3de046a907c31f0b02052a906c5790e02220c408520b8f4e091a904c4510a29247602b80551239481e11581f2a40b0d0c1c9520389b20d2a900c3430a6e0f82318c7210c6114be2978531069547fe4908053127147f63df83149623187c30c4a4581962512510ca4500ae01545104a45948a014c58851fb836a16840df51f982de06fa8fbc76b05521ccc3dc51f58e6a20728f9c18304d947c63978860a3df15e43b2887910252a1654e82f3150947b643c87a0a3d7056c29f804d024d47a643c87fa90331ccc40c8578a3cf14a42f681df07821e8c3fac81b0fe9220e4428882a3cb21e43d351e3862a1e9c43c87bea3c3173435951df84620b4c0b78c29184e0cd28eec23105a605bc0f651db82ba471c2c78334a3b3218c3d4425582de0b4c12a40d982ba036263fc343073531f663e8c7f0669475e29e86f699e333c46798334a3ab0bdc15751d3849247460d18172a39f02cc05c84dd238d47361d091cba2c607128e4c15d09c203728e3c15d01b91d163a2886b0fd521c640788708f07166c3c1817ca38b017c24a87d8a3870b248e1474780be1e1424ac85b0e8d124624a84910af11ec644287b0a3871c54296831502361efc8e0c8790ec946fe18a884b109a1f0a8dec7150e3217c28ddc47508a546e643c8846a36f216c43651b5910a20128d9c797106b21a441a51b1a2c60e8a8d7c723106a17ba8d6c25102e946ae101820918b146a6390871d0e362cf459d85e71639469e31a859aa28346541aa47db901e1f6a393c7272281469610081c6a34745dc3c0472b8e561e7a8d0c72b0fa5467e2f183a522c6071a8ced15d06a9466e0c0878b8e561e2a8ccc78b06b21cac3ee519790d61d128cac7db101e1e228b4d1690b35464e42d87eca32317442cd518f8e561dfa8c6c2af0da5462e1e5834aa313074c0b59187a2ee1e5a3fcc80f0ff11fde42087f6a30b080c0e151838b361e0e3c1886b104146061048180a2ff0dac1aa517d998e329e0488ca6a2f71c8438f85930b1e167c1c985cea2f311cc32f517790d21dda8bac71f0e3a0cb4193866122d6094a8b9c475017145c62ea916f8e520e8a8b6d1350fd945ae38f871d08ee197a8b4c82722a345841d24ad38e421c748a88ad2a2cf0e8c8b2d1570679458e3ce9161901e1fba394c7ef0b361ca4413515f86b245768a187eaa2b70ed48acc3a30682455e3f4915590d21f2a8a9c18d02f94546390871d0bd617b459c4ad395a6179c56847258f321c943c1817ca29f07641dd914d821200ea8a5c3b506814526319859aa28f166c1ac91459042450e43587d6a2831e6c0e251378b3644dc0e3513f90b61e6a89ec7272277208c2cd51398b3644de3cd913590b6208a899c799226321ac3c1512f840617740e3512d86620cb40c181b6a257164c2c7835b0721) (ReplayFast.packedGroup 6 0x1f7e2f383391aa1130600f808687bf05bc12e40998e360f7c5a980990002164c1998331098202243ef88d889831c6c3908b690e3a2db41ef8b530bce07f41998021003e483c66c8c71147a04b465943df83fa164c2c48b670e361c845b483df153a0264000871d16da163c19684c10bd22b5c6ab88d900063582260c71d0e362db438f8b6b16c6191c0fe91391b110f7e26081fd1ad636242c9858922720d0c1ef83e8a2731c7c38e865e87bf07f42c985890686008c1ef4d8b819e32ca6b5c1fd0e361c7c5b5871d16da164c2c4864716c62d9e1a18b64898307f42c9858909822d961ef802307d119a638e871b16da0b24296872116d2108c11481570e3e2dac38883330d4a217c430872d0e5e1d943a78815023201dc2bc80e1026a01449078a3c89831c6c3908b690e3a2db42f48ad724460264000871f16d61c442c7858906660cb4193833706862d8c32384c70a4a13042d586a510be1cb43fd8465012e037c4a680a52341130638e871b16da0d0c5b1871f16d6191c3908b69013200042f48ad706620cb40df816f0cd2187c6c2409983fa1c6c38f8b6b0e422da438e8b6d0b26163c198832d098216ac2d78a9d013230441cd81bf0bd2179c56b8b5302de0d0c59f86690c92305204cc71b0e422da438f8b6b098216bc54e85ab03fa1c745b6871122f635ac0098011129a23640aa84cf084602645a985290bce1f7c016807b0e9a1d3c3a8872d0e5e1cc43f9875b102e0f041df80d30af20cdc1fc8b5b22562d94348849d1b151f7e38d872116d21c745b685e703fa0cc41938c3f006607cc56b40998e361c845b4871f16d613042d78a9d00222364009894d1ad645ec0fe85930b120ccc19387df07d20f941a18b6701322b5c01789cb17cb00a409340998e361c845b4871f16d616bc54e81fd0e3a0cc419381f7013205bc3344b678e3a1c6c5b6871f16d62d8c32381fd0e422da41988327187e31042f4866915ae05bc0fb47df8e361c845b484230e3e2dac2678155005a01ec3a6874f0ea21cb439787310eca1d6c3e1881701a604f402189ca827b1c7438d8b6d0e221604199831f0a5a0b242bc8119062a04f40708149147913060fe871b0e3e2dac3908b690e3a2db42c9858f0b120ccc19684c10bd2179c56b8b5324462f945b383e9005a012c02688d91396055c114852d059212143a6872d0eca046408d809722721f7a911c71b0e3e2dac2c7832d051635ac6b0d1c712992f9638d871f16d62d8c38e8b6d0c8e2f9432f8c1497cb1c6c38f8b6b16c6131c38e8b6d0c8e1c4435288650e621e44430872f0e9e1c845b484c10bce2d4c2f48ad703fa164c2c48331064e45ec24283e903ee0e3c0b08d85033e19a40b78a9c890b00b402588d902ae1212260c1fd0e361c7c5b5872116d21c745b68711182236041c2838f22f6488c424872f10c235ac2608b630c8e131c35244c18e361c7c5b581fd182235ac6c08385071e35446b0836508ae2f94260923b86ae48de19f9233a2aa1f526b5c28905162a74009894c97cb07f46088d81070a0e3c38d872116d245ec91188490e5e21843ad8be50e3e2dac38e8b6d0e22163c2c486a50d4618fc3248d6b09162cfc06980af1299488e0fe871b0e422da438885930b121604312841b082e108c5a98b5b11b20fa403e840ea2f7089c1148a9d002223626b5c66b03fa1c6c2c785811b020e146b084b7093e2d925b3c1fd0e361c845b4871d16da0d0c5a985e718220e3c6c047df81c207f438d871f16d61c845b4871d16da1c442c9858f0b120ccc19380970916049431f89cb0d4a363c08488610bd2179c3978ad716a61d3c1f4804b11b212261148485884601ea0fec71b0e3e2dac390871d0b1e16242ff81fd0912131c26584cf16c62d444a68343090a121c0578660891307f4390871d0bfe488c2f2871b0e3e2dac5b687110b1e16242c08489012e45ec31f86470c922d8c59f8485015e02c419b83c9068625344e58b5102aa14b416487df0e5a1d9443b81170dce038428a8b6709ea13dc6b547df8e361c845b4841f0e3e2dac14581550e22163c2c087590fbe217c06883750d46127c33584b316c945ee24480972446179438d871f16d61c845b4871d16da1c442c98333066245ec4e581530a5a0b246c786e9061e0a24145887710fe2a744a6872d0e66211c3b586250236107c211802d16a223640098088a2f7122404b87210e3a17fc30092230bca1c6c38f8b6b16d21c448bd86a510be2184433872d0e5e1ccc43b88490ebe48cc4a6815501aa00046ab88d9246b08a42118624a4671c7438d8b6d0e2202b40558b63167e149490dc2c30dd145ee1458285129a02ac59f448983fa1c8438e85ff0c021c6c2c48333064e12248bd91a193960134094517ba446179438d871f16d61c845b4871d16da1c442c78333065a14b416486e91b1e21dc187828905161cb454e894d108e037c3128013083e2d42244c71b0e3e2dac38e8b6d0b1e162431f864709122d8a6c7c2c90a5a1a94374885f067721e443b41fd8e421c742ff86012446179438d871f16d62da45b687110b120ccc19381fd153a0a24113833b012e363c8bd86a510be2184396872f10ee2124312856f08461ba446c82c9009648da8bdc33b012e1c6c38f8b6b0b1e0ccc1969139899e364606d894c9b1f0cec04b871d0e361c7c5b58b6d065a)) (q (ReplayFast.packedGroup 6 0x25c12387a70e5a1d6456b80010026257c26780d495af16ac2c9858f07360d2c241861f1b112a76432871b0e3e2eb43908bab041616b45c585af15561e3447588c30e3a2ebc2c48333064e2bac2f48c3f1b1200bc4f191ad0251219638d871f175a1c845d5820b0b5a2e2c2d78aab0f1a23ac461871d175e162419983270c92191c5a28ba902de2bac09e89e3016204a23c6c59306660cc400880888417230c38f871b175a1c745d78721175616241998327153a2d14105878d02de2b5c57589e30bd204a46c480b10c8e2ea23c6c8c306620c9c0f98170841734f42d0871b153a2d140b0871f175a1c842c48333064e18fc128812913c62b5c55585cf05121c6c38e8baf064e1624199812913c60b2429681530b1e0cb443288eb0416000400180df12bd082e390871b1756108c113871d175e1c44198831f033e1e343c7872d0e5e21dc3a787c10dd201e418a8051041608548d448658e421c6c5d582270e3e2eb4388859306660cc40448001001e067c4af8791099e1cc443286a495af1c6c54e8b451a7a230c38e8baf0e422eac2c98333066205bc0d98aeb011204f44754a9d8e361c745d7871f175a0a141618649047634f40b0871104861e9c396885f0d4a132c5c585c502e529ae2cd916d074128c69158aaa943b01cc0128c74929b1c7439088d98c0e0cc419381ec8eff1dfc0b348c38e3a1c842ff484b8eca21e43ac48498e62212a0b2c331064e07ba09ec107039217a4017804f187d019e390871f1b0a33bc0d985ce808f026405f8067012e09f4390871f0e3a1c6c388858906660c9c0b2863f027a2a0453e8a7f0b5a363c352899510c204a439788490c4a088c1148a1d008e230a09ec58106660c7c09e814c8fbf301c601836b181d19a6352837b10ca121642687e283fb1c7c38e866082cb026405f8067012e1604199831f02ca12141b280970e421c7c38e871b065a0c9c5408a7d14fe29ac2d68647014e30546c28a310b9e06cc12e40678e421c6c2c08333063e107c210841514fa24045de8067029905962c7858909161c8438d85930b020ccc198831f03fa05940a68a7d044608a450e88c3007a02120b2c7210e36059453e821f045228b403188c283fb0cdc2c08333063e07f4242c165029907f6390871f0e361c4453e8a7f0b5a0dec31287e110c621220b2c58106660c7c09ec02502910266390871f0e3a1c6c388858f0b122db45b48b6b01322d4420f84cb0b5a1f7c0b28669129a0554145848515ae088c2f4862510921cbc3ad87e1027a035454e837a827b04f4016871b0cd2253404c8b510b260ccc1988001000a022446c413d8e361c845b4809916a2107c38f8b6b0b5a1c745b6848515ae17a438882230c4a212c39888170f862124397875b108e1cb43d0876502ca07f46c48649167e0b1c334894d051605543ef84cb065a0c9c0ef816104ba025c05880d1027a272a242c71b0e422da438f8b6b01322d442d681fd0e3a2db4198832716ca192459f848516a6179c6c081ef1aaf1c8438f816f0b9d2a7619b80970915121638d871f16d619a44a6828b02aa02645a884cb0e422da420f8d57153a00b4026804b1396236411484850e9a1d3c3a8872d0e5e1cc43b2875b0f86205c09e80d2953b355c38d871f16d61c745b68b650c922cfc334894d05161c845b4809916a216b4265841f03fa164c2c48331064e0fa40fb833702c205bc1bd8a9d0fce089c0cf87958e6a1e525b2c71b0e3e2dac334894d051605943908b6901322d442d684cb083e07f438e8b6d0e22164c2c48d890d4a179c4328b530e621f8c6ab837b16ca0cdc1f44d578e3619a44a6809916a200040028d5711b119a63ef871b0e422da438f8b6b01322d442d684cb03fa1c745b6871106620c9c6b08d6b243a025c05780ad167e272c16182850d4a19a442f81f70e5a05849054d6b8fbe1c6c38f8b6b0e3a2db43248b67167d35860b287df0e361c845b4871f16d602645a885ad03fa1c745b6858f06660cb41938ad70bd236046c48649167e02bc12e80df1aa306cc0b841658fbe1c6c3908b690e3e2dac04c8b510b5a132c20f871d16da1c442c78333065a18fc330816515ae088c2f482c70c4a211c424872d0e5e21dc43086e90d4a14b414589cb129a02c406d416582ca1c7c38e8721013219842d085cf0c7e1f7c0fe871b06620cb4193921302de00040fb8b65129a2d9e057921c96cb00b438d872116d21c7c5b5809916a216b4265841f0e220a2c35288610e5e19a40aa874f1396011c46c822900f519a6016871b0e422da438f8b6b01322d442d684cb0e3a2db43888d8f0cd2179c46c804b16a5059631f87df08ae1c6c3908b690e3e2dac04c8b510b5a132c0fe871d16da164c2c48d810bd2179c56b8b5316ca0fa4016804b009a23644e5866905120a1454e8b3f02de05925b2c71b0e422da438e8b6d03fa1c7c5b5809916a216b46c085e716a617a456b863f0fbe132c2c78333065a120c5b2802d0096013446c89cb0cd20a2c6c84b658e361c845b4871f16d602645a885ad19221c745b681fd1b0217a456b858f0b120ccc198832d064e07dc09489cb1b22058438d872116d21c7c5b5809916a216b426587110516028c3528b3f10ca05bc3988a9d0f22089c004819e8fbf02641a4871d0e362db45b1872116d202645a881fd0b2616243ef8b6516a5) (ReplayFast.packedGroup 6 0x1e425b2c15516c92f5e38f871d22f12f46431875a977f1f0418a480d866620325dec02122f92eb6390871b06620c7c0288201042a2cea5d5c15501aa01ec5d4c75b10c61d3a5c5cbc901622d1a400c73310012d4638e871b0e422f7438f8bdb0c8e19245e480af168d1eb644287ac9693145c35a86e4968b1c8438d85930b120ccc198832707c20eac013802907522f540428127241e2ef44808a0514fa01540738c4c95eb17941f44aa990361d7a54ec4c1011129fe2d88b44940f0b2408d497d8c92486a3efca9d0fbe352c1b78d4e8447088c32384572272350a3c6cd3d0edf1c8438d876f0b5a2d423b7c7210e362aa45cf464d86620cb48fc45458b5e1e32185c3f310210b1e3ad88631029088e185871f0e360b1c4618525012e164c2c483330a8a281c164864d14fe088c3b783e1101b008400f920e8447025c2c985890b020ccc18f80010446052401483e08c9b1c7c38d85930b120ccc198880d0002088c1f080290c9a0ea40138c4d177e021402a890284471c6c38f872117b600b4022803f02362bd448187690446108c03d87318e621d42406c71b0e3e1c845ed87110b26163c2c4858107262e84262841f0ede0f84016801f242210242a88bbe8edf1c7c38d858f0b260e4c5d080290c9a332c666836d17e91cde39a880c8c9b038438f871b06660eac0138bd7241e039c53f45458b261624199832700862f941f0430b8e3e1c6c0a98155140e25f405680ab17ce19345a442c79186115c38f871b0b260ccc19883db06920c2c163815502ae25f4481800f01110b1e38f871b0616115c1a488c307b60f2429280970b26163c2c08333065a0c9c163856b097a13245e8897d22fa038425891c7001e114c48180ff242a040c0128a7f140e2e0c20482e70592045c5df876300aa1cdc3b7814087e722143b742c78e3e1c6c185872117b6230c1e483370a4a1c442c98581058e0fcc2a28b8b0af11516461833707920c2c1638ba90e3e1c6c2c985810a8a2f5c07f8a7f0aa2101c5df45458e3e1c6c2c985810a8a151c5df8a7f00d610225d4c525012e1c7c38d87110b1216045d48bd70a2a146421c86b508c21b9c91c87fc97531c7c38d858106660c7c2a3814914fd2e2e20b8423177e240c032840887e7149404b871f0e361c442c785890b02204c39687fb10ee118437384390d6a144c5eb843b09622f42163c71f0e360c9c16482bd058e281c5c18af501ee47aa185c45711860f6c1e483370762149404b871f0e3a1c4432384c708ca1fec3fe872d0e5e204c43d86e90dc60c2c16482c70cbe1c446b28d731882177c1f983a10e471fa4391873d00750fce1f683f30af12d9606a884b02352166435885882cb44e4461820b16ca179c914816496d706940b94b6588ee35f2575c32d063e09b254ec7df06e62a722f3c7210e3a1c6c2f38aeb17b92d4e11d866096a316cc5614aa98b5e2aa2056c71f0e3a02b40558662968b001c6074b3f8e3a1c6c38f8bdf0e422f742c9858f07362e8c2d68005181d19ce38f871d0e362f7c3398bd2963b1c7438d8581063e0ccc0a68a810e3e2f7c38885930b1e0e446378d4f1abe32c45d1813b06d215e435291f110292bae2f58af695af08542078aab967a18445e045e78e421c6c2f34a9d86da357a4afc7210e3e173c38d8bdb12f62b0c5cf85b30012303a2f3c5e70bda2bca105c7210e3a1c6c5d58baf1186082c4af85e902ca2baa518c71f0e3a44e4058866093c7120c89c495f918634fa475c38f068d1efe10588c30e361c745d7872117560cc419381f715d617a469f478d8006303a121c12d18dd082e38d820b15560cc4196831f048616842ce820f04de2c7404c817919ed0b0e8a2859a84871c7c38d8bad0e422eac518820b841600b40b0871b0e3e2eb438e8baf0e422eac388878d1716132c20f85ad0f7e2bac0b78b450c920b0c14286a50486217a3dfc2230bd20b1c0ef862523721e823c6c20b005a058438d871d175e1c845d587bf0002004447581570452108c03d874d0e5a1e843c68b4502de2bac2f482c703bd1e3638d87bf0026257c00888eb0e3e2eb438e8baf0c921e323dfc20b11861c6c38f8bad0e3a2ebc3908bab0b1e0ccc19687bf0c92191c5a28ba902de2bac2f48c1114a602c44f14a538b260ccc19884c1009d1efe105871b0b260ccc19887bf098223aa4f1c0df1926362c4af47bf8416230c38d871d175e1c845d5858906660c9c03887bf02de2bac02785e90042362412881248f7f1c8438d8bab084608a40ab820b005a058438f8bad0e3a2ebc388858f06660cb45a282c3050a1e344af80df012e091c3d387a90e5a1cbc3a687bf0ece01dc18a8a53244a278a529c0510e3e1c7438d8333023a02b4907866314a604cc66e478d8e36082c2c48333064e1e3404b80a313c62196010812484871cb43d382428f1b1c7c38d8bad099e0a1438e8baf05861c845d584230452055c105802d02c21c442c08333063e091c3d3872d0e9a1d643df807701a20c540288139029a294a105c16111861c7c38d8bad0e3a2ebc3908bab0b1e1624199832d064e082c2d685af17162aac3c688eb10ca055c54e816f168a0b0c56b812913c62cfc06f895f0146187c6494b3f850a0004009895f099e028c06a824723ca1d6256bc71f0e362eb4142871d175e0b0c3908bab0b5e2aac2d68b8b1186))) (q (q (ReplayFast.packedGroup 6 0x17941f281db0415091e0a984f48237026419c871d0e361c845ee82c90a5a054c5de871f17b61c442c9858f0b120ccc198832d064e036c5a880af012e2d1c08b87670ed61cbc39987a910fe091c37481610bca07dc08d409986722ef4390871b0b26163c2c4858106660cb418f80e1029229f40738bd50a2a02644bd80db16a245ac23a8c411aa635cc1f083b704151a3e19c871d0e361c845ee82c90a5a1c7c5ed87110b1e16242c08333065a0c7c32384c70d1e03840a48a7d01ce2f5428c85150d6a10e4372887b0e5e1ff43d384628d1f1c6c38f872117b6131c38e8bdd0c8e0ce4164852d02a62ef438885930b1e1624199832d0d1e25ec06d8097022e1d9c3b5872f0e661ff443f84650dd20cdc1f0820b02ca0ef4620468f898e054c14580a509eb03544258116867300a419c444d84da169413843398e421c7438d858106660c7c0a48a7d06722f54073844d0da2338a226c71d0e361c845ee8327063e1ad435e82b317010ce638e871b0e422f74164852d02a62ef438885930b1e1624199832d09ea11344bd80db012e2d4408b8cdd0ed60594399887f0dd20ce457a444d80c21c6c390831f0b020ccc0a480bd14f9026638d8721063e16040308333029229f42c780c1017e2f3c04c844d0d1e12ca3f9c327066207b4390871d0416181c2f38cec89eb02440304339859214b438885890b0218fc5eb8b4880c31c6c3908bbd06620c9c030833903da2bca19cc71d0e361c845ee852d02a62fd43968765065a0184388871f17b621dc3f985e512fa2d1c19382c90dd218fc12e8097140e0ce45de859306660cc40e4802f120213d404247f3977a3084659871b0e422ef4193833100c207dc57981d919350ce60308bbd0e421c6c198832704160ce40fb8af30bce00d461f433980c21c743908bbd11b1018638e8721067217fc390871b0e3a2f7438f8bdb05922fd439688770a5a1c4419c85e50dd2191c5e486e70d6a18fc030876502a6163c2c48327063e0d0c24580970562045c5c082a719410ce60308bf50e5a1fec38e871b0e422f742968bbd0e3e2f6c2c9858f0b120ccc196833907d20cdc1a18bc90c8e131c23287a7812e029406d897a8673082c5de8c2103b72ef4390871b06620c9c01a81f315e501865fa872d10ee1c7438d872117ba0b242968bbd0e3e2f6c38885930b122e7c0308bc90c8e1ba42f2834907d2082c19c85e71aa6198c0b781da8f4317942c9858906620c9c01481f302370f942f3820a80c31c6c3908061012e076c08d8b47014648744bd41db8e421c6c38f8bdb0ede173c658411b80c2025c08d816117ea1cb443b87a10e3a1c6c3908bdd059214b45de871102de069457981db0f4e18fc37485e709ea1efa3d3c58f0b12122c27a834683b71c7438d872117ba0b245de859306660cc40428901005e088461581db175a306a27ac71d0e422ef42c98589004e18041f24061823605845fa872d0f4e1d9438e871b0e422f74164852d02a62ef438f8bdb0b260ccc1988327063e281c08b80e1048e2d1c27a8901010a01841578be714f913d6390871b00e200bc1e08af2848f19241428246878305bc5b3801c82372fd439687650e3a1c6c3908bdd0a5a054c5de871f17b6164c1998331011224046088bc909ea18fc3248b470236281c0178af302de0f045cf895f015e325a1e0cbbd0e361c842c9833106660224480871d17ba14b40a98bf50e5a1d9427a863f0e3e2f6c3248b470236281c01887bf18222f242c78c0718fd046e390871b18222f242c9833106662ef404489010fe61d9438e8bdd0a5a163c2c4832d012e046c06f848b12f60cdc1a1820b0062107465383c089eb1c8438d8bf50e5a30445e4859306620ccc5de8089120221dc3b2871d17ba0b2429687110b1e0cb437286e90bca13d404b80df12f6028c5a3811b180e0e6c1a1820b0062329e2f38be902de000c561411b8e361c84199832d0b1e025c06f897b01462d1c2c98331177a02244808b9f12be046c0b7802f15e513d635a871b0e42164c1988333177a0224480871d17ba0b2429681530b1216045038117006203843df83e906862e7c64b848308ea145c6bf84f517a9325e38d87210b260cc41998bbd011224042c7832d01be2fbc002897a98231c6c390859306620ccc5de8089120221dc3fd87650e3a2f74164852d02a61c7c5ed87110b12191c26386e90bca3044503846500620cdc1f487be98231c8438d858f06660cb404b80a51821046e38d87210b260cc41998bbd0112240438e8bdd059214b40a9858f065a046c5f48097000a304606f897a980f1c6c390859306620ccc5de808912022fd439687650e3a2f74164852d02a6301c1a1820b0062329c08c4c078b26163c2cf839297eb1c7438d872117ba0b240a98bbd0e3e2f6c38885930b1e162419983310eb2217c5fa8b47180e25ec267828b01a603440008097014a02245e48901000600145618b9f192e05840b78af3005e332c1cd8c110915332e11083370686082c20e91e6992f1c44198832d064e09740df8c118c7e16ac3524c078e361c845fa8b470e3e1c742c78333065a036c5a880af0cbe32da5fac71b0e3e1c845ed875917ea25ec90e871d0e361c845ee871f17b6192411d8bbd196e198c0b28c0389062d125fac28502a6133c05180d097cf03945c04be5992e32523c8c75d109a) (ReplayFast.packedGroup 6 0x11c388800f002624145638229084616bc6bd8d5f0bce1a7c430865f10c60d0c3a78baf006201ea2f3c71d0e36163c2c0866b092e12bc5e941fd883e16b4265866882cb1c7c38e8b52822b179c8d691750e3a1c6c2f3816513c607f4010802d012e16242c08a310046203401f8a090a2a2a04482811517b11a3e5b6869100d9179e2f381650b26162489c84830c8f0f841efc71d0e360ccc2c48581064e0c7c01383ab00520abc0a58127170a0f7c50445e7808a059227ac5930b02103208ac047084608a40ab871d0e36164c2c0852101ce0454668876510f21d3403b83fd00a210345e044b394fe2e8a19cc52d140e01d437440998e421c7404c820a848f0e0c1a341fd8b26162425983e880db1c7438d867300da2f4a067c52d05921ba408b807590fe206c3b5406d818632ea035c06b14022744079899480d7091c52180e716fd01a661e8cd702123242032ccc71a8e0a9c68840618c7e1c6c2c4833306620c9c18f8075024e033c013806103e60abc2f3864700d6167c036822300d2019450089d1132a03cc6634065864e0c7c15785e70c8e1c6c1ef8b7f148601940738bd719ae07f419c406d864e0c7c15780470e3601b40a0c61116e901b62c483270666049c27a871b008e331c0768611177101ae193831f055e009c2f3864700a21c7438d806b00da088c0a08a09132a28044e886bd0c9303cc67146478e3a1c6c36b45e78e3a1c6c2c485810da614620a0c327063e0abc2f283df02a61c7438d8711170a2dfc521852d05921ba42a382f101ce22040a087350ee90f7e38d8247198d019638d8b7f1486039c6688cd309e2338a030c0cf00ea009c0308589064e0ccc093871b0b2612cc1f2820b0176179c1ef806500c626f427ac0470e3618444f644b38e421c7430040cf8b120c9c1998075024e1c8438e859306620c7c04280cf005602ec1d4821309ea180425944f58b120c9c1998127008e1c7438d84f5141217a44d644f58666164c1988085008e1c7438d84f50bd2241459e8bc1005e015c60d44f5808e1c6c577861115a912ce198831f0426164c19980850e36349461f8c71040e235c4de802f15a902ee390871d0416181c2f380ba87bf336461f810919250f068df86248673011c38f871b170616bc550424781da039453d41fd8b2616241f0824702de07f2123c331064e25340fb40cf819e07f2111c71b044626f208dc2a70389033e198831f064e07cc03a802b0e421c742ff83a90e360eac0f682af0dae09448ee80cf0b4e2baa067c589064e0ccc0938331065a0c7c109818b019e046c11191ab1982042463e42238e3a1c6c59e8b37244e2c3a0edc0ed19c5046e38d8c1b185630bc6218c2304020a9c58740758e421c742c9858906660cc419387a1005200940428061025201d410585ff0175033e023871b13da18444de40bb8e360cc41938c3f03e602b605688b5006a2322056c031006626b203ac589066600a42c98331004a0214390871f0e3a0f9489c92010c021984198832703da47746ab83c10f1a011c38f871b1742240c53f8ac480c3164c2c4816513c60f82023c7210e36164c2c4833306620c9c5de8047140a04a4093806100ea02b40b280bb004a2d140428383002d02ee1938bbd0b120ccc38d8721008e2814094807502ca049c38e8bdd0b261e840148b4507ca120c1118bc880c301d40308bbd0e361c840238a05064e162419981290e3a1c7c05d8c030cc502ee38d8721008e28141938bbd0b120ccc09480b1227101d603a8d4280c30c9c5de858906661c6c3908047140a04a40b280751882164c198806080eb0c9c5de858906661c6c3908047140a04a438e8bdd0e3e2f6c32386491715018604489010b120c9c0238a05024e287460a4047977a1c7438d872117ba1c7c5ed859306660cc41968327063e0184023808923b624044bd8075041600c45f480cf000630745618165188219245a391dd0133181c2f38c3e80eb1c6c38f872117b60cc418f8327065a011c8ed897b0516133c2c98333177a022448083390e3a2f74164852d00ea02ec323864917922d1c04c9201173e257c0028be9048e00bc04b83df15e502ee03a8593177a0ce42c483e50bca1c6c38f872117b60cc418f8327065a018402391db12f60a2c267833301122404083871d17ba1c4460a8d8f1882033c00280030b5600bc64a8b9f15862bcc900864d017501d62c98bbd067216241f083e50bca1c6c38f872117b60cc418f8327065a018402391db12f60a2c26783330112240438e8bdd059214b40a987110b1e160431f8bd70dd221dc396881310be1a8433584b3179e126c24e8c3b181601d42bc40478672018438e871b0e422f74164852d177a1c7c5ed87110b261624196831f00021a3c5e48099023625ec267828b048e13d431f81db0f7e48041f28b9f0bca011c3748d8f10ee1dbc396885f0d4219ac0c3827483b7054c38e871b0e422f7429682c900021a3c5e4809903b604645de8331064e00d457981f30e421c741d885fe89eb1c7438d872117ba14b416480010d1e2f2404c811b12f61c7c5ed84cf0516091c04b80a3168e0cb4193825683b71c6c39080010d1e2f2408d897b0e3a2f7429682c901321c7c5ed84cf0516091c0518b47012e0cb4193922d0ed61ccc43f871b0e421c745ee852d05922ef438886e9186e2ef419c85890b26)) (q (ReplayFast.packedGroup 6 0x6941f48d07015231d21f4c71b0e3a019c38f8bdf008e0dec2d78ac7002625fc0d2890502ae12c41c180490922000401f809706620c7c34e869b01aa1d6c431874f00f2085459e8209040e33ca1efc289033d0dee2588067070a169c08acc6f0e3a1c6c198831f0229019e258871d0e361c7c5ef804706620c7c5d185ad0b3e31bc0338019034a045668180a984120f7a033c3330b260cc404284b10b3e011c38e871b0e3e2f7c5d185ad048632c201fc1610962018438e871b0e3e2f7c02383330b260cc40548905010e021408a8ba30b5a019c01f859f07d100fe01f8346822b018438e871b0e3e2f7c0238383070a00441f48ac70b5e3612054c4b100c21c7438d871f17be011c199858f0b120c9c1bd81150252282422e8383070a122c1f48bcb1b0a325462080a90b5e00bc5a58ac702de2bda22ec71d0e360c9c2c4833306f604540948a090002011c211807109620d3438f8bdf0e222e8c00c85ad099606cc03483790fca206c3d0884f246904560008047084608a40ab84b1069a1c7438d871f17be00b403d87550ea21f24426881d0fce1d7408a8ba30b5a132c1bc4115800212c4030871d0e361c7c5ef80470e220ccc2c785890b020c7c1c1838509162f2c26384af07d231d46c28d530b5e11745638579002625fc145811501a50fa638e871b0e3e2f7c03084af07d2353c34a85a31aa912be2d18be486f72ef438d871d06660cb42c780df12fe05842588061008e16241938129095e282405280a317962d2c245837b005e00c457b8baf02de0d0c563859f09650dee19b871d0e361c7c5ef8047065a0c7c5f4837b00062e8c563834323be0262258c331063e164c2c0840f042609ba257cc1d17de01cc622437b899e108c11481570b5a001403d837b09131d543e487e68837018438e871b066616241968327012e04a412e8a0901462d2a024c00100c21c7438d871f17be011c19985930b1e162419885710ade108c20d8905175e0214008800f009601240168ac712fe2bdc5048289058a2d940528488893b324412e823f16951246023871d0e36089c1148ac7002224121f4c0610e3a1c6c2c78589066e117c1f44489812e0fa62458bca87bf085459e426f8e3a1c6c5e084af008d083640d875282cb08a42118076822b053409d8a8080c3018438e871b0b1e1604196831f04de16842488385022a25fc2ce8164822b1c7438d8327022a1624199820d025228240a9806104de12441c780010b561c7c5ef8593001e004c4828ac70cbe0a241f48031175e0f7c90043e9808e108c11487110b261624198832700f61d4c40d8793109e067c91a81610bca07dc1f48098841b018413784910b4200042d5871d0e361c7c5ef804706620c7c016848912fe003c0098905158e055c1148423051201ec3a9881b003e1e4c106819d23562cf2244c02d04de000403085ab0c7e1c7438d871f17be011c38881550516133c352886110c61d3c24e84891209127638e871b0e3e2f7c267828b04de00040aa863f00c216ac38886a510ce206c3af80d309220e14199858f0b020c7c03e814d1502167406084b717a51246030826f0b42045438e871b008e164c2c08331063e167c248921d002e01f456b4491822a1c7438d849100c209bc390871f0b9e06cc38e86610e362e8c000863f17be011c38883330b26162419880cd0516005c0fe8085066e009c8ee83e10fe62bda137c71d0e360ccc19681150b1e037c4bf80610b020c7c2ce859f0b4205961378b6d096e01b2030c327022a1624199806110ca04a2089c9050a8a2b1a030c71b0e3a045419985930b1e0cc419681650226037c1cd897f17462cfc3ef890509820182089c1650e361c7450481530c7e1c7c5ef80470e22164c2c7832d063e000424e828b099e044c2d685af17462b1c1c8801100c224140168229084601ec3a9875110362134433875d0d42034c335880d1502030405f8bd316da44ac13a8183155512be3088b3c82271c7438d871f17be1274267828b000228240a9863f0e221a94433881b0ebe034c08982438e3a1c6c4068021003e2a041218cd682271c7438d871f17be12741458a0902a618fc08a81651a9e32442c9858f00c201a461e83911abe044c5d18367004a2c7224ec71d0e360454248c3330b1e0cb424e41658e361c7408a863f0e3e2f7c02387110666163c196833702ca2e8c248800103fa0a2c24ec0db12fd1246023871d0e361c7c5ef85ad0666164c2c78331065a037c607897f000a2a7448241658e361c740b28b4b1412045438f8bdf008e0ccc2c9858f065a124406f839912fe018424e8a530c9a2b1c2a2803d1209127638f871d245d124638e871b0e3e2f7c248828905162b1c009897e89230e0c0008bd7022a18fc38e871b0e3e2f7c02387110b1e1604334897f099e12442d78ac700222414114842309621a8433584af17a612745d783431796029464785e7191912760a9852b006201ec3aa87510f92213440e875d0af2127406944b1808e108c114871d0e361c7c5ef84cf02a62184433886310361d3c3af807b01aa00c40528baf06862f2a248c71d0e361c7c5ef866912fe133c1c1800117ae054c08a863f008e1c442c78581192235ec35280a510c2219c5e5886310360d0c40a875f175e034c20d852b092212c45e94669870600045eb81530c7e1c7438d871f17be) (q (ReplayFast.packedGroup 6 0xec40e4832d0bc60c7c22e81f9041e070c2d385a50f3a1e6c407885b0fde208c1d183a1083613dc6b4445d8b1200942c08327063e0ad419981270e421c7419881f30bfe0ec40e4832d0bc611743f787e9101e21a43ce873d038a052403780710072308c1538c4288bb0e742c485810a32178c1d183a103b7076c3098611008d076e39082230c1a2c2c4dc86c303b5106e6718ce109e245246698bd719b9082e2c985890e421c7430083e50b02306c6358c5518e2169c1dd840d18ce0fd410542158e360cc418f8c4d18f60fd427b8c670b4e168c10a8c790df6011c3088b3687d3310c390871d0b26162430083e51b1a0eec105437b8e421c6c5308a5b0c1e288a196c7210e3a0cc4193832d177a0dec69285ff0c020f241d881ed1a3a176c1ef8c5900560ff41d087ed10b6208c1cb8d29234e349c5eb92291a3e023c64043978e3a1c6c36981030da10e562cd914506a90dee5de832d06f60cc419385e503e630bc2c985890b0234741f283bb068e0e54105835d080d082e10587210e3a0dd45d24395872a0fd4691859f1a310dd63068ae50bd22e9a196cbbd06ea348c68987210e3a164c2c48331065a0c9c18f8c2f06f634741f083b70bfe34940f983970b4e33c4107861f163646ac1efc02522f90e5e6918d130e421c742c9858f1a320e441b58b8915c617a45c343958e421c742ff8d2504160cc418f861f07ea184c68c8b1b0b4e083a1c2ca2111bd0dd66898331063e167c2d0820f1a322ef461783751a3a0dee014917c86eb1c842c985890b020e741fa83b7080e0f845d2820b0c1e2c621adc153014a0a1c06a430b8e32089c2d88624858f08cc04242898bb618641d08285a2c2210a137c5590e1d021e21a8239010d09761ca858d072d090e21585310b2d08f621980848277197429c86f282731c7414b86590d5d04a60ad8128822b08cc0f9411385921b9a06ec567060a167438740a98af615fc1f240a78af20c2c0a14099827e13e439b877480db17f41a5406988ee114a008c579058e0342007c011003e003a008c5890b260044323800f0e3a1c6c199858906620c9c5d788c303e62bdc04c80351412009409340678bfe07ca030c02707c100fe2c9858906620c9c0f983e501750046023871b0e3a164c198800f0022009c2cf8581063e168410784071555004601f800f00a21c7438d871f17be011c19985930b1e1624193801f004a049c50481531a7a16b42d78ba3158e0e6400880010922004c482897f08460a2c26780790ea221343ae80d5014a028c20d8bcb16960d0c0b780ba807f0cdc007871d0e361c7c5ef80470e220ccc2c48581064e0d3401f8ba3083e16b4265837517c61f843f18863109a20543ff801f187a00940138cd7024e35bc5048069022204242bc84ef17b2145421c847508c22f2a01fc71d0e361c7c5ef804706620cb41c18d3d0b5e2b1c2d381bc801f003c25880610e3a1c6c38f8bdf0b4602a401f40498efe0cfa007c4b10666163c1968067001e0e1406e871d0e3625fc38d871d0b260cc419984b100ce003c1c28087120a1604196831f029a2a040298055167a2f041ad8bd30b3a03040368bf316da000c13a8183158d003e033800f0962018438e871b0e3e2f7c023858f0b120cc41968327009209741378b4b0b5e2b1c0df838300263224245897f014e2f2a024c067001e12c438e871b0e3e2f7c02383330b020cc4196831f009216bc56381bf0022004c482897f029a2a040298055167a2f04896835b0d1d012604b80670e3a1c6c199858f065a01244bf811301b9012638e871b0e3e2f7c26780488227019c00784b10e3a1c6c39083330b2616242c08331064e0c7c1c1814d19622a040968cd7048600a43d081ed07c2181c6c040498962044c000838300920452089c00f0e3a1c6c38f8bdf008e0ccc2c98331065a021c0df8112822b1c7438d871f17be0a2c0308d85001e33ac5f183650962011c3888c0f01aa12441c1875f1a9e206c4338793109e1a8c3128633022a46440bb8827103e067440788690fa21ddc19e85eb02cd019e00784b1069a1c7438d871f17be011c5d1841f0b5a132c03383790fc621343ae80a917c609bc04b813912fe0a2c06a41398e361c7409c8b4b001e011c38f8bdf174616b403380a904de2f8c20f84cb09620d341bc87e110c6205438883330b020c7c05780ab029a32c45e58a09150204ec29385788273019c023871d0e361c7c5ef8ba30b5a02a40078be300c23614675841f099612c41a683790fca206c3e287110666164c2c08331063e0a1411e814d1962090c5408139010a0c54114890484df01846c28ceb0e3a1c6c1968327093902a62cf84b080cf1c7438d8ba30666164c2c78331065a00040438905000a03744bf403f98ea31bc34a8c78801f019c38d871d0b260cc4199800f010e24140ab803f012e12c41a6858f0b020cb418f80dd029a25fc540800500062e8c56380a906b62f041378055189202fc8f98b6c81531c7438d871f17be133c1458061065a0c7c5e980c10a9a32dc0688757110a2014251866b0d2a19cc6588b6d0b4209d2033c331001e0c7c1098bed0e361c7459e820717f9003e01f809702c21c7438d871f17be011c0008067092202a4008800f158e25fc2d7828907be0554267879101a902a6030871d0e361c7c5ef804706620c7c1bd85af158e) (ReplayFast.packedGroup 6 0x36a37bc71d0ded1ace38f86b28e1f1c6c38746b18e3e1ac2357c71f0d5d051e0ac8146829705640a5470d8e361c32385c71b0e151c2638d87088deb1c7437a46f38e3a1bca378c71d0de1021e0af80868e930b648f54747833a0c543e0873d90c61e3a39bc6dd0db11cd618a857923ea1f1a399c1d306f51cbe0498f7c8e5b1ef418a4711862a1f243e346d7832a05fa366c5df0bc2174c84746a58bba174485046a38d4643b431e90d68d4718ec31c90d88823166c89a883e881708241039040842f10442bf840a8423084418d82168d430ed419e469f8bb60e82326c64d08a91a760968a228d370d54347d1430ef10dee1bd81668ce7207c2cd46478e520e94272864708a919a62ed91688c9b13948b446498d9a21c43f74647891a451a2f3d15d0749164e1b5858fa46e0d522c4d233067916061b5856f88b20cfa2a2c7bb0e9513d63a3818089df203c3a444cb893e0d62260ca5d00a623c2259c66f0cf62d5a258c6950cfd12be2ed83a4893b210442e4491908221ba1f4c35907bf450c3cc43a9876a45c21cbc16b06f7166c90f877686eb174407e433386b21864198c32d0fb1076e0ed87d8865b216c41f432790d21ddc0b342238bb218e437d8222863f1f2c1a042238d9a44f4436420b8bb2451a0b6c19502d9076e42d883f0c3507062ee913682831f6c1ac413d8f3e1b343dd8872820720848a440fd904a166a05dd18302fd02b6435883c80cf46640c040659052166a023c8210b3500fe2f191cc801f003c1cb917c801f0cc40568051063e084c01f832d0e421c742c98589008e00840148c3909ea081c007860107ca35c48d481d70415003e196803f008e00a42ee80ad040e35e402884f506620ccc2c98021010a0c7c10987210e3a1c6c2c48581064e07240f981c30bfe1e643cd83e110d6216c3eb882300ca019c6bb86fb1652235c007805501fa28b2033c0ad065a00fc103805109ea0cc418f82130e421c7c2ce85a31ade356c1ff8355164616b4592400f8e36003c59b86bd161d01960148d790b1216042898bd7234e35ca023c331015a014418f8213065a1c8438e83330b2616242c08327056a019c300804700460214093813d081e0ea41d685a70176040c1038065028104f62c483270666008c09380510662164c042831f056a084c390871d027a0eac10381db0446082c46789b1160e07040178c42827b16241938333024e01441988593010a0c7c90782130e421c7405d8207041608545918b27119e04f44d842158c1a234c02a8a2884172b443068acc808f1c8438e80670c020c9c18f82b5066202b40288213007e0cb466884f51af200ac6b88207008e0a9c56980431609019e05680510e421c741988327041613d401183a900cd082e1058327063e0ad419980ad00a2483c19882130e3a16241ba8023024e0f7c11181db06f62c9c5908215160d076e111872103b6183459a43df815a081c1964375864e0c7c15a8331015a0144109803f065a00ac020804684171c8438e85890b020cc419385190756008c0334141961626bc586813d1195040e1998051241e040c1008acb159e28545648ad301e63362081c71d1a16082c660403f815a0144196871d0e360cc418f839d0282084c1ba8021072e00fc08184af040e0fa45948b270d6e2c82081c375004202b419685e30e421c741988327039207cc2ff83b1095e12441d0403f815a014419883330b260dd40108085072e0c7c1ce821302820cb4390871d064e4854081849d0c0200fc25784b107d20f7c0e0c1c10d722c9a258c72115da183c56644af87fa02b224ec37509ca0084056832d0bc61c8438e8331064e07240f985ff07620e8c248c7ef101e1e74230c20703850dd60568141065a178c38e871b06ea1b4c368829f09ca0ff41d287ef101e1e7422ec207038d0dd61988051063e084c19382b506ea0ff41efc207160d0dd61ce85890b0214641998051241e1c7438d820707fa0dec5948b271642085635c8648815b0f7c0568141065a1c8438e871b0666164c2c48331064e0c7c635802300520ea41d680851836049c62685ff0da207cc6388c7b056a02ec0eb820b854e085435b8ade82830e741ef84f4815b0f7c056404799a235e415385890b02146438e80470df635dc2d28cff04062c2435b8b0c808f1c6c0238141044502b6105832d0e421c7438d83330b2616241988327063e084c63580230052021460d812708ba180463881d7015a118436883ab01760dd45744461989a1c6c193831f18f60ad41538ac915c2184c56d40ad8e421c6c0568ad30c26183c576445d80523134199920f0b120c9c0118127065a1774390871d0e360cc418f81c903e617fc1e483b10756318c3688c7b056a0a9c03581c50df61e7463c880f0b3a168c3e88c6f18ce106e1b5833c84170f7c105421595ba1ae4578420b8e3a106c196871b06620c9c18f8213041600848c6832d08360cc41ce831f0426082c0108c4d0b121604193821484171c8438e860118e20e742c9858904160f9460d820303ae0eec565441b8e3a1c6c193831f083600848c6841b003e0084626839d065a16242c08327063e085615a851918f6085415384f716e5106e0e4832d0bc61c8438e871b06620c9c0f985ff0762318420d86d30da20a7c27291b10389106e012839d0b261624390871d06620c9c0f985ff07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f22430c6db0db2114c23684730dee0c5c387855f08a9217e27e85030b2d216e00f885a90bb416c420c381068d20fe36c86f7062e1c3a40fc2650dad204683087d11bbd203627e846d08a51f9e23984508f93139422a47b5a276166c8c98255102110fe21f83408e6f024c7b6448f8b360fdc0a0420587ea29aa0e6c205039a1f242cd87db10aa40920e6c5a703990ece0c6872c86ef1f6c1ab4205839a16840e9859b22c244ec3b5913f0386212c0e281fb040a46f41bb867322ee169c0b3816b031a0a0415b83b3091d19fe0498eae891f166c04a81d322c244ec3b5913f0386212c0e2829f03f219cc8bb804710b2450c0c5825f0cfe21543f38fea87670ecc1dc8497091e126c65587348e5b187c2dc462181263e821b8c37123dd124e35785ce84c713bc3ce4261871e0d22120c0931f45075604a8fea839b090424986210e6e1ad410187b5012a011c2cd913b015a21648b0913f0ed60e8c1d081c3038e13940e681d703aa0a7c24287190c1a1a04131826105521ec43968cbd004230923dac49b107e166a120c6210d6a124c39b83b504820ed424d8f7e8e6f074c37f8621a022124c0e9859b2276458489f876b0386212c1da904889d71d0c3e944938d6a13ac39b84930c421ed410180470b3644c48b083a107ea20f47c047b5866e0902310c4930f9117be30f80470b3644ec0569161227e1dac30b83a3038e17bc37c84e5053e1b7436a419b808e44ec3b380ad227e1dac0cd45738e56070a273c3830691124e2498203066e1ad4023859b227602b442c9161227e1dac0e3829f04820e841d184e5090a187c306868104ca167c7c244858bde185c36e86f90da90906101913b227e070c0ea81cd038e166c3fc80950ce61d9402380ad22620ee42f585ed0c32121430b839f0e26112c047878303020aa413d86710f721ed43d8880123b21cb412085730ca21192249c203008e166c89d9131015a458489f81c3039a07542cf8493091e203438c861f0c4217ac67484e70745203630b867b03011cde0e986ffa27644fc8c246998326059a294c2c310a913ae39b901086ef13ac1fc83a48337187c1bb8485039a07541dc819a890b081437f861686ef187c0e281c30be217cc17281fb0a520af40cdc3b30e6a15e434c84850b6a16dc0cd83768e6f20342cd913b22c244fc3b58737103e074c89d913f03861dac2cd91610e6e0ec404a867322ee167c1238841040e0094412485b9cce1f446cd485386ca0d4240fc3b1103e214a42ac3f506b1214e2cd87f9008e450c225839f06b2412a426c3f506a1212e1d086110be520360e984970b3644ec8b0913f0ed6070c406873710963994205801f1da5212e1d881d3227644fc0e2867322ee1dac0238767048e212a39bc1d30e6d212e2cf81d30926123c35a83b107720ecc42587d120a1212e8de8de117ee187c3ad83470be20cec1b282bd0dca1a542da482583a63b64412861f048e0ec42f948419fa61f446e248259db21f446d344e789ce20940c0483fa2c23dfc1da8445074520f61328180906f024c7c4482d89ca0e92415d133038520a6154813f0ee61ee2413c2010301209613182610e69208e0478e3690430b0c1ab481f88ae0d2a40ec3b514d51a863e586a09037461c0e14817a2ae0e8240ac36508ae0d22409d13b040244fc0e14811868210fc1d1480f9d1e007c784480d83ae0eec39bc73709ca0e8a403c201038520161b783568e6f07142fa829f0e6d1ffe0e487ff031a05c23ffc3b10bd60d1c1b285b88ffb0dcc6e547fb8d2a194a3f9c3f722be0e823f6c2ab0fd91fbe12591d08fdb0ab419a47e78776008474747e589c602da3f1c24d02e91f862a082dd02511f7e0498f7887b30f641a547d780e600e23e8c1d30f8919fe340867f0df21b4c0b386dd0b5e17c23e4c49709363e023e3c08f1e8d1f160cc8166843f087c5df47c385b61bda3e0d18702cd1efe1da87bda2ca0e823ddc695008e216433f47b381263dba3d7c2cd03e51ea60eb83bb0be91e9e1d087a186ca1e7e1d883468f370eec1d0479387ee0d6238dc11d01711c5e241834a8133054404c42158c26085219cc153067107f638b81fc81bb1c6c06e40cf82a6033a3c8c91d23fd1e3e0a991c286b713241ad41138e2a044a38fc71f23c104660a98118822f054c08b47018e261c0203dc15700f501de0ab80768c4b1c6431240d582aa0352068c15501a1034e0aa80d28dcb1c5437246e98e2a1ba2371c7150dc51b9e38a86e68edb1f243b6478d90361f923b9c81b0ee51d0e3dd87428e83203c3a0473b901e1cea3bfc863100d1dde43187ae8eeb21e43d9476f908221523b5c85b106d1cfe42d873e8ecf21ac416473990d61ce23b2c86910a51d7e434882a8b37209c2cd4579902e15e23aec8150af11d6e40985788eab20442bc43158f8a0c523a9c7c306291c7637d85d90c3504fe0a8813e80f3055c03c414382a2050a352c5d90d490c2e20f830a84df1c6c137413b8e3a04ea163c15f058d08f60af823c82cb055c0b247518e3248d226cc4d924091d3e0ad92148e9b10ac90047218e3a475a044c15f0111020e0af80828103057c040412582b60492042c15f0109048e0ad8122824f056c093414d82b205320a4c159029118be390862e8c5b1c84316462b8e4218aa314c7210c511d2e2f183a281bf057406f40db82ba) (ReplayFast.packedGroup 6 0x17f437a4b5389c60a7406f4b5189c6036a5a5c50b08a5216e1ed834688e311c405c80b5052a471a007c00f10b5217e007885e8fdb003c3f64243801e090a2cbc00f0b2d0cd6007833484b70a9c79e425984b60c8412c4b498cf6186a1efc3df06a92c164ff8a78939f039c4e744118822186a42bc25510ad0f2e1e588ea95b3154c17a920c94372c140234913931e02fc489490b930a030448549e193c229440728b7093572b644d580e51431285e4c08a1b01da285a3b4c7310ed12d1e0cb817c968b0a9c0e34aa187ea2a82463ca0f155e01544634b3fa262460259bc6390b3527fe5be80e513fd2cd641a87e89643008415a4b1d876e29aa38ec71d0c72104258dc5b102cd2c661b58394961f1dac2f94b0da3064602585c4ef00bd2c1e09681c704c6017a521c6b714852c163b3872c95ef0ff45354af587ee2a82579c3b115412bc623a845095df05bc3304aed834a006a575c7650ce52ba60b781ee95cb06540be4ae3834a05c2570c5a1041d2b7e11f816895b7074490c41cd8bc60732419c78b10652b5e2ed916e839b07341d0467d8d2a19f256ac5dd03852b4e3ed8354827b04f40e344b18c6612c2568c20902f92b3631b845908951f063e081c495970cec3ad4ac98f960cfa562d1510f391826304859a9557011c3b385ba954346741d0482b876229aa1bdc1d106f51d76415817c8af30dac2bc4589a4660d522bcc58906a90c3e0ab85790eba1cc45e88079061e035254ec123024e0b5405b4a7f8a760b3c0934a5d85b207ca52dc47914a70dfc1a44a318c3e17cc514c76b2275287634a85b684ef44ec89f9193065a09da425c2031095281e24b835894030fd41d047278e4e1f624f6c7430fe1278e75d89d1812a3bca4d7ce49012a39f24d6c33b23f925f630f85b50cde18524afc32d232644fc1fe820704ef09dc0e1488588ae22124a6c201109524761d180ed0075241602b807892071234480c45708a117b60e4817504760ec42f688f1869621de22b865490e3143c22a486b87d60d62430c0911f1521761da887090b70b4c115833490b31a54328484ba276011c89f9131104b070c0e4915302e120461dd83b51ced203e89d859b23261f6c3d34787893a1e1a3cfc3f707411a5e1b68dcc8c53125c1ab4617852606f22f7c24902e515ce0d8824b849605ca242c7e922aa452a1fcc42f058d0e7e0478f4c83fb075c01c41cd8ae61fc20cdd13b065a464c89f819b03fa07340e181d7073e09de1d085eb0c31073689d876b2326066c0fe8207039a0e8442583f503ae09da0e6c3bb040e166c3ed913b2326066c0e681fd07f2007c42d8e5887f3216c766439f87ea0ff413bcecd003e39620cdc5a7039a07f489d8047227e464c3b5832d10b2066c13b83a10e9613941cf81c70bde0a7c242860d07f21154246868104ca3df21fcc59f202d0e7e89d91930e9613942cd8255040621ac80942778336011c89881fd076a404c101883d1efd066e0fe879f033617bc2cf902a833744ec89f879f0386075c19681cd03fa17941d885eb0c32185c1fc83fd073e1c4c13b86290b3e07f400f8e5f03fa17940e6801f185230946138337008e1d9c1a6839d033612ec34b880f0b6e0df443b46298422313c628834707020dfc1be862910be2cd2407c90108da23c213bc1cd03fa09da3cfd13b0ed6464c0e681fd0406081c76482771096075c00f8e5484ef339467382770f3e11b4233885c87671cac42241cd83fa073481441fd90220ecc407913b2326074c3b5913f0386212c1da83bb040e07e40e2829f0ce645dc02388590b361f6c19685e50cd620942d088610002240c1fa83a509ca114c22a86db0db2123437c855f0e1e14e442686150cfa1a0418b827f0dee18fc0fe49039dfe007c744486190c20fd41d284e508aa1b6c2af870f06320c6c18091fb0315218670287d121e1209689d919303a61dac89f81c310960ed41019048901f44ec8c981d30ed644fc0e1884b076a080c2d3904887672044412913b2326074c3b5913f0386212c1dd83b1040e07e40e2829f008e1d9c2cd87db0bca19ac48185a110c213941d283f50c22203c2f886dd068e23641b283b30315240e101904b10b70fd41d284e508aa123442a4825a276464c0e9876b227e070c42583bb0762081c101867322ee169c2cf8825048e216a42ec37d11e1204689d919303a61dac89f81c310960ed4101859b0fb60734408905b0b4e43bc1fa84cb1f65204689d919303a61dac89f81c310960eec1038203038a0a7c2cd87db039a204442e890307ea0e9427285a10db21b742f8861f1d2e007c78c49039e0e007c746485da0ba0fd42658f8e902344ec8c981d30ed644fc0e1884b076a0ec4101867322ee07342d3885d048e2042480c45308a2129442f48f190be165c254845491b31b64369830104dd235e0488eac91971b6c36882d10ded232628184b691870b5c37b429185221aba45ac3a5110b1394229446f88de114a436c0911f051e9e1fb87a684ef0d241a5845308a2134c436427384ee0c6413947a78f4e0d52435c3b510d521e627283b10e9521de613818d032e366400d8019068e0d2426e807f0a6e02a42cb464f8dba193a439d13b0b36464c12a8871874621be272886a90db140c121486b88a6115c1a040998a8e0262434c50f08a5219e238845290cb09947554863891a)) (q (ReplayFast.packedGroup 6 0x196436d86f2821b057c0ac813701c6039446082bb122a042c2f28591029e056c2ca91fd062a2aa46228a4b0232043c0888735124e14ac086852713c2035453285f700020d0c32d839b0b560f02088c13701c603940ac8a4b00a2056409b80e301ca160c2ca840114b20d74207410f829e038c15d91fd02321c4444087530e62057c0ac813701ca230408585e50b06056c18e811100ee15a40178031142e27842fe862d0dce1ad4087411982be056409b80e301ca230415d810b0bca056c20e842313c2196c2fb85fb0c5a285c017811882231d4c39a8731022201da35bc52d0dd1038e09b815901c628fa1e0c22908460f0228fc51f0dc5196e0ac815b13f6039453a463182b2056c09b8583063a1c2c035859106561ac448a815f02ba17242e3801d0cb618c4001800911c9196e0ac815b13460394508463198321bec60b45e9826e17a45bd462d826e05640ad8b048bd305640ad89fc872f07441cb45538bba1bfa25cc4ad08a90a461d9861a83ef0cbc18e821282cb1654197831d15c218ba09bc15902b60414662413588e6114a085c15902b604140858cc4826713c48b741318ba63042097c3fd040e0732087c70d021e1af435c8a7a821f290c51f410b821e03d4085410f821605640ad810f01d6261a087c0f1021729dc2ca832f0bd2057453b894f03ee2dec267828b0c5a056c4e6815f11b6056451f814f064a0cbc1148423025e04c416082c50216043c5a08add1756000c5748a9e825f05744a7815f11b6056451f815b05ea04cc09782f105da01ac25c8b09169a310c0008003045a2a7a098c131084608a439a8315021a04441068aa902ca04b40684131845204dc09a8131062a08345548a4083ef18b453b815d129e056c4e6815f11b6056451f86b70b220cac0a783250b160a440fb828704fa0a0c54f8b4d168218c43438b7900d6108c2a9865b0dee1abc38f89ff0cd62dbc29684cd15b1196e0ae894f02b627340ac8a3f029e18fc32d865916ee27fc29384c917a918b653b8595065e1c642f4c62d16f107de53b8c59052231340ae894f02b627340af88db02b228fc35b85910656053c192858b065e0c548fe8bbf041a2aa4622833b0e7a2dbc62a8a9f00060d6c5bb8c510dee1acc4ff85ab0b8e14b4089819f16f2058421185e900f62b7401681f698ab29dc62c8291189a057c46d86b70c6231542118b7898b3056451f815b05ea0bb4035868716990a460ad8a77139a056451f83250b160b041648b41052227fa62ac15d129e056c4e6815f11b6056451f8591029e0c548fe8aa9067631145b7871f18a22ddc29384c9014a1cd409880d0988b2aa410684cd1889314631f865713fe14b43724c4d82be236c1128229153e18c45bc4c498b2205641438283142228bc32d871e911b16441958159111a2204380866b0d5e18fc32b8c488d0b160c18e86850e1d1bf60ac815b05c60ba451c868700d50a4632c86f6827305640ad80e50d0e01ac0af88c108460aec2c8814f02720a444938a790daa18fc6c986e510fe1bf440c46878b060c74343870e98931b9453c4c45800a108406a810900f529de0748a769887160c18e859d0e1d29de0ac815b132303bc4c846b78b060c7435a870d0d6d29060b2810901a127f64fe80e514ed249e072852d14f124560ac815b02ba249c07289148c63165419785c90c611ade0ac815b00d6162c19286b50dea273c35b8159147e056c07189cc939f05640ad86c30d722c1235bc15902b61adc4e78a40988307440b34c3f9a66024c651482186d6208206fc295015e137406f4c3d840e177430c4c3b8a6a049a5e7c04d179d11fe14b865b0d650226119808888f311e423f85968e8b0ff4104874486a748dc1a94c398dd61b6261bc7670ef130be214862e985711d41a54c298bba166a613c467069130962e88672984744ec1968b10984307640b34c1d8bb21e0a60dc15902ba24840618a56982b468c0b34c118dbe18d4514ca290be9303e3a585e323951d8e08b813f07e61d8a605c2c90dc9301e2c885830b4a169c25b4c0586e60dac6024c0383d205d25fec015003610cc16341f599fa099465641f183e20c8c0fa44d38036005426984330b2d2ea61ff917e9403176c50044b98516133c06984b5975201e2147c4b90afa12d2116c28f045a060c0de414d8ace05325fbc1e703c20cd25fac3b5051104ee16b813a97e701b43314b0b876e39a2421cb0b10852fbe3ec835497db2fa414a817297d3005411e8aec97bf2f7c5f3c3fd07fe42da5f2c5330de92f8e37a866697bf3bbc1fa8ef097bb1564367870a97b7137c26d8348973f15545cf4bd98c3e17ca5ebc3b706792f5656586e4902f0edc40b8340979f14fc094453b8a7604a2149c175052605c25e0c1af02e52ef6039800a977310c43174baf85ae2dd25d6c1a507cd2e9e85d836d21590f9e0b882d302e50f8e1f3858707c52e961b6833c97471be436d4ba18a1611525cfc4d304852e2e1fe83a486ff0f1c1bf859697130ff43a2c3a50e8a017a5c3c231059a0cd25c2c45f067d2e0e64c8bf11703057c0ae81a500292dfe1b585b916fb0d543ed883096eb1814300842d0c5d2dce23a834b06921144229838d0aaa090a5b8c3b507412d9e26a86b08e3f0a6c38f427985c609e48fe41198a5a0cec8e091ed0dce046415381dc96cb175c0e14b5785b6) (ReplayFast.packedGroup 6 0x1c262af870898eb1bac61c86d316ea31c618d826e944f289c36d4c618cc22f046304c6f860a1c3a613c5dd184d31ae0e4860297db1bac5f68c3898cf1bac3334c638bba423a630c4db0d61316628a806a98ab315484585df213931562f085e3222531462ec9094989b176c2ec9116989317842f19116988b176c2ec900698830edc0e88c0e8a2f063408642b3863a162c19282b30a2d217642e8166986f0a9c6074c27808e44c46134c2d906a17c2613c2031079308e353866498333aec7fb826523011d7612891ad02e607240c6875c904b080c4124c158c724382608d0710c7241ca605cefd0c6a3be25bdcb7b1f5d2fb63688be985fa1c3a5f0c24f02e92f76333865f17ab0a5c5b34bcf9ed218e47b34baba1ae18cc86a4b7b8c723ec25bccefb0c723bf25bbd0590c72415a5b8cff716df18e47fc4b658baa456a5abc23f07812d4631d90cc929f0ef40ec894e969b082402f4b41a32e017a58dc2cb04ad2c3e1328f66961346cc2f943dd8ba22c421eac3d507b92b660e981c2890b174456c4315890a0c52401cc370e591db63b68802960f176c1fe9168960b176c2cd471d8bb21c7253dc10914f60d02574c63d21852b864c8834085130ff414448438ba2210a536c195040629b2421c843162127b61dd914f13da0e8a56ec3f70bce1e4a56cc61f0221195636e86549553024c7de4a9f83ae292a53dc4eb007528be2e88a2e94f30ef40ec803a94ef06546204a75832a29b660a8ae49483290433947618ec2220251cc365147129960ce879510a129661de841a94a347141aa4a4b8bae0712521c45712bd29068aa841a947f0ffc1038b068b130db42c44a3980e20062518c20707fe0cca517c3ff1621289e37c861a943718dc86e4a178ba2177483645898b122e92508c36b1ba927fe8158197202127f60ca8ade93f718ec85949e186da0d524a7c59b227619cc12a876b22ee253c19e485d90ba17ca4e7c63d1df9273631b8ef893470db45c2435386d60d4a46dc8db0029264658787ce930f17442ee909692bf0db42c741118c320444572494f963617ca493c49906b116e61b5917722aa1d7c0b3841b0bd616e248ac49906ad236e06c80db09c200621eec3dd0b2d23062ed8064911b06540c98db2823b047405a45298bb614a243fc4d109151b2e36f86ca90bb1dac3bd465182c619421fdc6dd07f521662ee8064859f03ec167481d85ee0cd2167c2cf02491a862ea836d0d4108162e883b504091fee27b916e8feb3afc1fa8ebc8f5317442cd47458e8a3be23acceab0ea7024475d41eb83d6078c19a4745847e3a82279c4f307451c7e1018ae48e1b176c778464d891a1932385c2a7225d1bfe37f85e91d6519fe33f8f068dff024c779456b8ad63b5a37ec5e3074912c6132817f0f0e12c237bc501096d1ba61b583568dcf1a2c22946b981263ae2345c555096d1a1e26d84508d0b024c75b465b8baa217232cc0931d6110f621e833e8c630254760462d86d62b222fbc0951d7517a60498eaa8a2f145c035456d8ada17842eb8f248adb3bac2e98ee68ad7024c75345698bc62532295c1a517d1133e2e88c2281cb132407244cd8bb61d1223fc5d1146111960a88ad8883b174450d413d8bc204f213bc5d504ed103e2ea881c880306945f64279856e09e21bfc37d06fd0fee3198858878318cc3fd43bf8baa257a0cdc5d503350d0e2ea87a886730b2419c43158baa2dc2067c715019d0c262968c0a8377120c1a441b983760ca40dc42a58716309a145c1d716c90a0e2f183a0822714b4089426d85b22f3a116c4db08fd0536182814c83bb137c38f4183853a2d420b2c2fd17b9053e29e8b5682730dcc19f406787fe0824033413786360ca41364119893e0d5a088c32d0f09043e14a80af04ad04360f4817082173c241fa8f0e81c705e406982670f5a1d5a035c13700d603d4035813701d6038a072c0a501aa11948f4875881c704dc035815902b603c44c3406b82b601ac4e6813702b22642035c137021617940ac80e3122a0394086810f00d60c2415286fd0bd2133c088862d124e044c43d8bd1023202440694119826e038c072815902be230448a810d021e01ac184810b0bca0a9408889270c5a044c43f8c45149621f442482e5144e0b8c51c80010006284411685ab0b961d4432d4111826e038c48a80e5021a043c03586fd0bd2133c0ac815b05ca289c1718a390546057c46082bb021617942c1814f0b2a044432d84230232285c2fe8a51006214ac09c884f041a1fd440c8077077e0fec028839d081a296209cc15f02b22304211832f063a18942d78a110306083a08cc423005e07743d191ed041a211c03d86250002000c2d5822d142104460ac815f1182056c2fb85f914a2013c0188c2c821f057c0ac813701c60394460810b02b61c6438a865b14f217dc2fc8a51009e00c45f0410d82be056409b80e301ca2304114865b043a0594513406b82b204dc07180e5057624540a7815b064a162c086856b0ada130c26484cf099a29b453285e914961a14624806b0e22223435a89cf0cae1bca086c159026e038c0728915021617940ad810d04fa0a2c1418a390bd228bc343806b021e18b449386d5139e044c43f8875110604442a58a6d0d1618c409c865a8223057c0ac813701c60394460814f1032108c380865b0cd618c2087c3250b16))) (q (q (ReplayFast.packedGroup 6 0x57c0ae8aa312a2000c46e4393840e1c721c2c385180a3522107c1390b4e0c741978213037e04e45c085a11a5a31745ff820f1a750e062f181c2841f16442c18595069a0dbc204839919c504e667a8d2f027207246968d0f0bc6160c0af81590b2a0cbc18e8407041e01bc1018c1307010e166028d4d06de30021c0c15f02b205740e18939119e288c3cc914306aa0d641b280050182005c5f8435da266209a15acccf012232b20fac583064a162c18e81f484eb0a7c6074215811632120fbcd35012632920f7c583064a162c18e82b10a2601aa09cc1ef027207dc2c183250b160c7462c4139863a160c2d1870f0b3e07bc197820f037e0724195815f02b20c942c5815d18ba007c012806f03e60abc1f5835d06c201ac00b845109ca14640de84570da605cc37585fd04760d1c6878bff042a34246828cf90272340210ac5dd0406070c3cc879d2262458439d83a5032e35b20fbc02518b907d615a851900d507be2d18595065e07bc2cf862e83df0c742c1870f03de1654028840d065e083c195815902ba09d40fa893914462bec05f8ca483df0cac192832f063a2a920dfc1c90b060cac1928595065e0c740f781ed075606fc42d8021003e33dc0fb8385073606d424983810b460d74317870f07262a942c8832b0d6207d440d8b2315162c942d78c0c83eb0cac18e827502be05641fe82151aea07d45814493873616442ca83990b3a16fc2ff86eb0726160c2ca8409092617e434e4aa5840e0824678481b82be057449c88cf00062a2a2fcc5910b060cac18e84b704ea17e464f8cb5197233fc64e45f9825a17e234eccc319be336c67f8cbe8bf3056460d8a34873716442ca85a719e50e160af801f004233dc0fb885b06ca16442c1832b02b21654197815d07060e3c00a8409036e1694358862f0bfe1bac1c28d211ada33546368caf040e304c34e4385980e16942c18595081207dc1c2839b09270ffc6098d58873716941cd83551a2a358c6b382070d2a2c921cdc7d9227e0e6c68d84618bba11821cdc7d92326176c1d284e519b90e162c18595081231a46328c77188e31cc6098695093e2ed20dfccc907560cbc19281ed03de07242c8832b02be16540ae8021003e33dc1c281bf002e00541c885a7036d06fe0fb85910b060cac2ca832f037e0e6c2498c050812338c6278beb18d231b4632819907ea2a92249c1f70b06165419785a70b4618bc20685ff0dd60e4c6718cfd09260dcc5fd8bf8892734046c38cff1b050e4e62b8c4f0e1a206a1c2c32f064a07b41d5801f03de008467b81f7199207241958c090bf2168462184e5036a124c36985ff053e18742cf85910b06165420483931642176c1c28c13074a1fac3f880ad0e5618641048c5298270fd41fe8c6497f72fec60b8c1319ff18cc2a944938dd6124a604c15f02ba005c2e280149643356463485830b2a10242c8832f063a0e4c604836d0426338a562cac5038517e6197832503de07b42c1832b164216742d08c4317da06d436884938bf2124a67ecd2106e62fea67dc20114e93326197832503da00846648091195133de2c1858b0a322c821d5c3ab065e0c940f681ef07b634aa62cc2af18b133ce2d0839899df0ffc1ac4cd7812a34d21d5c0450b16165419b83e1064a0c7401483ab19ad124e2c8832b0b2a124a676c0091135314e6298c5699c7057c0ac8ce298a717740e2438599f62fe41c28c528927167c2ce8393092533ae2e1866099d300a41574ce7994a02446624ce5840205f2590c06b064a0c745904c05980a30341b68d5c870b0ffc1b6838499c728841c288cd00b222ea1c2c15f02b20e12670c5db22b13376192831d00d60084157481b97d6314c101881b0d31336610183f50399335e157806a90af11ec2408596827304e442b83c099a70a6c666c23103792f6e5ed86b084ff06ac13f801c99770dac91d4b87876e45625bfc4dd01b52d9e0b98b8702e91a1e3588b670d0d2c261ff861a8de31bc45f2846f0de9137626b84dd08a1297626e8ccc92330d2c1c848019daa0fd4769416f82de199a3d5c4d10a72165a1bcc34f06f1192e43a87b105510bde17b82748c17184c48c4523886a32ea263c1ab02e10afe1188a5c84ff08cc0b8417f832a0dac2bc8b7f06aa163c3ea87dd2286148c8bb875f0f1605a42dd817f02fa0afc13f84c70c96028412287ab1002118c3058441008d2076146881c8e77080c0be40cd9612070a006c73b04aa003419f80cd08ae02da668d1a302f9333605780da999716845ba47b790921eda663c4350c5d33062b38148997b15040934cbb847202125cfcb9f08a132de333865f09be0a5c3584cb38c0617fc658c2db195714e43794b9f973e0d223f2c7e50cc90e8e1db83a2994f10c42ff46c789e2177c3634b9f86962e7c2294ca3841240fa650c2032336216264dc25102e528fe2ee8a3e81cb149c07244658e261192631c5db18c531161ce8c4488030ca4200467d8c6619f219cc7150671046e2f0811a9893175c6244b458bc22d1264cc07d0031325e8e380b6992b08c416d81f2859b0b341574c938dd61b42648c3b1075d323e0d98172991b1bac3024b1183f2062a198cb1106620d521cbc5dd072d32261b5906a89e745742794c81825a08245284c7f8d4e197a365c5d30d9531f60d9810c98f717648184c798dd617fa258c49b0961) (ReplayFast.packedGroup 6 0x30ce1ea8c8c983f16742d1839898371ea41ff81408bcf0fd42f3885489d713ac1a049378bbe24da0d3c1a719351d3e16c874e875313dc1d44c178aaa1462586c5d5161904961ff8330809f013c3028021024906b60d68170982709c418b8256981b302489186392241302631e863b2251301e049808f1e4d301604a808d01223cca5c5cf7501163d02415c3f710560d2a5c4c5db17151dd62ed8b8884f30adc13c8775055109f61a483e081a309f406180d0975f0ad42458baf02e9134e16584d28aaf155c212831c980318cc2cd4bff877a075c2fa4bfb87ee0d521efc46107fe0f7a5d2c3bd17492aae319869515552fe60e8838097ef080c56a4bf187fa176c1db83a08ff7177c3fd4beb853206f25dac36f15952e9e2158398973f0edc3e2c3f50af11a6e1b7869b0f891ef61db87bc970713bc02e47fd868e0d24212802e8d2f1ff41b586968ffb1ff48004b81877a0c7a5b9c01b002a10cc1c84b678a1646ea5a7c3b70bb621ca5a1c45508a2139422b8b64920324042cd4b2387ee191a480c7db04aa0cfe1ab848d12020cfa590c5d5076a2902586c3b515e92bee1fa83b50af12b2e1fa8ad316092a96103913680171ce48a1836f00160d52551d14310a9194e5758652953b11d443445c986d6172420d4a9988ee21a2497ca9d01691726919835689af135c05a400b80ae002a182c3bb02610bfe1828cc0846f152c4974149846e172431740ff85fe156c07f814884cf09ec0bc82668023055429380a5002129965328750950f0c2c00385b114c9288e176855102852866903822b062e084a25ac63d1ff10c4e2cc87f2862318dc6ff430f861e0c4418980d5896a0352508c47708a11ade16486b69033153c20a88189417054c2968acb0225172e11b85ca87170e2c1a446578cae1aca4ffc5bd0c5d277e355831c8b97172c5dc49c582a2106402a8551014d262614e84e3238d24c62178088925f19ec380491b9236262449880cb125d262605f80c11531246e507891b0186282a10fc719043d1d8e2a680cb0ec526064c48981210607647364989a07239640eb901a9303074c0e88e9083bb199c0ee42db895611520dac32305ae0b6c0ba81b492bb1acc0dc81bd046246b24a8c20904063baa4a1c2cb05f20ad2099c63d026524de31e84f122d121762ed81d90776187c42e482f812a3fb22f9c61f0ba21cb42f9876b105d0d0e0eb83430d7b1af40e248038332200c3e8492d87ea080c8cf49278c760b0c3144181830244cc1c04427884e0c7248fc5b11bf5244e4ff819303324142486cdf306d637d246ec1951bb60dac6ee48cf9ba228446e748bd917237cc6fa836b1bf522e65d3889786de0dcc853485f9f1a3e4c24b8f8e90af074c0e6481d805e0d223e3c7c7205101d603a8116903708fc71b48179ec208fc86e47ed83a23a023d5c837209d1e6e85783b721911c9e74382a71c911b3636681d903a23f82366ce4d03a6391a194c3230652095a06cc29501b11b2e23a85128a831764586413d8c721bec1538203027904962a082dd02491aee6ff823f1b6d1a762af84b68bf30e1c1a345af88e6144a2cbcc490d9a31342ea90948b2b3f7404a907e8b2346640be458b85960ad2017c02f10ad160e01787aa8a2700bc5cf44d3805e2072249c02f16cd0f5601783d483d700bc0f54479805e11e2245c02f17ed103601784d2880f00bc5b9437f805e0dfa007c02f001d0cd6017885e865700bc3f64243805e090a192c02f242d0c760178596856b00bc19a421586fa0f0c1a341f787920d2a0fac23517710226025808883df078411b817082bf0cb489f83ff040e177461e81c30c3a31aa051c599102d00be05181f7005e07bc642415d895a21c20adc913138905662e88c6282730b0c49340bd879217fa035c6350d9500d68b08a00805f00bc0148ce6805f00bc10a8ca4805f00d42c58595005e0f84695801f02ba056c05a845700420ec465283410f9e02448c98c4b19860ff414140358b16165401783e100420ad2017cd2b00d600bc0fa802f0052101a017c02f02be056c09c804f186500be6528139006a056405e802e82b30edc6974035806a0c72017c15b02ba24340af815d126e00bc44b403582be05640ad8035131200bc45e403582be05640ad80350066228a18ec15f02b2056c50c8981006222e2158c1c90e4d06261db874a8147022c652406b864a0c741588d2b1a8a343c2f080a319ce01ac272815b02ba00a40108d2f186602d41db845722b1028e69581891a820c942c8832b0b16095c2458c8508be028c6738029004234bc1db8c3283130624652815b02ba022c6428477016910263ce8839038a17d435d8c288147056c0ae8b4313be028c4ae43318ba20cc2203ccd719890e962ea879a8737082438e4385a2ee2b7a1aec19302d1001654388c5000a24b2197ca911562016450942b383a628a2107c35d234907d6285806b064a0c7467441ef82b6057423a80b4837f0f241a34189831200a40f741898b060aca0c2c633227504e60c285a5027106161078185004a07d20c2c139041e06fc5c081610b06057c0ac83250b2a0cbc18e8025003e169c15781f3080e1c3c2d0839b0da601bc2fe8189030a0d1c603838508122e0c60f8ca9074a0edc656440982b205741d58943123e032c4ab43ab87562d3c0608a328757030c05f8a48874b)) (q (ReplayFast.packedGroup 6 0x1d5c4418701147a038c51642f5898613245314011850e004418682f511122f4406984c309922ec2186c287176e2ca45ad84c301c50046143830d002201640a1877117a21ddc0698267098613245ae4011937a2cf45988b3b0e2a132420b8010861b0bd4309888917a2034c26184c9165505be0b789090c16243a0b7c46502de24ec309896e82df054c293816f06e60c3425e89750c2624f2232c9671272183c4b24373882e25ec309893e861b1d6c232897e82df153c49240e598ce1bac32f814905a60a5c2ff86a9059a04dc15a870519261b4c15685550b46150c2bf89430e9214c42ab82fb09a616942f2863f0d6a030c0a9816f0112012c00091dd07c2246c19b80bf01ca0dcc186854f925624a4490842b882e08aa1b9c971127a18444b1430d819612f44a2894b129206de20b875a81cb251c4b480cb124502fe14380e5146e298c05f8b5c82df052463382d30dd6197c14b82b50da60ab43a482fb09a6030c64985310aae250c14f863f00de153c27181b702de043448d83e106920cdc1cc8001061906de0f681b707b6246c215801d07560dcc00488dd05dd153e63386eb0cbe0a5c369894302920b4c15a82fb055a1d2464984e509a60ec405a854b80de0a7c0e489eb00a63a946078e9e859b0f141e6831d0a0e1c0c649413782920c6c375865f0d5217fc09b83d707a20c7438186d319261424166430d89c61e4414380e480a701bc2a7815b09c61e4402980a5061a152a2a7c06f0186153c1a787f5100204247148e27125a388a2a7c54f12c62914490454f947602945d8405389c61e44052898b1156014c4d8454b93060154453434f89c602943c8430d89c61e4402c8057014a228a177ce0b1bda373451f8db2846f369c1ff8ddc826f1bac32f81370d061b4a115c4bd0eb504de11b8137029208ac0f081e30dd6197c354866b0bfe319c16982970bca18fc35a86830b461a24649842b177e13fc07d855701c20f841298413012e0bbc5e28b9b17a627e4262846485df033c4f389f70c2226d211bc1370292078c375865f0d5217fc2f286b50d06168c3448c9308562efc27f810101f6155c1f08a6f14ae263c5398a4914e2298c20987190a9e04fe2628a0a826f1bac32f8bbf0d06319c0a482d30dd6197c14b81e104a6025c43480e1046208ac35485a50cd617fc2f2863f0d6a324c44884ff0a1203ec18e85570486104c09b8c71097a04fc2a5830d069e0bbc11b888706761b8c515861314bd152e25e81510a9a032c2a5413f897a04fc1a781510a9a152e3ad8b591602184c5b6434f9466261209fc13f061a0bbc11b854b097a221c444833b0efe128c3718a4f069e297a371c5250dc50c3654080cf132904fe25e81510a9a0bb43ad813f05960fcc2938763061a1d52638cc710a9a329c06582ed027e1dc43b98777111608dc55c82671661329e4e180cf16c131c64c680cf14d11d6e38a85250eb52efe0a48a8786360b3252ac5850b1a0f8226fc2350c5d10ae26f842b194d289629885150afe0f824f5c2d303d2094a3adc75b06761b8a4efc157097e2efa068c4bd01a1242e2bd853117d9241e181800e91fb09ec0bc8a8691a31bac11a832b056a1b6436987070e0a13fc468858d0c4e1ac2468c9df0c5d224637586d3192614c42ad81010a29137e26f83908b17324c61c87070b151e46300879114aa014c58f479180aa015c512460191da23f446844e38f22226444880591125056e7588ea71d5e24b475440c382b6242c06580c3120d10b67958f291e5e24b479842cb93d6282430989ba82cb31c431741498dd6180432f85bd02921b64369868302c90526375865f0c0216f4646842d18ce0b2c0a484e3053a1a0c3178c93063614c418e8509055d05260a486eb0cbe18042de8c8d085a330c18d862e9987319c16586eb0cbe18042de8297198633146494cc399860aba51dc0a5146d052663386eb0cbe0b2c14b814904a528d620a8a0a946728d45198a3b198f152420a87151415052664686eb0cbe1804216814902e1331634186b10afa2fb24fcc5270a4a27e2661c0fb016905960b28c7499830ffc1c9420b87fe082a5ecc5d117b132fe1c78261191e06cc057801c9973142c1d74cb58792480c0df4caf8ba2309430f91ae995b007452ec29514b932a61038124994b07246a84c9f8e56118264ec08d1edd321612880b88e4b0804392880698ef2b44899846097df1cec8998bf68ffb127c1328066880b0ffc56882090f0a0cb430c437f880a100c01787fd06fe0d2a0afc3ff037e0f241b2815f17dd07d63758347191a07d42ff4c738dd61802636c6bf0c3531ae361861a98d339f40498e3c98cb38dc0458e3c8767081c23083b307b9318e0e98380919f3cbc4678f3498bb066440b4bbf88421d6a51bc0c1018628da549c9c313de19ec4fa48cf892e3cca389c0911fe108e611c8cc686e71c4c467837306da40da482c21b00062412389cdcf2066065c80942f38e260bcc5df4a858a92152c559429d89c60a7435842eb950a0bbc1758a9298b3316467688e098b3001c001895491fb184c47e4c57832606546f640d1814a0342629c54b155d313e7378e9503a6396a17ac2f50e0131362af8c9295472a8c3f54c4b87860c72624c63d0ce5311e12891ad1936334c332497d8ba225f2575c46d06390f063198aeb0781310e1a4842b07c9) (q (ReplayFast.packedGroup 6 0x3042e180110b561794072813f8c222352072c22701ca213c3c68417026f18445978b33162e12f4003837882131b642ac86d281cb105c31240c1884a155c1928c9280231bac32f80050d5631fc008859f0d3a029e3458c9280230014375865f0b82029c3758c670cbe0a5c2ff81490bca18fc35a80b50022104c21780c1120e03540728aaf141e2a9c55a8abd0aa20422072c0e50a92153450640e581ca08ac5588ac10c222a42072ca8d155a184455b40d582a2055c45b40c18022104c0608005016a1bac633865f052e31fc2d080450bfe05242f2863f0d6a1b4c00780fb05d604dc542816f01aa1c54072867b13322a5409f8a9681cb039455c4137955e2afc3068aba821313143ad4011800a02d400880c10dd617fc63f890b18ce197c14b85a1008a1aac0a485e50c7e1ad418e85430ab214243698749001e0bac0b783e1005a27ac04b8109155e2a3c3088aba8213035419c89a70cf6266206acac70cf62a6a008c6eb18ce197c14b800518fe168402285ff029209840dd89310021030600280b50dd617fc63f890b18ce197c14b85a1008a05246498c3917da0bf42bf858b03d608cc1f08261037600465a9891b002102d600286eb0bfe03742288890808b0bdc46c4011814e00142cf85a10dd631fc2ff81490cbe319c14b85e50d6a02d43698c93053e139429880fb08a2003c008806f02b5004631f8051118e004454284e3065e011426187150826282c186400f85f2003a022c8c70c7e138c19780450986025c0dd830d067200b41f040b588a2319c375865f052e0524483806f014e00142cf85a10d5631fc2ff83b105a607242f2863f0d6a004405a82b50e0e0f540f6825104da01147588ea919b23aba05ac6eb000a31fc0a480a70bfe0c6c0f1870f0af615fc13e40a7800a1bac32f86ab0bfe319c0a482d3078a0f34014831d0a0e324c61c8707055d011627188c70986233c18680a504122a32008cea710be231a002c6eb0bfe319c0a482d30cbe0a5c2f2863f0d6a0044358829d17aa32dc2c6857d097601144838137016a0f3c5d080290e92030405391dd003a0c34637870f00de0c6c18081ed1236094406a80051d56081c7958e3b02123dc206acdb91b2e04246da40a78e92063400e80a701aa055400482ff05e20e9c1ad8549082a1d6c18788fe86b727a41ad8bba861f05542a4875b14062ce429380a500ae0c3a1d3c9f7179a0d6e1ad876102250bc647c89f3178e2f0c5d984210e2a0bc217fc009123d03560c6801d04ce108406a891112d625b44b489610e320bc62a48a0a81ab10840ab80d512f225c41d3896481ab001c2d88e17012a3732053c749014e099c4aa895b12ae25644a9815707e1030611980270109029e0aa874908560bfc02c8b9511c22e4c5c68b971626291c38c852d014d016629380a500b2239c5cc8b9d171e2c545268715014f0bc406089c480b31c6406a88cd11be22ec20b82f100b2238c0aa85490182029a06ac227050e000c510842301a910ae45489d913a6275c4ed89d507e3108c1d3c54904550dce4ad80a5172d0c364ce899b114a267c4d089a50a9210540ab875a85eb029447b88ed11f623842a48a34859b22c405288f88597044c0528bc684cf22744478899112a331c45041378dd6004465b8c670cbe0a7414b86b10bfe04dc36c83a7016b319c0a482d30dd6197c14b834914aa07a402680b504a504de02286eb0cbe319c14b80110d6215f45f4404598ce1bac32f8297029217fc00886b10da632dc09b8a870089090e4df867b13b9011663386eb0cbe0a5c0a485ff00222f5435885850afa324c65b8137008a0b4c0f6834904a229545d08143828602446038fee828730147b9413799261bac3698c670292197c14b851106560d240f18a5481f703ec3a44045879e4822008c6eb0bfe0ec4633814905a6197c14b85a50d520b3409b82b50e0a1b4c649829f055a134c4a182fb09ca14c42ab87492462004412183d5063a168c1a481ed085e09443448183003a014c2a5842d09c602441d586971e7d004663386eb0cbe05242ff86a9059a04dc022801081c712f4371887511060fcc3d691b50e020b2c07181510196050c3ad84a304ce0fc459440e38e2a265453e80e314c10b2e38a8b5b1396038c5b4404585a6060c128804503d9087e11488fc80ef1b8c19c887d13ce26d4457898f13ae1cc402c821b084201da0dbc2d3052e0ad4170863f043e06dc5318bc517862d744f781510e2a1adc113827b059226b210fc2cb04f60bd438089f516622f2c5e482c904ce1ddc0a9821e85eb221c444833b0eee099c4d98113165d0b2e5b18afd0c262d520dbc2d3052e0ad4170863f0306025c12881ed005a012c0db89c306722d820dbc0cb04f622fc4c68a6914ce08a43c7416f81a60394380888711160cec3b986e3157a2a6c509832f1562032c51140e5957e2b1c5598ac3134e12f438a80e3882e282a008cc670dd6197c0a482d3052e17fc35482cd026e0ad43828c930da60ab42aa85430afe169491887490a62155c17d894309a60b8433585e50c7e1ad4072801101a603443808abf126a2b1c5598ac3098605540db40d1910e222419d8bd10dc62af4165893301a22a6a069cab9151a184c55640118cd61ad40b78155002200040048003183e24c447188df11d2239c215860080230a1c00882f501a6) (ReplayFast.packedGroup 6 0x171c5dc40058dd6319c0a482d30cbe0a5c0018235056a0024002805300de004417e8c9305c223442fd81c90bca18fc35a862f001e161c209857f0cd6169491880d50d1201144f582cf0306246c06980d100aa00c402b87010c26314a02bcabf158e2a1411540319512265c01888c480ab38ec7108c771c71014e375865f0b7a000a008c6eb0da61c142de800f8c5e1634358400986060be4369400580de052400185fb068a319c16986eb0cbe0a5c11a82b511a2072431f85bd0c5e161c2bf858d0d62169438285a30d121b4c649829f09ca01144f582cf0306003c0028053085a00242a58ea51c3e0edc7514009831a007427180910756004434b8dc8800b063400e806f039232e402a84e30f22001402b819700123e341ef8f8680af026c6da400589c600141a783ab00223d6c1b580be80ab15ac0cb8daa808b0b4c128845103da008c28a400f80de063400e800f05de00442718ef4802300241d5400f9b7e3ad47da8f991f720db41ef400585a6030c0208c3a80071bac32f800518fe1aac2cf8003021212dc3758c670cbe0a5c0028c7f0b4201142ff890b0d56000c084831d0db2104c369826f06360b840a482d30182241c03083d501ba17042e180110b56179435a800f030609440f6400f8c7e015c0078155050e015403b80e501c603ec02c8137001223fc1878bcc80ef1c54164811310fa22044248711010a086c11288d280ab030c03b400f89c6003c02a405781f21d22007c00f044a022443e86e30d6e244202ac0e512f218444a0400f84ce227425e889a80071bac633865f052e001463f85a1008a17042cf85ff0d56242c06081490b8600442d582d30bca18fc35a800f00c2015c04b826d014e000c06e82fd0d9e1c3c15a85430432060c00e80a500aa138c05a88490112021444f40b590fa202c0a8897701c6245c49589730a3610ec07384f881131cc44248079010a001c4ac4055814a01bc0aa8089016a0154072815110fa2124042835b1765015611b8055010a05bc0bc80ce80ab213c423820d067601e4482815100aa28aa05ac2cd010a211c19d8151027e0392052c5770aea15c405a826705ea022405288ac816b10842118419171d000e0538c670dd6197c14b814900ae025c4f585ff000a1aac63f890b018201842d080450b82170c00885ab0c7e324c0c1800308260c74283827c814b15dc052842b083e10541ad408998b20024052842a8007025c1368297001e0b4c2f286b50112089c04280b510a2211c028879506760404271828704a605840cf8c590012000c37188e881130224112821b059a224a080c55b05f604040a5408982de0224067c1531371022613d8179011227a43098a048113033c43d873d033a3164052897112f225942a4808882df25245af80a5138d029e375865f000a1aac63f859f02ae029a0a9cb2d014a24fa067c2cb0d6e25e205ac719019e02140a9884f108e0cec35b80e501c60dcc07d80a50a4e20644bf407780ee02d44ed88b3140626ec10f89c882af157c5f44057800a1bac63f805702ae056e649855f17d9055e02b86eb0cbe00143558c7f0b3e1a2a07dc4c9098a256a071cb97178e2d8447d821f165d033e312884f108e083419d80e30dc6033c07240e3915a316403c40cf8c1a282205ac6e313e6279430889b280ef21d443e83f3109201dc042c2270c4901de4f489c7132622c402a8a2280af1bac32f8c67052e05242ff800518fe242c00780610b4201142d585e50c7e1ad402b8077082615fc1e28bed0d9e03ec04280b515261b8c43e884924120cac10c8625140a271c33d89f6816b1bac2ff800518fe242c0a4806100ee0f142bf8bed00ae179431f80ce810b1bac2ff865f000a1aac63f890b0182319c14b814900c202d40378bed0b4201142cf85c300220ec40e485e50c7e038c04280cf819e038490440e3a0be3b6c0979046810b01bc0428f0b220a08241fe89b0810b01bc0428f150bb60fd455088ab13d2270410f89b0810b08241ff89b080ef1bac32f8c67052e05242ff80050d5631fc48580c1001e018402b85a1008a17042e180110bca18fc35a831d0a8602140ab85590a0e03ec0ad8261003a0f8401681eb03c60b840b781b701c601da0b7c3390e2a090a0adc1490dd617fc0ab80fb000a31fc485865f0d560c742838559010a150c63382970182003c03080570e2a168402285c10b3e170c00883b10392179431f86b502b606ec1f0802d03d60ce4170816f0466090e54986e30a4a01dc43e833b0486212418589df116108ce7068df11bc6336470a416f8c7e0ce4037898901863164755807701c6138c004824282b7052437585ff02ae001463f890b0cbe1aac18e85070a120cd463382970b8227ac1a48a2482af1bac2ff865f000a1aac63f890b18ce0a5c0a4831d0b82324c2c5870703c609f4633814905a633a20a8c51f0dc61adc4f8408982a61c54505822b097e2e52042c0dd0ab6324a030c42f04660224025808504c2018202bcc670dd6197c14b8149001e001463f85a1008a17042ff86ab121603042e180110bca015c0724137844e04fc312884f0f1a04da072cb9116b22c9c479821f1775015e00286eb0cbe17042ff86ab18fe242c06085c3002216ac0728b9d11fe2f345e38b39098a1054003822500ae0de4244807881cb1bac32f800518fe17042ff86ab1216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c2ae46a983a2154a34ec36d0b951a5e25a8fee8997011c8a183f510aa132c24b8f768d1f120c0dd834b06ca2bca345c4e5237509de1fa82768d13115c1e04683896e135432f46818a623fda332c59b0fb6150a32bc63b1fed191e31a86468c9b0fd42e54649a32620b22c3c5872019191e1fb864d041518be1fa88550c57218c37e46258bbe01943958047015a081c07c8b0707fa31aa309c3f50df9161e2a5859b0fb640141b58bfb0b0d13ee728801f1d8905e60cc877d106213ec0bc460b89fa219a303c3f713c118062ef86490df917ee1fa89368bcf0fd4323455b88ea156c8dd45cb86aa163c3ec8457232622d22bbc5db0aed171e1fa8b7d0e59170e3958a4a82730fd409c45878b0e3b1a2e0cf3d0b7b022c7b945b19fea18d47fc4587803e394a02bc19500ad05fe0bf85871fd505fe0ca8fdd00af0dac1fa835502fe015a2c5c6371fe9161e1fa820302fe29d22bbc1d30aeb1c7c89991848ae33fc47fa89fd1e7915be7f58fd907ea450439d42918bbe166c8b082910e9515ae23987e7026a104460b456790b639222aec4530ab711442acc4e5091a054a1f9c3f30fcd0a460e986bd14510a162ef820307ea155c14886c10d8a186c14286fc85230fd410185df125a071c35f82908aaf080c2ef913722d21b0c1704551876a1e7a2a7c1950a9e02ea20dc3b70835153e1328f728a970edc43945499d7a007c7254543892e215229fc7b31fa114ee75d801f1c9114c63198ff48a5b1e2c129451f88ae000a28dc251235a120c5f9401384a206ec00980b68a2b04c436f83b111e1144612884831846311a284c3ff04121642280c7cb13450fce25684a9094a11cc20883f3063913ee32085ba89f309245e041db90aa0fd40ed44f5892e0552237c4fd08dd138e1b58b0c89b7082460e43e18baa03f21c6c38d07c110562eb881286e70dcc20a44d78e6e3f22269c08b1e6d010e29f8043024d042e08583ff07fa4402264c3f51639131686984c381263eaa25fcb0f1e5912f67ec84bb81223e52251cff701223eba24dc1d30fd911760488fa484b70a9c22e825a8913024c7b9446589e213dc7f7445d847e3fd221dcff9086b02447d8443386de45045a344318776075c2ea81670efa1f043a09161123910be83690e7054e3fca216c1d10e4910ae0e48170884f04ec8c387d085bb0b7465e44259bbe385c0ca8dd2884310c40df440b837e18aa042c02708160212190c46d036a0c741e28454852f0b4c3588321052e2f8a169c66505a6197a16bc14f0dea0b5c0ba441f9e421b7c78e4419a0ca3fac15390c285a70b5c37a41f385a607ca20bc17505262c6a20ac4d115d50e261c48e9903a240ea1c4c1d7065e397203fc2310f5d005e1c4807f002d104e8bb8c2088232f74299813487f3074c39243f386fa0d221f8c8cb02ae20fa1f0c38906390f561ea846d1972109c1a343d5878e312a1e7c6fb21690f362568156878b15542ae83ae87570f441b943a78eda045a1bcc47300050dce1c4834686b7115c289434f95462802129c7f104a50b9e3d483ff15a5083e2f182010302209c10784f505721e2417391610dfa151c4144345870606ea19dc0931ef50ce60488fa6864b0ef4192432f83b2074c738432593220cf20dac50103690c3e1e683c506390c3685a9063054e3fa2185c265107a1e1c340430398ba1aea180cfa701223fba17fcdf905f7024c6dd42f99f120bde0488fcc85eb06b415a42f1a15602547f442efa0d637945a3903c834706840d182b485d7402c0488fc085c3176c20842cf8c663032166c6390bbe0192165c19504021e0a14ec5dd0f050a260bc868f100902c6058853a850f38f40488e48847b024471c422f891a2e82031c6350bc219ca00dc01b002a018c117823c84fb0ffc1f480f884f311d441542718fce04d4137c48d09ca2b72136c50b0971099e1b6856e84c7048c29a846e84a71f4c32d404b80960fe2121cf2522160fdc88b42378c72216211ad183104d08ce1fe8207233d03360eb80cc816f120c05b422b87fe132a113c3f5099508960cb873a843f098c02e421b8936055210cc6370c7a43aa0f5c31b04e1078e0e983b2836f44fc07c40df853e2e8a06cc0df01b209248e48348811302241038ca2836b13ec18e419f84120a22054c531015214620c1c475069105e60cc8168819b175c066416f88fa1f920aac6330f75054e2ed85e682a30a34609414b85362572099c5df0265052644b890c827f0c840da40cf819e05d2022c2c9008904ee2eb8ad8826f175c5ff41138c7a1b1a080c5dd146103ee31b8c0881f3177422e40e589b6195a071c56718dd03762ee882481ab1a9c32f82d71845034e42d83db03d204342e5860281a3327c42c40cf82e20d2c1a3813b0b96181a041c4330105030e0488faa818302447c440bf81223aaa05ac1d103b23b9a053c4d109ad02960e9855281370abc36c40899da2080c76f40859da6080c77040778bb62b1203ac08d1ecd01be741881b1cad01860ca805983a22fba02bc68f02cd01567888f05076e38ba029c2e304f10116184852d00e900c60c98dc680230f441a3400fa0d202547ec4009866a1152002c5090639000e375865f0292000c11a80050b7a30ba002cc670292000c11a86eb0cbe0a5c16982b50022134c17d8009000a10d44ff400982921bac32f8003046a) (ReplayFast.packedGroup 6 0x1d46042872902fe1d44438848d20ce3bc435a82010b3e42dc3c390c90a861e648a18be706b11e1e85b8ef10b5617945ef82e906b11d4604283e98efe431209dc201082a04ec22383e885d31f6424a913f065a0ffc2ee80f908c230f402e861b05d2073c3a887b705511dfe0498fa4811f023c7ae469f87fa1a7a3bbc36d0eab0fd42ed85ca8e531d5405f41038bb61ca408147738bc6071a3b8d161171117562ea87568edb2b442848789091a458422a876389ca2e223b0c7290fd51d6e0468f5c8eaf0ed43f9848d16851d56042845d09760ff407a473d832a1cde10485db0f051cce31d863721d11cc631b90be81eb080407a919700be03bc078919e81eb178c3cc87eb01ea4692394c20907ee450c89880ad0f262d248c045518baa1542131c2010f121e7413140f581ea1bf238cc6371d0510960bb819308491c4631d8efa8e1f2fc42ed87288cf7178c0e88812810b19ec04280291f8519ee04285c181223df2042c027004600a4042867b0e1e1c447f78ebb1c92142c0e885c108a91c4675d8e4909ae3fac2cf8ff08e1f02147ec41eda17a37d40e981ec8e03175c03246f5811e024c796467b805219ea371c0931f2919ee33d84888d87064c14e467b8872021404a886c810b008c04246698326334434c464d8c6e42c2131cae50276436a042c027010a098c32688d7011a02541578b671d4119361318085012a1934334867b011a0abc5b38e368cf7135c04690d116ce3d82334c08d055e2d9c7a8464da0c639dc26b90ac8c13023475045cf81223e822e0c48d0b0f0ffc1f48bf68aeb157c465441583a610522b8c0911b7502161318095010a0abc0488ba11696123422b8cbb1f5115ae78c8a771c55098e2ce80bf097602140bb82010ade142c0488ba1169612341318faf1c7a3eb42ee81d10ad5098e070847704c6084413e80e901ea26da2b7c095067115ae31988128a9f115c86e800321b5148e00c85230b9d021604a80848a87080409d44a5832a0fe62eb83f887e31744032429d84060a720e0c20303810f362e8894e85a318ec8604123832a175c3994085810a048c2cf802700460abe8688e7d1de6135c83441ed83262fba091c3f1010b02140918cb906c22e82091c123028f2e841e684a9094a0c3a091c50b00d2039e04680911e590216011812302ee16a428580e1004e2e845a582db0d1a129c0428211028e1b6c3688a7f05a20abc2c180e706360c3c0f68cb90852180a091c02302ee150c365850b01c2009c5d08b4b010a1344236821107aa048c1e285610792039a2a1d06517422d2c26884570b3a142c25b83c50abe0ec436d829f225e1e7412a8341214d14fe285845508a613441e483c507a9039e0f880e6879b2d2c5d0850b097212a41e640e7930226a456780e714290fc60488fb6879b0fc429c86d9079a1b4227dc0911f45135e0e88cfa86b70fd433442ed876228020bfc35b04b63fbc0bf863b09ad05fe1ad8fed0996096c27d8fef05da0fd41a685990b163fc40bf8fe90d1e301a27dc35b09f615d432b44fb84b63ffc2d1835b04b6182226bcfcd0b4a3fda269c48300050d6e7f68b050fb60d6c269825b1fde3f347f585a50a85134e2d3825b0a7e0d6e1768fed022223043c5871f1fb10c7e1db831e8273176c09c42ed89ae096e12d85a51f9a016417685b104b6168c7f58fed1f86044402b867a85db096c2d28fcd1fda044412d82ed00b231142d1867322ee05fc7f486cb099616bc2b842ed84b601647f68c450b4604447e38f6d0ade3f1436584d284b73fdc7f684cb00b204447e1854f05da1b8c6228b71008e450c89d9193227e19cc3b291771fd21b2c2b5858706b613ec38081d1038a096c0b5435b8d960d6c2e042ed8dc631145b882ec8b833d04801823f0781161e3658f450dea403a176c6c30b0e0bb43128fdc8a9f01647fb8b6f1fee3f0c08880591fda31142a7456f87ea2c622b3c477000504462658ff080b3132c7f68fc3022219342e080590ace16947e64567822219342b3867b0d01159e7ec85e30b3645843ed86730eca45dc7f4867b0d963fd427d8adb1e7901661a681951fb23fa42b7857700b20d942b38ff28cf716bc7f445c19fda132c7e181110cf63fb47e184cb022219347ec85c10dc7169c7e645c18aea1c3c340863f1fd215dc2e0464d8dc63ff2088cff102223f642f1836b0c99044608885758b463faa088cff11fb204447e685a71fd5044638786810bc6080c2ba85770392074429d83fd022218746398ff28e1f178c0ca837b059614ea27dc6cb0a261e9c22b84fb0e1e007c7198b571c9d1c3e74e8b571d851bd611f86f48e033f947ed8fe30d963cec11f85db0deb0d6c1e046e38d963d0c0458f788d9f0eec3a546c79fae18cc7ea46c386d6166c31687db08ae1144246884c8d7f178c2f346b7866a0c7462680088b27000c298c4570b25132e298859d1fee16742cf8feb1fda18242ed84ca8abb0fd42ae45318a6216747fb45598fce156409a45c19fea0de47f945319fda167c7f586b70a62170435ec0690ab2284235bcfed0b3e3fac355c5db0bcd19ee7fd86cb171519e610183f51942166c17087db0cf621522a1c5431fed182632b8fee86670fd4101863b092e215419981db0fb61822332c63b0cc919de33c867703b515261db81d119b10bb62a5854881330bb404c455d8146)) (q (ReplayFast.packedGroup 6 0xc7c3b085db100102ee06280ba82bb05cc15f817480b30c7c2a280e51d960c7c2a280e500b23df41ce815d0e9902ee1fe8b4c80b30c7c2a2805901ca3df202cc31f0a8a03941ce902f04ca167c81585db017602443d786330ba601623a6c09100b11ca62f185df20f5150613286390a8115162d185451df63bf4765831f059a1e2c75586d784ca1b5c394454590160c7c2ed839b10020ff4104874d21da1f9c2a2878b0ff91d361048639107a19e43c4874d00d1202e2d1859f063e1d842ed80650f16202c77d8ef51d96207c755480b90023ea439e8f7c899b2e2426687eb018a2cfa400c0650a8a1e2c1fe82090ffb4604062805e87373ec47d783fd07351fd6870863521b91fb6837863520e502ee03280bb0f16065441390188fcf0ff43f8884518da2e22327c4570c9d1dd610387748fcb3f5c0488f928f77128c31986810f6f02447d640c381863fca3d9c3fd1d411ebe7a3808b1ef91eb67b1808b1f550c7e2d3831e8f23039c79e478d9f4202447f4478781223fda3c0cfad01163d9222ec45d1eb11816859863921690c7e302831f20ae057417c431f8c0a19dc7c480911f9a21a454c8a9d0042115c81e90552092398c2f18633063d181630284ad0972139433b8a111d9e416482a8635160d1dc636586768ec7152c71247618ec218d431990ec8ec343a431c90ea8ea3439c31a90e28e9b13943b845738ae6327479445738116024479c416f84a215cc23b816f192d1816767905720b20e4c81e45d3953240b21eac46707a90c862338320845308a453241218b0a0482212c161084914f61e48cb2882311cc208451180261442205cbb908150b5e29e82d68b7b02342de4489812a1222009c01319350b561e48604859f19ac16740b185aa02c2072c16101c90d0e2ef83428813174c204473b81163d42238cf8701163d2a111c4f7054e088a090c12108e11cb62f184f722d11ca62cf8ef48e1b3aac0458ea08deb3ebc33dc08b1ecd19e67d8808b1ed10e4e1fe83928cef3e240458f4c86630dac19844b1832e12c2332c73b10661cb2072c0e50cca014a338c01f1cf909d61d882748cd3007c7354665810a0094048817e81cb03947d480531f2a018400f8e3c8ca702347ac4645803e39e2320c08d1ec1173e2d190708b5709146438c8323c5164604a802502fd15de0ca837a85c3072414f82e08a87090485c4537811636ea22ec08b1f4111167ad808b1f450ee606f8fa48667024c2cf8fa285d3024c6de42d18c4242aa072c053004a039214dc6e320d1098e37a8f5f01163e9a11ac04722d2450c2228358838f14dc243408f811e3eec0458f6a81cb071c042817f01ca076e36580e6838f071c04285cf02fd071e0ed808502fe071c25d809100a6007c2a48e3c841f39ec56d90ca83b7167c0ed40e581ca02140f6c33902fd076e04284fb02fd055e36881570db1071e042845d02fd0396042809502fd032631d90708133007c73d4067911a0dec6ca405380ce3b74042809900a6019c7788ef70aee3bd2033c053010a1ca40bf806701ca03220b4cf5101163e52072c0e519f6008424d40e5a0da08241fe848481934324252906680cf026402980850e5205fc86381ed21a221a4835845721b60804131878704aa452c856847308ea205a029c099010a1ca40bf80671dea17a4779886908ae21c42878edd0e1a12340ca8a6d0406072c02984ad1dde2f7c2c84053891a317c62d86b51df6056c77c863302aa0f0402981c080cf032404c80850e5205fc0ed8067032a05dc10885db04122b9453a87830f121e043c281c922c245dc89f832d02d2083c16881c7053e0b8411a86450c821d8c36c80e502ba008415740e597be085c5458b1f164a0a6c07242e1987221e464642d1a0d205743b69064841f08245728785065a44fc2ed81950f06083c26b81c7053e31d411a863300423a1211ad0d50a1e0ff4513420fa0d241c428788710c66056c8374067a1a241ac1008871091a143c1fe820f02ba42ec7d4806710aa03148e2420fa1be056c86e8633184e3ea20edc0c903da06542ed82090f062b940ed878883db026409dc0931f51032604c80850e5205fc0648ef081bf022c7ae40c9a18e419c26b80211cf5026606f8751010a1ca40bf81ed069a2f7c04c8edd1dee080c0e988570cd20ec41da8dab11d63bb204cc5ab0d6a082409d820f046a150c0e988570f32060403b83b92286465c3c9805f0192026211ac6b521a621c424682e90f25083e2ed906d20d221c43b6848d03261fcc6f283b1076a23ac831413b8b3a176c168813b066643920f6c1ed0b3e3bba0f6c75101be0214104859f217a2f7c832885703da0ec41da88eb214d076e224877081bf1d44042872901be05fa081c0030dd61d342ff40df81be176c2cf8eef0b3a3bec0ed8ef30a1e21c4246815b10aa040c77c41db8bb6199477d40df846a0b842ce80de82071f6c60040df8bb608243298103041e435c438848d04fa037c0ed420f8412176c1fb86b50ffa083c33b86788ca7176c272850f17121d8486b4103a0d241c4287887102b6040c83742e18b3a0b4404985e30cca3eba168c5db0cca41c211ac2d10b3a1e342cf820907fa176c85c90c10a1e21c4434845702b642fc31982350aa60a74170867102c6194a168c59d0f1a167c168867b0f1f008473c478d8b3e41923c3d18918c5) (ReplayFast.packedGroup 6 0x100e00b8fef215600840128e7d20d23bcc1f9c3b7057d01860a3817f030a100c2cf85e307e6008425f84cf00c2154c2c1c63b0b4640ba2a9c3b70f6901861db80e500c204cc87044cf8bc6008472b8e7f01ca3a1c31e82cb004a389225fd0ad204639dc53b80e522ee312485a4403830a051c0bf86e307e50fee80c80e520e50fce0108017205239f483480610b3e43420c2c1850b4e20da1f2c3b7025d061600b81848673008473e412f83a204ba194c25102f90c56010817e85ef176c57b42e183a203420e2c1d103890b3681080e521410afe34f916102a909962ed8a6a819b187c06641ab84022d120c2c5a7209d06063998baa82f727ec8554147812a0ce400bc5a3002d04f631c90fc80a7023412d40178b3e014c012801680fb41547318f4d15b6404200bc17b0b4e01f4267801707e606043b08147184e3dcc7d2813d1f61051e3b081468303415c7e6904d0446416200bc17b00fa169c2ee83f305f2039410180171f5e3ea47d68f7d0c66011c2a9913103922d1c0ba8dbb04761a2427340178b4e01f40bd82f907e6005c7fb86cb00e9005e10180e5099e014c41e8785227e2fdc0e4818102ea05c414986cb0652185c12b84e7048e0c5c2368a5d175e007c00b83e483030afc816417b9f2a01f4365873a80fb169c02981811f123e847ca80251f5217747d78f7300fa3eb43198185185221640e0855301fa464c12a878b054e07243b782251f6236ec26780e51f4a3df432d8fab02e205d40d5823b07f62dd203ecf731f523ebc2678fa504463ec403e8dbb05c2089203ecfaf04463ec40728f7d0406014c20182cd00fa06340d781ab05c205ec336826504aa458432d8fab00061bac2348b750d622bba132cfa90f3a20c48978bf70b6e0a7c0e4861f04c90b863c4878504aa458489f865b225e2fdc1708faa80fb3cb40b8824b0392236c5fb807d0f3a38f43a083b722990b3661481c10aa609548b0829f0392196c132cc751f550606029802505ee0c540c08264828f3fdc0a390ec84cb128c101883d0f161eec42c4181862a0bdc26781810f0e080c41e878b04ca10dc42c4265840620f43c58091059a3fe20c0c2030946133c132883d0f0a1e2c89f878d097e06043b981c9053e31d404882531fe50bde2d382f68a8b0edc0e88a7a8a8321c4287886910fe1bb40ab44cf804e014a201c053003e067a1e6c3b70ff50d862ed84cc863f432473d90c7079a409a0a6c63320dd01663198dfe80a7053402980591d7509b63198ef8829b014c05f4147854e070205dc0bb0e3a43cc26790f6817743d426790f880a702ec02980591ee5014e02985a301763e547d7831f1f6102ee02c80bb0cd6024420140bb80b21e1c02985a700b209cc108826d01223f340a382650412053405d8afe84db014c38480590b4e09cc1088091028f3fe47e6826504121bec581405980520162029c05904da014c2858ba1028e0d841d7405380b2142c011805317422d2c0ad81570cba05cc64a817481bf17445c0405980b2037c778452d90e2143c0ad44ad80423fb206fc05901be12b221bc639219d037e02c8fa5086e014c02c9067041209942ee8ca109521d7406f44cd8bba314225fc0911fd912e6073825a895b168c86644a98c66432a21bc0590b4e41321afc2a701f10c7e2ee82a70c722a92185c20f1eb9014e2d3830b00a60c7c77e8ecb1d9e3aac1af8efb097214343a9435f8bb218e48c186d6863f169c1858053063e0d7c21b84a900523dca254c4a90c6a18e47d784ad08a23eb423b80e68953176489d913f0e1612ea21bc541012200a4201c5a31fed0d7e7c4809100523f3218fcfb1012200a47fc431581223f62185c5a700a6016482690cf1de2168c86685411f49014e02985a70a1602145a58ba1097212a40ab858308060ebc0a384770ced014e2d38059204e014c826413d89ee04f215fc633184d067e8d6847700d209443a780b8818b11dc623405980b23aac2d180c482ab1e243ce80dc818b0c7c02c80c50b3e3bec77a82650bb602fc0458ebb1d4221c454c848d02aa3be2062c31f02ee09cc02c8efd1df61bec31c826504223b741018b030616053405dc0c7143d01662d185db00b202ec36586f48177016418f80c521663ebc2518315017600848cb8e850fd62fc202cc31f018a067c02c835f06f210dc7d68633057d10de132831486bf0c7c062819f00b20d7c7d084370ace1bac79685bd0a1e055c43844379f5a18cc38787370a2e38f21afc31f04ca031418ac3fd041213348c084e50f121e1422a845302ae13bc8b0832d09520d841af858300ba1a7c30c80710762187421b419f8bb6067c7d7819f062a1b2c33d4315863e439485984a3004208241298e850e560a2c838419f863e12fc2d783151f563e841da819f0c3e167c7d44315818a0c7c048808b0a8a0c543c6852d18310c564348a9908ae11743d983148a8b030c54c8f62897f0c7c25f859f1f563eb47d483fd0a89174e0b98ccd02e912fe18f808b097e167c3658f631eca3d843d98545841218cc26744bf841220f4898878b008e18cc871825321610e6e87d863521fd03162d180c507360c7a15fc5691f2905f60ae80b8818b0c7c06284b909ca1332062c059063e176c062808b04120afc0be9181031a326c25f42bf87fa1e243c29161065a2e2430d84e500d21bd437d8678818b))) (q (q (ReplayFast.packedGroup 6 0xfe02981ed002e002483285e3064a168485d400983da007c01f8e6900a60024838814d0b5e418c1db87c500eb1684835403f83da01d4004820f00a60e74119802504b6166400f831f007e0fd408c8e811cee066c2d080030a6239fa08cc3f50b320c7c2d081cd0c6642cc08c90de839b166418f801f007e0fd42d081cd076e028c3e2854e839b42c485785670ca500fe40881d3000205dc1fa8a01007e07343f482a3054207ec8bb88350b42059c0b58bd9237a0a0469c8746863f00942d784a3060718cc203878083373a143198e8280eb01d46f281ed00a60c7c3bb906280eb014c0f6823300ea168400f819a846f22e41aa419b8336074411b8dfb173e37ca11bc3f50eee1a6c856419b9b3e1ddc73b40758466014c004839d03da066c319802504b6156c03a419b803e066c0e885591bfe0fd42d0869b21b9066e2ac8e828013014c0f68009073a009425d825a8013014c2f181ed0606007c10782330012066c85984c91d09066e00485e30b42166c3ed8255044e08da004c5e30b5e01948c780091d0a43a41ad8adb09ca46ec7b34009802e178c2cd87db00ca1cac8c785af033614cc1d5851308ce0cd400484b70abe1b6c14f81c5044e38f2299c49b21c648641ad868b1ec50c0e1818de503da014c2ed831f0806418a18fc05303da156c0b443038606014c119801f063d13566fe8777215d0c7e2f185a1063e13241bd8df3033242b2181c1ed00a608cc00f85e30ab2168418f86cb06f60c0c1cb420f83da005c10784d5218618e486044d5841e014c3b081ed0b42007c2d7841b883618e486f90b3173e3a1220dd0e11d0e2e7c85a42238ec2088c31c8e010eee156485942238ab2380c3bb90b4841f014c0f68017041e419486190c1002e088c208c0251fd50c960f68017204a06641bd8644863f39fc5da8d9e846f3e847d4841b1c79083e02981ed073a0d842f3411986d61ef2029c1ed00a6009c11b90cd004a096c08c84a90ace1d6a08cc1ed204e168418f9067218e005c85b8c2910b2007c3ed918f041e3d7436590a906d604647d2431fa0ce16848638017216e0de400185dd0ff642a211bc027204e419c86790cd046e1cac00f8e7b03a2046c169c0251fd902668608f5b1cf218cc3a6405383da014c013863f002e104486490cd095230948bb9067219207b40e992191eba007c2d086cb063e42a2029c053004e432a029c2d3004e1354864853300a642a4833859903da005c85b85a1218e0dac0e9861f064a0262299c2d3004e014c854801f0b420c7a029c1ed0d9611cc7ae886900a5135601381ed002e1046119903485a707b420880270b2e0b4a21bc43721990b4e2d0801705a6115c85b90cd218e10dc31642d388a61144169853317b910460f680270b4242a4239845108e6104426a829685a70b4c14b86ad0d0d205e00b880b846640923efc0950fbd05e63ed81789007176c83a480183a617d223cc0030dd6042423c47fd97b22cd450047fb88ae18b23f5c5db21ae166c3ed82271f4d1f9e2d090d08f830fd41d247bb8bb61ecc30c47b5804e1dfa3d9c4470892054a3d7c1d11d35137e0b3830302d50b5616a84df01791e2685d88b910051e1e2ee906287b70f6c38b43cf879e42ca2e1c1d30b861c020f6c0250f0a009c0f64785804a122219dc09506751dce15387c08ea7177464545d98bb21774839474f811a05fa3a6c23f072d13de1fa84f68e7b18f483942cf859e303431a91248e77024c7d84737a1b218d486a4733a1a242ac8698a591cf91cbe8688a4121551c3e1b5836d1c211bb60458f5e8daf122c301469f9e92022c7c0433f86d60cfa344c36b0bb62b24442835a89ab1354169467b88b22e02336c5db0c330fd411a45418a5a1502119c2332031100e1b68900857f0edc5204233857e100c1fa839d0bba162c30c8ecb040e408c7be809104b6008472b83b717e21fcc3f580c7168103c607880ef04650afe01282be8c031154229815b02ae14e443f44f78df618e427b86008cd7123422b923a836f29443ec80ef036d196e16189e08caf123442946198806162c2ad87ae8c030a9c30042a5892a465c3ec87eb0f4d06d60eb84608307060c1528387036a46ea30bc0630dbe30b22e7c3ff140d17061ff8c3c8b171cbc8144583810a31ea157c36b055e2082267d1a5226633921cac36f072912fe1d881308807409c01482be87f70f241d5832106950afe2e08fc2855f240c5644185a27e1c2a0bdc3ff1901051e1ff8209086504ee030801707d10186030813b07060d1c1d885a3030a051c0bd82af0c76195c01285cf057e1c42157c13b030a0abc1f9c5e310950abe0308383068e0ec425f802505ee3b720bdc06102760e0c1a383b1030a051c00b8fef004a41a415f8ef28277051c0bf859f030a005c010802502f60abc09d863d07e6160c07281d11dfa33ec87043f39cae0394743413b802e06142cf814702fe008401282af02f6167c09d85e30ce645dc1f98a770e5d0fce72b82cb1c490abe157902882f7005c80c906907f641ac76e863d0e7901860308185028e100c267817b0b16008401286190c2e0fcc2d187108c3338942b4863b0b463a122c5c185028e162c29d86170b46195a30bc5e30aa5162e2f182010ad2162c3ae8c0682f73fa40128eed0ad2005c2d1817a899f051c0c280610dc6100a25fc1471fb1) (ReplayFast.packedGroup 6 0x10c43db428980ee06dc14485af05fe11d45b384510b621fb4192c48d01850bfe2de879085c311b42858ba10aea0f52144c0770b42008c2448237a1a2434c834800b07fe0eca0dbc1b7005208dc03b427da0d2178c862423782f20084407906705c239ea0edd0c72192078c83341b7823206dc0ed825a836f046400385a100ee0d340db83ab009d06de50b913b227e008c0db86cd08c23f620dbc4bb093611820bcc5db0bba419a077c82f2189021e0e88c4e809f14fc2d781bf196a0f2416a89190a721bcc29e83230815002e1978389212d001e043839d00ee001c6d5834d17be176c027800b0d3a3bb2005c00b009e021c003807701de156460586aa81df2a743864087800e3bc4014800a809f1bfc003c077010e0fdc003804f001603bc0db81790447176c34e417987ee05e4102c223216a176c32390b082f30d340fd85a121621aac85688b902f208da0dbc0770016013c04380ef07ee06dc1b685db0f7a176c1b683f70b1e196c2208338836f0fdc2a540ef869a37cc3dd8df90eaa05242d08dfa810f002c043804f00ee0d3429980ef06da00a45f383250b1e1f643ed8457065a21a426690cf0b361144833848d040e09f4360861a81df00a48544099893e3e82043c007009e002c03b82ff01de0b441b680870132169435181b681df01dc3c3836d010e026401484cc81330d3400183bf08ae163a043c34d077e27843ea9155005203ba003c0770016013c04c85db010e001c26a82050332088e35e845c840b37cc27183b5040a37ec189848d10e216741114007810e176c14484d50332001c83142899be637fc6fe83b5040a0c4c31a848d10e2380a043c5db07ee0a242a7808721a5153e1fb81990a97021c8554545a18a18f48674099801601dc2a28077005202648644545869a0efc6fe85a11bf6078c6f2452da19618d4867408384321cda027c0770106013c2ac807701060fdc02785db0a5a3e9c34786ec851337e4043c7b30a61020e02785af0b4a01dc005804f0512137c1a6808703761c5c1ed8083079239ec6fb90c517ce085c86690cf00e6125c37d88ef0e1223d226fc4d3010d11ce6fc863d1c050a26027800b00ee0d3450b85a5010e06ec1b283bf06aa450c023802905110efe0148be685132d448624099800e419a043c029011d013e23986cb00ee11cc144804f010e1fb433c863501323eb2043c28900ee1aac239404f851211cc005807710e22a7424683bf0b4a16842ed8793091e1fcc3ea8169076245dc26f81c903a2180c0cd8087009d0efe438848d153a1e4c3ec8169077e1eb229bc5371b6d0a26005847300ee0a2401490cb219e18d4833834d17ce082c614820709de017c0638fa48a67002c0148df6851300a44388a9d219637dc2468f5d047e0a242d090c688e701dc23985a503021fac2d2818100ee13ec23945318bb608d2296c7b309f7176c251c3f7046911ce19a800a884f074473d433580520fa2137ca1104de01a206ac6a70cbe035437843278bae20020a0c3ff028230a20dbc2c30649002e03b84bd00163aec6e3817f036e3fa41b680231c9207441ef41b79d76057c0038ff28017002c05f40ed8bc2100a005c00b097a01dc2b7809103b636ec04683ff01861234508845114863d62073c3ff0186240c2c7400b817e002c03b80e701da15ba0ccc3f706da1efa077d0cb218a099c85440e7801612f403b856f011a030c246845108aa11d42728f5d01e21dd2005c0bf00ee12f400585710b42081c1ff834d117206dc11b40c3840e0ffc13e835901de4712005c0770ade12f419a808d0016039c25e802303320744061853f079230ac26f8f651ed245dc03141999d0238dc0c1c3c91855002e048800b1f52039e0c180e6801706643e8842700161de2003c1d308c20f7c10f8797000e0c9a19acdff09460cd42398b67227e380c2f086352275128e0e880231b3d11ce19a811b16ce380a10fc3ff040e087c23040ed812203b47d2443b969619ac5d044318c6a10ea19ac08d1b6d0c961ff89e080ef0c9403b9024864b005c2c580778b4e0cd42d390651cf2074425184311dde0c9485b807707ca11ca251c5a7088911ce27291bb214d10c62d3854280ef42dc5f3820700ed0f8e270839886f304ec17d4315812a0c5219ac021063d0c962d38029063f13ec7f54301a17200a40ea42a3804639f2150c0290911094e1de80cc841f024c7d641fb8b4a14b2066c207019907e61d586eb05a9073600b858a826b005c37f411989120c02083c0271cf503fe013906681db3e843bb8dba8133156404586791eca18d435f40538b4a0022024c1d103a6390a01fc4550cd6114a004c05303da005c00490650bc64304812820f073a00fc6fa8645003e009412d8049214e152c31990bf013242f4001856708ae15147ad409983da005c004803f0c8a014c8328df5003e012485383b7073a009412d902503a2178c2f28253086207c41f187430e56063453c81c517f2041c076829f03f226ac57380ff0315012600b90250b5e42fc2038098807f00240f6801721824194812820f00a60e7401f8633217e04648538135217a168401280030ace42ec45c825b08ae11a47ad8601033201242a28503039230cc73c4135802e16843c4411980a607b400b800920ca178c812820f073a007c73c8473026a0de4365886909ca42f47ad89ed04b5)) (q (ReplayFast.packedGroup 6 0x25348988dab044a3bd2250c94d1df903ee4a68ef680d705dc2f280fb0b160b5c0358027094112a66fc822521a112860bb85e505ae3bf4041856d227644fc76e82030e160a2c1f0cebb0042389216bc01305ae08c21e1c0951d8d01ae1e190d901061284862806b09220f82250c3c3004a3bca1e1c73b0f0a0f0a1e3c11b1fd90f0e2f285971dba196431e86730eca44ec8db876b227e04cc77c86df0bda17c4089860f070101ae83490d5218a3fbc153846500d503ee20380fb053508c68d68c9b016e08c45f542ef82ee0824177438d87860d1c1a5848107190f0e1e383c3071a207224dc15d239d102e0b9817104760724205449991d635440258cbe81f7175c10084990eba03ec4a642d7890606ec64d871704a2173416b8662893305dc28880830bae2532249c17502e607240c6872488db18dc33d44678bb61322224c01721b1111e00b9068887f12a486644318362124a210c73d20d10b3e295800681f703ec167441b84661a7a05bc251016d1006200800680a7014c00340098012001a030c39d00c106c60d885ee881f058400341ed83da001a205c6350a2910260eb8408880f205c2c543f187fa155a1ebc3d709020d2a1f2c28b236604da1dac1f7079214f4420840b017a0c8c65543a587ee45a21d0cacd09ca324421f439787860f1c1c5c02f07160c721c4c46b125d0dde3c58076867f300424f836f06ed0c863198b2285e316bc1e4834b1966108419042d58afe12da150c635101d0a063ed82271d6509b61ff8354840b024c75641b7812a132a05ec0bd08420b52063c36b0b9501de3e987dd067d001e03b80070465013e2cc8e7d1c6e18dc3478e82800f16940038edd036e3bf403b80c7009e3bb40fc8ef10bbe3bec5bc84f702fe00843b141e38c123aea0dbc5a5000e01dc063804f1dda07e4778834d17be168477a87c5076a3bdc77d8eed0d1218cc2c98ef881cf1154229815708ae1952063c6ff000f078c03b804f018e06dc003802901ce0d345ef85a106c2008410285a5083610da102cb19218e132473f41e380ee013c06381b7000e00a407382052151039e01085a103f621c4434848d08ae039c65d906b218e0f9473f40e7a162418c85485e3164618cc2d290b2800f06dc0f1800702fe02440bc8077069a2f7c2d080e71f5103c686e863321bd039e1b5858f06aa115c3ec84530c923e92003c1e3036e031c003800100ee008c2d0826d0bb217940bb80e701e241aa073c36b07fe2c642d28c1101ce2dc2136c5a116962e8422b848d19763fc4061906a845319047f840f181e239fa0f1c04f0f1906de06385e500ee013c003800102ee08a413681b705020a8401081e2836f01dc1a6826d17be013c0db82f1218a176c58c87e685e30d345ef80930a623e920dbc077069a2f7c0db90aa850342a43d990aa84db00a4114c229071108de2e790cc8453031c2f28077009e001c000817700460bc40f180951fb203c472441e3a0d203c473e41a98932125c7df419d8bba200a078c1d10339031e027800700ee08dc06390af20da06a486483e51d02008412d80c301e212343e48774835341b400081770046126c0cec461043e0f7c3cc879706d602b48bb85c102d6059c1408228818f06740ac804f046e10e4003800100ee0d340bb8bdf0352078c063823704da00840ce839684db01dc0038237009e06740ac834d17be06a40f18439000205dc063826c83c71d5c83341a9a0c6074c0d4419d809e08dc03b8007004610e40008177142e0e8413683a5018f074c1ff820703c611841ef87990f2e0da48a19197015a45dc1ac805f0b82186c0b58167018e15343118675050212840ce879510110e960118e6907fe0ef42bc807484db0e940e9826c874b39a460d890317010e8683181d307fe06a60f183df043e42b41b28071035200621cbc07704b602440ac8b231f490c0e3298fe884db327c1f84237809e01dc1368237060642ac86990c509c61f9a181c077009e09b411b82a18b32024c224844715ba3e9211bc2a10046168411b42a18c42024c223844124760dac144c5a11f5109b60278077051209b485590d3218a0fdc207426d85120564049826c85130a8485590d3130e008c73e83bd0b421cba136c6191f4906de29890a8809f06dc027826d1de616bc77c86330b4a3bea136c5a50e2107e6014875883b709b477d404f836e001c2d081f91de6076c1d58077069a013c7788bdf0bb62c148b080bf02fe00842d78e251dba0e5c1d08745076230aa0fcc1b70bd1076e0db81db1de63bdc03b85a11dea0d343d483f10ba2187c61291610e5620d40fc8ef117be0e9471280210eb107e60148ebb1dba074c2e1811b0be20a7c77e86dd0a161b620edc1b700ee076c0148ef102723aaa0edc5f7036f001c03b81b703f2076c1d58289080e16bc289846d08ce0c7428282db06050a26014843107aa16641a68bdf051112ae4118e7c88630f5426f854487ab16940c043139d0618d474342898d1e098a0edc1f9036e001c2d08077069a00a45ef828903b616bc18983738b4a1d82189c5130d9616bc438848d06260ec41b984ab06070c0c37a4289804200a42d082370f66076a0fcc077000e0a240db834d03f205fc2b7840705fd07e61d585a1009e16940c081f90d450a261ea828900ee05fc04882ff0ab63e921eac289071315bc0bf43398b62) (q (ReplayFast.packedGroup 6 0x2e00585e507ae00c40a780fb050605b414d80490062002c2f280fb0a86053c041813880933154018800b029e020c7d384a1012200947f74031809200c483440498dc600c600583d700920f240df834b0e2e32cc091804900160f2438b80830052101c4758067053a02540184049880e002c0248c55014a02d41ed812f0d46168c86c806b0a8902d605a8083036e216c1b281b9004a06120dcc44922262b2c88440b5816a43440ca8e7d085a3bca0dbc083025f39f42bb90d0816b0f6c0418ef305964342052c0490b3e431486c806b850a42e2033c6c31bf101262c88049080e002c033871707b60ec41b0806b139e18f4867812f1d0d01ae03580a480cf0124203808306c20c5405a4049880e01241b0801f010e019c1994049880e0d8404382770b3e019c024416d879206fc1a58cb3024702f45dc83230de502d6032878b0e3e01ac3548e2c814b02942bb8e29026638c2052cf0f02663c8a035c2cb1026024c0e88e4080cf024c03388eb076244ec8c986a9140238fa033c6c30d5236842fd8da480931aa47498e8b07e2389a005c00b02c201ac262400b8536002c02483d921a50126203804900161a94032878b0e3e436a005c0490016101c0e980a5016a020c86881bb00ce1c5a05ac415004e3bca052c407001601240e980a5010618f40dd871721c2019e1b283b1032a17ca024c0b500160f2c0338087080e434c3528027009102d60338087080e130c3618e1880cf021c00584070bae19cc41a8067071e23ac0dd83b1014a009c12340a5882a024c0138eaa80cf074c0438701231e1a640338df8810f1674351406783a61c048c780868093024c75b80491025002e00590690dc6002e20380670b2e002c26281d3014a02d424181bb0e2e0d941d8812321a206541fc90d9218a3bcc012869708ca30da091c1d30ce6019415991770ebe1cac36e812322360a4488640b58106105486885770ce23bca052c0b503761c5c1b283b1014a2ba431e854515ea273c7d88025122a13cc25a40a58e2e0ec40dd83650906074c33982b322ee1d7c36e80a5024706540b685bb04761a4c33140b58106048c052c4151dea00943ef40878d320bea005c29b0016021c869400b80160e3c0dd808311d60ec42cb840703a61c04339872b106a021c12380250996046c86c4087810e00940db4087880e165c005838f0376020c03381f1010d002e20380670b2e002c2ce81bb06ca1c5c1d880b521a6101c0338597001616740dd83650e2e0ec405280b50d46007c14b40b58d460194395867322ee074c34c80b51c3a0a4470740b58d4619cc8bb81d30d3237d44938e00814b1a8c05290bd21a6011c8a182430c524452052c6a30ce645dc0e984150d3236aa005c59700ce101c04180a50432002c33991770d320a8470c40a5803e020c0dc80b5217a2aa42cd9161008e450c3d38684810f23ac1d880a50b2e0194121872b1e22021c40342a19b46386c70e83051c1d08662cb8219076a0a5e0498dc10ce645dc0248698843308640e98701231e1a6417487010e56024c6e182910776365a13bc0950042132a0f8c8eb076219cc41a81f1048e443c88f911d220e0a8478d4247882a107c19341f191d60ec40f88aa90487166c8b084d5048629aa0f8c673106a105419381f11e261b7c78b41f18b36458426a8021078506e605a910f1e36203c88340b58ce645dc0e984150d32080c6d782771b61019e203859f0372009c033842103e2120c1a2918b016907c62108027004602d41238029076241b4244832f213a04c484c40b598ae02d2033c1b90d4a009c2cf8407004607c41a28067001610943928ef280cf019c0bb847307b2273c48983f883e3101c2cf81b90d4a008c01380290912002c26f40b58d4a19cc3c1917703e230840b380b509b642820f8c2091c4506e62cf84070b2e04ec0dc842103e2315c33991771cd2308483641f183720c5422341b98276167c203829703721124005842521a6059c3be877b22c244fc3b590c51cfa0d0c36741b9852e167c20381b903e20f6631e90e683e304ec1ec41b9852e07c40bb859f027606e420381d307b2020c23984831226110454143d98b2e13c214bc5970b3e101c14b90d303a604ec212844900421dcc0bf42978b3e10bc24183d914b6168c14b442f8b2e167c203808309ee1414012842f0381141686d82cb0d0913de2cb867322ee04ec0e984150d32007c6d544df89ee14140ca872509bd141688c8635223513de339881322ee15aa278c59100cf019c278888d06f638ba278c81305961eba033c67322ee074c20a869900cd137e78e86351e410ed631b863d224d0a0e0a78283079206fc1a585bf19650a0e14190690dc60a0e0a780830a8604e486281dd82aa0fd43ed916105061e841aa41398efe04e40aa916103b904e609c8fb0872f203c76e4387929a3bc219dc94d1ddd0bae1e885f883bb13c4309414f890646b40dd8c9b0e2e094428d814f03b90b5e1cb834706960e1c01740fb85d603ec1e48717076903ee0bb82eb004e0b5c352808301f641b2175c59f06c205dc09d8231067600940078177027608c4175833b004a020c3c281848677020c1b0829b067612864a68ef28677024c4a68eaa85d705dc09d82310942009419d82ea894341cc1b0808309411356278874a830b3fbc0c2913a844b08946e344c9808e) (ReplayFast.packedGroup 6 0x138c2ce906a8147028c25d812788ae03264348fd880ff42a40a590628083182c54c91ad03aa0b640208126806b007403f8599019201fc1288035003a16642d1812f20ca124c0138eee825f00d403f8c9b003a166410d859d031a002c831906b0092026e0138edc80ff00d400e800b030201fc04d817d0b3a04fc02787dd1752009c09c4035825e00742cc80c9006a04bc00e85a30b32086c832412f806a05f400e4035803a00d409791ad193607a40c6815904ee091c64d818d0b32086c836824320d5091e8639067048e432213bc01d0b32002c10d9062848f0dac3324159825e00742cc859d0193086c064412f803a002c04d807f025e056409f836b02aa0fd4569412f825e0072121c36b0b8d090640887fc84631c6473e422d87761ff201ac01d006a46b464d81c9031a2fbc83387b320d1086e101875c806b0074005809b006a01fa064c0c920d100d60ac83f502aa00d43ed9161076e0d6437e84431cf907de1db8035806a055203fc64d2155007600e81f700fe177404ac01720c901fe0fb85dd012a086c00e807f174212345a58457044b32ec835409583ee177404a421b803a07dc00b821b0bba419210dc1f70bba002c00e807f004e2e84246850b004601a40fb859d0f0e06c45a5846b0d5e115c76e850907fe10ec0c6895f06ca148c6f242199742123428582db0d1a0c7446586db061e0a7c65c83eb08520d64158860283ef007403f8027002e07dc10ac33b20c907de00e807f16962e8424684570016011c2cd914304aa0d641f58cb907620d040f8c0650e56011c89880dd20c507761db85790b1237ea0eac477190906e61db886f03110256005906280ff01fc2ee8094829705543ed91610c5d0256425807f803a005c832801d0d56419a00ec01d001e41a200ec14b00fe1b8c00e802702f2009c012801f012a075200ec1b90bba168c0bb801d012a166c4a682551d763be422c834107c200a41db8ef08373285c04a81b9003e009c01281d59fda154c72441b9942e25342d18efb184e3aaa0d6c0290275052e0a583f30dc5061676e855120d9052e3da807f0296061412085dd008e166c4a6914304aa3bd4374836b08790616833809500523f620a5c14b00fe1b8c1f481851dde17744a64185830a16742ee80470b3625348a182550ff23bec77c849710d60e820c2cc9b04a21bac675414b8dc6285c425407f8016188200ec59f003901260248ba8803b326c12886eb0006198423e8c610295003e2ee884a80171b2c00580e5080e003c00e817700fe05f60c085a30e6242e2007c00f001605b60728406805f0394812400f801e05dc005807f02fa06e4013837f02da00bc50b81ac82fb003c00e859f0601003e0bc817d003a003c09d802503aa42e2007c17d030a00940239131001e077404a84a883bb08947f841b9803a150a0c2c01d0b3e150a0bec17700fe05f409d81850b4606e413e81dd0bc641bc6f2906b20e212c47ca41dda19a432c7d290c7096237da0dcc29b129a3be477d8ef31d563bd4432821a836f01cc100815507fa2e0a0d6c047226213241778edc830b167c0be40b5816a3bc20bec01d20ca42dc2b48eee82f711ec529416d86fe00bc2738383071a12041b185070ae900be10a81f7079200bc28383ae828f438c31b90d2803b0074091c025023101c6156832b091606b2027c72b0f16037200ec00b01ca05dc203807100fe051c09c802100160d34038817701ca101c03f81470052166404b83bf0412056402782a500ba01cc091800b01ca101c0a3817700fe126409f81810b32026c108801c82b3432c31b90c4828f01c40a38029001603942038edd03ba3bc20a3c14700e102d60ac80b4828f00a400580e5080e05e406c8569072d03661c39066816b2534833407f816a05b2038c00b01ca101c1a6817700fe03642cc814702da060404d802317be04fc1088203086601c4091416d8906004c623414781b2002c0728407016a04be2ce818081b3278c03f800f0016039420380d3142e253203fc0d90b3201fc00580e5080e05dc09780130302026c108813f00e304e400ec00b01ca101c0aa84ef0fb6080c27c834d09260ffc126835500ba0d940388349045a02bc00e827f031a0ad426784050e0a0a7c2d68b250db60eb410b413f94364342097c0d900fe002c072840702ee08c40978123028e04e64e68ef282470c446fc40d98016036403f80e5080e0d340bb813f002613e41c6857d0d6616a428387030272048a09fc00b00fe039420389e3025e04fc2ee84c8827f051c6f241398db61b441e486ef078a475434841238af6141c38188ca81b3048c06c412f8fbe4342091c5db01dd04762ee908c81b303bc40789e2813741a431b906e80ff00ac00580e5080e06c40bb82d70b3a141c06c836500fe0f241d783eb0ac6159410883550fb21f6c89f809b0daa1bbc139830701f7122c17a409b853e026c0aa8fd8813744bc76e817b1f2901fe0bb800b01ca101c06c82d70a0e15ec05a8499069a026c0ba817302fa1f0c03f84d90daa158c1d7409b8016039420380b505ae141c2bd824d1186026a06cc0b505ae12640df834701b21c84283857b0137026c38388ca81b30c5c12683e7027e10c408440b58376171464d40a5823a036438d406b985605d43a4917280cf430c31a90be80171b2c0054049a32a2b42018c2eb0715))))) (q (q (q (ReplayFast.packedGroup 6 0x394302859d005242b40ca814a83bb01bc007840701ca0772037c06f00161112037c00b00de16bc131406f846a00a4005800f046a101c10c8225082a091c01183c9059608a4475806e848f002c3d64235801e101c11282190016039412385af011e0fdc142823521b1091e0ea82250432003c20381630402002c0bb82590422085c5ef8af882c7080440981630f050866112800b0432098c007840701ca0bc400784070b5e03943a88761094a090e2ce87f48433002c1218262842b086410a4243844a002c0ea82430402003c20380e502ee096429683f7050a084410b8f6921d608fc57c424384e20ee2112c1d50437002c38641d583aa07dc16842198f66151210ac28521b107de005826283e3132c804415d801e202a037c065231e01bc0e886990d7605aa037c00f1b3e01bc1ae413d8736057409e41d5804e003c0ea80e520460796072800f0016106a0eac1d503bb42a4853828521690756012800b001e12e20bec17d179d071e64982fd1871032e06280ca836f3bd423f8ef6835f305486f417d811a2dc2079c3f70fba1fc431587928197122c5f0817c818b06bc1254061a17201846fc400f818a06dc00781c68107178c0239197074a123c1fb805f01e6032c0108f72801f003c041414b9dda0c34267400f801e005c0a58444838f003c1dc41c1850a3a1a0dbc00f02d106ce01282fe81b7163406d40cf879202f41a58cb1019d067e0458f9c82bb18fc0ae419786d61d520c2c55d0d5505f615a848b098d05be2f082a70c6a322a0aec633073505661ab835902160dac4028dad07fa381a025c1b31aa2323c1c788eb04c2012c65641558b5e14fc1708b4a822b1b6c071810481db3a1c31e8e7c81bb29540e340d99d0e0a1473d40c5801e02d601482fe8107003c13140678f962e9200ed07b0c6a41e2007c01d0106013c005800f00ce01fe85a86352161013e027819e80cf002c00790630016003c033807f2151019e005800f004e3bb400e90b502fa418a01bce871c4a06ac724400f8106005c00e8037003e013c06e800f181614b403387ed07ee008407a85b0801f0074041803701ba0d8400f8017042a0074007803701ba0d8400f8065008e450c05a810d03660364062856919122fea05ac01d010600dc06e83610b364584076804f003e02d40c2894d1d763bf41d48ef681db008401b40dd804600da062c72b0f16037476e404182b241ba01bc083018a010400e8339018a00dc00e80ed004e0d8442540eda0e639a47ec83cd01fd00de04180c50082007419c80c5006e12f44a68758818b020c00b801d018a067c03380c5004a00a400e81e50fda07dc18940c5803a00a41b08083004a005c10a8083004a00a40cf81e5003a0d842cd825522c2031476e81b91c4903162cd91610ad22c2c3cf40a381ae16141c4408982e20f9c08a8014809f028c1288069009e300c5f2404f88ee0944333400f801e00de00e85d8801f002c0bb8083009e003c858801d216a18d40f8400f82ee020c0278017003a003c85f90c320ca18d4425400f82ee020c027801d006e003c2968777041d003e01b8089001e37da044c403010500de0138036801f02240078de481130fd432d404f82de0312020d1ad00d207540aa81e7187500de01b801d001605dc83190b51dda02242f0875d043242c201bc0370106005c00e815d009e010420c8df521863bbc85d81970bc2133a020c04f02ee020c0ae80c5003a01046d58efd181603b2020c1770106031400e8201008217644a640418fea0104107415d803a020c01b81c1009e057475d8efd054e06da0e0d1ad00d228440ea82d90aaa30ec29a80230a3106de60581c082bb00742ec804f040200743ae894d0b3a1d82027c037003a37942ec8edd0106005c832804f235a01a40ea826f05b230ec0119066809f020c00b9065003a1fb42014037804205dc041815d018a038400b801d012e00a41b081e5006e086c0bb8083018a00740278c0b1dea0afc712404f82ee020c062801d07ee25340ee8312806f1fb400b8037036e013a0aec02102b902d600e852d0169086e85f90c31dde086631a894c841f37fc31a8e0283cb00741b0852d01b100de68687ed1dc239b468b90891bd20edc039916f14d601942cd84e909da0fbc3a182550fae00dc5eb82c506e2045a027c7ed1b52013c6ce41b786da1a742cd83f704aa2f5c711415d810600a40b78083002e2f7c00e836102ba07948328df51dde06dc73c41e58106007434e8de5050a380a0aec01d06c2020c00b8df7216e14b4425865b07fe3b8a0aac25102ba0752041c01d02aa020c2cc821b084105560aa801d20d243642f0884a82fb17844a64159a1d63be40d58ff482ab1b8c00e81550bc21cea0aac84b0dc505362f183b70e460e8a051c24d03ca05d203fc01d0e52212a02cc20f21a9013e1fb8b1c80830ddc5a3403580b2380200ec01d001600d400b860b0082013c0148b4b08d60c7c5d0848d004e00a42cc807f0d02028c319814d01863be2051cefb018641c203fcba1091a2d2c22b859d04320894831404f806a005c005804f214e419485b807f1cf2007c0108bdf1dde03d47f5407f82aa01de12a91610371013e00e80350082013c21f814b029a41c2027c00b006a007403f80a30296013c03b812f8b3a431a051d06707ea028c734801f1dba1db40c6810d20da) (ReplayFast.packedGroup 6 0x1694074c0db1d9d038600482ae81b7003c0b640098bb6002400b85dd0535022e0b9817503ce068a004c0090bba12f2041c1c11ced002601484cd00520fa4004802901b6020c2d0887110d20474246808b033a115c1b7923a801300a406d8a170106000419a84cd0b4221c42d2850f10d207ec4068a9d09a2055c25b80090dde15fc2b080d302520e6408283470bfa105a06dc0e10052036c17c40e1a09a036e06d800f0b06176c007902681b703942ec405f80be410206cc1f507a211e204bc6ef03ce093408f82de810b0a5414c81728107176c041800f0bb2021407285dd2039020e50b808300a6020c0bc80970bba379204bc023034a16845d68ae302e6025c1e48027017a0d2c5fe80bf8cba043a04bc097034a326c3f78ae30046009c04ec8db17fa036c16340978b4206940b985a5175a169c01185d9012e00a405f8027013902fe2ee8594813b166404e80bf0126127c779814120d102fe2ee84891f2d027604e80930bba3e7a04ec5dd2135025e2d380290a1618040518b73021e114437b8452811f068c24587e28117177483e408781223e32041c5dd207901be3f7848b02e205d412781a280d303940a5406184e60c1a020c0411e9d017e007901b01ca4222020c08b1f1d00e61e08815155500de0ec822c805b00e402f86c300c2010401180690072017c032872b01ca00b401b81ad1b3d01a6013804080c300e402f86a8808300e402f8065231e0184016804101260de41ae81631d55010601c804100be0184072802d0d8604ec7018df702660edc00f8d9e80c300e4016801700be018486286a90545018601c805f005a005c1a686c300c1017e01c80e5005a005c2d186a2808300b400b82d1005a005c0fb4039801e0734016c05f005a39e402080e50072019439580691dde4694010841880d300b4322405f808200e4354405180ee166a01cc02d00a200e40728ae921710146016804101ca430c31a90bf00a2017c85b4051805a01040288eef01ca430c31a90bf040201bc0168fa3088a02440348feb09ca1e3c0c4916317f1017e7d18445012201a42868fea80a300b47d18091082101060168039801e4092016c06f0296010431f8083010e00b401c802302dd00e631f8027005b014402f80ef00be00e401681cb059603d425181f080bf008401cc08f012e00e4409805f084d00e677880391c49023e33991770b361d0404784ab00be0862028c01f00a202740a18097017e07444d740bf8ce645dc0b380bf032a044204ec09d03a231a204ec0e10ce645dc89d91b7227e166c3a0816702d6070c6458191031e07fc15b809d012e091461f87a523ca47643d891fd05e60aa438a8d37022634c204ec08f095602742d540878296020c04380d9004644ec89f80e500521aa401b40d9804e021e037814b0106039404380d901d22c8c0d590ce81d31aac77840d981b2204c591842681b31d8c778408780de052c041801f00a20394007802504b6023404380bfa27644fc0728c8b02361c9c01c90ce810f074406c40838106008c0a580e5010e08542a240878106008c04340a196e202445bd4087810e010400780a104b6024407480bf04de3e92074c08d03c603d47ae40a18042020a043c01f010701040a580e500de020c07680e9025e135c04380a0825f273c779408380de052c0208083029a01a42868027050e0744034850d142212340bb8091025d05de0e885871d75053617f814b00de01040148082825f161c75540e9804e020e31f812f0106025c5088069091a13940a6817703a203a42c38ef0829b04bc041806909ca025c31f817701d23e9404882d281d3074421c9167029a31045c383690a4e0aec07481b9874e118a041c083025d05de07280d8825f03942a2854901d90286868863d21c1020e04180e51eba0a147b4408398ca020c3be825522c2022c0dc8fa4810707440728a7702d6020c1db809d014213aa041c12f086d01060a5808302ee008c0138029008105be63481d110261bfa020d13b227e0394020803703a2204c77e816f1d7507067418e7d04ce367a0bbc0830046052c072876101060c4c0138c0b09ae090a041c06f029603940ea808302ee070486781ab003e3bc20d5d13b227e06ac25641c1810601bc0a581d502ee00b40e08021003e072c25180f51fdd072e4e8853a8383052c072800f0396096c07a81c0839701bc0a5808303aa00840bb41c183820a1477e41c180de052c04181d5003e05de89d913f01ca05dc8678e7b03a2204c08d82d31de105de04b80e500be00e40e0408380de052c0ea867322ee166c12a800f02ee09640e580831eba432c56f8b850a0208fc0c683651bee32645ef82170422080c57c408380de07540a581cb008e44c489d913f003e1c3410091a50106209a0e5c67322ee0c2c0ee805f808e44c489d913f0b36458427787db0402204c1fb83a517f61e7c8d2882719ca2fe40e781cb00be14742a3836906ce0b8c13d8c3518621cd20eec67322ee166c3a081dd0433027401c41dd81ca07020eac06f02960394296833901ca1524010831281eb0fdc07a40398ce645dc89d913f0b3645843a081d106f62c741db803900760e8c0e2869902d6063c1f6807901d214841608769022d02760e883b7007602740b5414b801e08ca037c00f03aa101c0378eed03ba052c40981d1004639da0a5c00f080e)) (q (ReplayFast.packedGroup 6 0x1f6c08f406d80a601c40364083804a1002020c053010601c400880408107008400281fb006100462d2805300e20042020c04100db0cac8e9826280b31694010806d000a05642468871030205bc8aa818101060162036c005007100460088870808316940298021008201b40c0808b21aa19b4865406d80da05d2045c5a5008205bc8aa800500a62b8c01080838106022c0b79155008e450c04b90ad03c6431a04bc34d0292160431490b2811742ac86290d1076e05e2020c05315c6169401080050b4e00e685d90bf1cf2430485390b7029218cc0204011851e143c01c886923a6023c235832b002212da038c1e1034205c2036c8690a1e01b2037c0050ace16742a0406d81620452030d1d3011e000c375825108fa168433086d30e0a1ac202dc0530b421bac00181fb03c207a400280dd18f21fbc245832b038e1b4c27f870502ca16342434041876e042a01cc0050b4a1502018c003191a46b406e40058072001400580e500621f1a01cc00500a600c4827800500a620da018c00500a6005c36581e50ced0016018800510e2143c36585af0b4a009406981570dde1f8408a8417055a078404582b50346084c146818a80630014365800f0ced004638386da800b00940028039001e0104269905500524134767904b209e18dc27d40058072003c02084d3004200a4826813b0b460094731800502563b3c0c08dd900e605b424a83fd00b500160308041001e00e401484d30b46009482680050556004415a81ef0dae0ec4767818105ed004600280410492021407b80b2800b003c01c8041004a3b3c1eb801102f60c7426985a3030200a409d803120aa008400285ef0526063403683470bfa0422002c041002205ec002810500c2003c01c80251d9e134c2d18181005204ec01890550042174c24580b102e20d240c6806d86ca01bc6ec406180820f5c008817b063a0014014813b0062008401c831906360ab438381130ba606f436a80b100da05c2018c0390b3a01040d88071012e03ec1eb80310e0e0514012821100c1010601c800f0081036685f90c1039642ea06bd1d3065501be0378bbd0e72011a037ce85033a39fa01cc0d30b4a00a42d085a702d20c5c18c831b055a2f6c06c8181004a01bc10b803901ae0204023816d03f202b48c983fd1712139436d86f901c6053410384c1210a420434a908681af168406c80d30b4a2dac16783ab04ae02ac06b8005022900e601281890b4a16840b482ad01b2060418c8bdb0b4e00a4037821700ca1cac02380ad08c2081c0e4817502e208ec0c681870072050410183ff035212cc8884039a20a440c01c9100835306a40a041898052419a0b4c08f04c500461be801082031234272818880671b2c00b844500661b2c0aa83b880671b2c0b483f50d9608a4074820703ba017417f80f310e20084395848d15aa0d3c08081c9076200cc2f5861d0c063a02114c6cb036508960468fcc843700248254219a09a08560049066800b14bc002402d803e3b3a004c0090059014600480508073002401c420580120e92033c00900cd080e0048b088403002423640c78012031a0ffc009064107e6004880e83ef002424741f580120e520f9c009164506660048198838b00240e241f18012185a0f5c0091201078e004855283bb002415241db80122e1a0eac00922cd073e0048ac8839b002427a41cb80120f020e1c009163106fe0048278835b00241d141ab80122cda0cec00915550646004882a831f0024570418980122b720bcc009148105de0048a2882e700243d340658012019207ec00901f905be004867282db002489d416b801217c20b3c0090be9058e00486c8829b002430d414b801218520a1c0290ae504d601481830ae504ce0048402825f0d7c7674041873e0102094c233202904862008007034a2dac5718a1903e616940f5818a8223002419f410f8dfe043c77c80ef000d043e003863f023a0d3437f8111034a2dac5718bad021a16945fe8401021e095c22880d70dcd04466d58009023a168437f80e90c7e302c00381210222166c3ed835503f204741a68bde824303a431f80cf1de2156c386411f8012166a08ec1351ddd044e0a28104811f474c245808f02e1042e0049220808f0024023406f8cfe16940378ef30d72044c08e8009092e18ec07e80470ce61fdc8a1915508960d041ac84e507620fac1d785a10215044e22b84590225047624b863b06d6047491d851f1df101be08f8f011e3e1684004806f1df218cc78c869501fa1dbc0908f0d079202f4327834a8243002477c8281180101be003806f0dd60c6c0e385a1017a332c27281f501b23c340908ee4823f047c35c4121839209d208fc5a1040a001c08f8ef900de036426982ad0285047e24b863b023e04741b281bf0a523bc208fc497023e0d940df83471e1e0ec41a7411f823e3c3c0148630823f002431d84970586213208ec00918021a5407e80470fb612743b383510cfa18342da411380063be2065c1c70195029605280e9002e3bbc6d58eed0d4203bc60540a58eb2044c08e80a50e1904761ce85e50e1a30ac23a81211885044e003821b1d9d029623a80a482230db41b78f0281eb00f446d40ef81d2013c38640ed97fa29745a540e9802e3bbc0fc8ef10d5607e407480171de203b45ef8009018e168477a40ed81da076c2ac8eec81db) (ReplayFast.packedGroup 6 0xb400180571c0616947008cc1004e043a02bc04906da07ac024805300061ddc1b9804f00060ee42d2802902f9012602485a10b4a006c856800300fe03f424e90b121660f3c04c867c809300ac119801b000600f6027845c805b00b4015801702ba40f400185a5182100b60169067005212f2016c01b20c600ac00b815d207a0fd40e18074805700ac004802d20d6000c839803d1dba08241ff871d0b3a41c201ec02b0012006c831801f1cd2061407f4031803e3b72016c02b0012006c831819500ae012404d90668057006c0b080530056412401880650e56000c82c802d209a00a47e6835f02363b3c0e88108805b0584029846703e600b47314031806205840298003007316745bb403180360584029802b209241441b580310072398c0e883df1d9e00f43ce8077020100f60e880030036412482c81c502361b147e681d50052413201cc16100a6038c0108fcc8063006c0b0805320a20384824402b82c2014c81e401b80561dc40048031001600e41fd801b02c216bc00187ed042a3d440fc8edd004a1d3a01cc0390056006c2d7800301ee00bc01a8135012e3b3a01cc01b0b5e000c01a802b00b202440128fcc806b002c00490731ea23794837819300b500ae00d816100a5006e00d802b0b4a00d2015c01b0056014a01ac0030b5e1d8400d803100a600d42d0801a806b034c00b80cf002200d423a8c2b07ae06fc1a483d1021e0f8c012892e806b16bc001801b0062014c06780110ec20bfc01281f9021d00c600b8031216e060c2224031887200c42d78017217e000c861863520ca18940488411023900ae069801880371dc400b815c8007000c365800505fd004600b80b08007017c00280170056000c00885a5034a2dac086801b01462dcc52e803c8037017c0158011010e06940868b6b175a16943008257003613f42818295081a1142008c05f001e001417c40038056004402f800f0b42167463e8c8f0476000c82a810501fa1dbc073811f22c2003c272850b209a06b473140038056017c63e859d0b42004400780030196049422b84e5209a076c731402b8072008c002850b1742022c02f800f002200ac5a5845702ae0b74300802701d200d42d09055020a022201ac0170b52023c18d808101821a0412e80f1006a066c0a48073115203ac47240c1802e22f40e740899bb204cc07b4039811600ac008805f002e02242d08039018210fc0998df68073430485d90bf0072052428b819c81831ddc01a86891bf5022e008805f000a16940078089004e2e84074848d207a3f3406180f68113003c8268dd90eee03da015c0050ace0bfa008c0050022159c1814011805600442d085a5002e3e8485890b3214e42b40888df28057004402f8005034a2dac571810d011203b4015408980be004404385a5002e009c85390a921623e84859849f0c6614a2043c1a5021a0222008c01100bf021c029808b0d6a005c119800900bd022e04380530115021e043805301ba039406080d081bb03740728053000a005c2ce810b0a162e845a582db091a129c22b830f075e0fac0718fcf06a63f4a085c0c102fd034607280051f9605fc0e880270a162e84074815b0d8e034206ec05301ca4122043c053000a021c06e80e510c2044a06ec08700a6005c0ae9012810f101c072805302522e84826810b000a044c08a9055002e021c07280050fca18cc0ff80dc8253014c072800502261234094904d004608f2094c0e500a60014089810b022a41540948017010e07dc06ec0dd1d9d04a631987e4822b000c23784690d6e049408a904c824b159c2858600822b000c22b86eb0ace005c2d486010c4e13942ff83b119c1042e002805301ca042c089c17f00463912085c59d01ca014c00b8091021641347c681971f21042e0118e388213007c73141058c66415a017c7ed001200bc82c41038a1a4252062c05b1d3d021610383dc807b114c4648450803316bc2d286cb0036144a00ac1a50b42005c5b58ae30b4a00f400c8015010a2dfc26e80af0d960e4416a8450811306942d08ae3018a326c04e8b7f11b6009c57680890472040a00dc1a516d6054452e801b03150406013904c80ab070c0bc8b2107ee043c02a40618016018207dd04b1bb2066482940f7802e086c83240e38122016206ecb4f0122007c71c40d9802e3bba06bc3f70fba1fc43c98863095d016e31a805a816738246d88e111c26381c387812481633e946fb90c7219a432c08890b681570fd4132409783e64132033ce6320a6412c0338dd88117005c094408381b6254203ec4d3029d01c6007904c80df002403e406d88ea1144080845280d337bc2d78de680c316bc7aa4041808240fa02dc38502dd01667c480091f2901062d7905480633e9c00b8fa2805f18d482a4011801e4122002c0110b4200bc41b802f0022001401880290b3a01bc2d08021209a415c82a9049207a398c3198050806300bc82785a1002100be072800f002208cc2cf9024802300bc00b801101b61eaa017c0110062412c007802e806301a4008800520924144014904d173e00847314011805200140298021002207ec018805b03c2035c03040118b4e014c2d28021000a010400881e700da01645b581a5004a2ff4041823b04ae02ac087811509ca01c485c80d9217e11648534071830208141f440598b4a00440c0802500b2))) (q (q (ReplayFast.packedGroup 6 0x11d412680a900860d2422780a7174d00be019802d803a0004001801f215e42b473b81d7004e0904854402b805600043b890488057002400ec02d003a16bc01987ec803b0074119802b001e169481e402b800600b408f9161003a08cc835802f00563ba484f801f004e39cc3e09092805741ac00e8233005a000c017811f0fb600dc7738027005500de835801d046600b4017800102da0cb40b7875f023e1f6c2d7861f006e01042da803b0d2a0fd484880271df1010630f836506de0d1c1d8847f039205c4571818d143a01a201dc97d06a100de30f816f0ebe047c8b0800f00823b3c34a85b506ca0d1c1768100805f003c0018037208a00bc823403783e605bc3b285af000600dc851909f21260ffc0aa81f5214a37c40d2840a806f047c3ed8003005e08ac7cd402f82da0cb40b7875f07fe0b9c60d861f02960d9433783470b6e0ec40c6842b08fd00b60009062803b41ac000816100a60072015d08f044e3e6a00ec01d0082418c2d7819f00c10076001801d005640fc76790450c3e00b401790590c6a1b7c0b782e7106a1d942d9865102d500be0178470805b00b482c802f1e962b7c3bc918f2286035c677822f209900be5b3806d209900b631a820b00b612345788f4a80570654016863509b600ac0058ede805b036c7758083005a0ffc242402b8c6a136c062401d8c7e000c0159077207e0654072801d02de45dc61086688057000c00f802b005e411401b8100805f065400580e5005e00b47ab885d212a02340148fe6805f000c31a805b02de104c7a9402b9cc2065400580e51c6a016c73a4001805600047d480210e2500ae0158e7f000300040158e6900020dac01d802b19522bec0838e248003008c1b5803b0002007c8338b0d1db90006000821915f600ea000c00100a6007c077836b195200ea000c03b000208cc57d8053005e008c826402f81ca06542dc802f02dd01262078ece800300ec00f836b0092000402a8b0d0149015600f80230076005c5ef90671de2081c198404980762bec01d8049003e0cdc0018017002a008c6f58db1040e02ca024c01f001e0dac7678b0d004601c201dc00321b6000c836802b00760dac0b080031d02007c77b83df040e2ea41ff87d9092a44fc196805d01f2170411082b90846077c3d18023041a4324111807a8077000c029803b20a500ae00d802b0006436c7f98029066e1e6c3e290c88077000c004906c803700fc0eb801b077a00ac098805500920d040c787cf0e7e44fc3b581fd00760a2c54f8137043a108c16482e505521ee4106846100f218442c4404983ae0ef4321845b08be0f9409b883910761d04395803b153e0aec0244055807e075c1de801b026200ac380875301be05dc3a1872b08b6117c370803b0516012608b82e523ed01160048fcc807f006c31f802b007e139402283bd15ae2d9409387ec808b00fc0158048807f00fc0158fd8807f114c1de845706821f3c8c987c10311006e1de801b08ae0d043e791930f8200fc00d83bd08ae0d0412a80450056015c02a850b0a1a16747f381ab1fc901567f6805503561674849405780360ef422b83410f9a450c022906708aa1234677809a807f011464483bd0036115c1a087cf23261f04022802b007e01267ec850d20cd006e02283bd0056006c229845109ca12340ea80570b92012202bc3bd00360cf402282550f9e464c02c845309ca07540158fd908a6000c43480550a1a03540d590928037015c36e836b06da01141de801b02ce07240ec805f1bda407c0078ae32085017e2d08233001e35446eb401b88a6139401588390ed645840d680490b3a114c00d816c80b300ac02f4057808a00ac02c916100ae017e7f1845309ca14340d6909080af0dac015801708a611442728555035a015c024401b80363f947f686390a163f9a00dc8690a1a006a02cc36b008a00ac3d4845308a2123402c805f0192304202fc4e518fe054c024405988a2123422984e51fc614340a9909080af167434140558a1e040a024d08d0a1a3f7a022c3bd0056075c024804500761d0441c81370a4a1e741458a9f05ca0af4204864b0dc9011602483bd005610e40228137107220ec12a872b067a2a7c1b482bb00ad011602a809f0089015616483bd00aa0cf41b48057813e149c0dc4055877a0954204404983ae0ef401583410f9e095439f913f0ed600ec1458a9f026e0b9420482c90c960c22015c049005610d2024c4bb012206147d2802717420c94074402d801e000c166402b8976000c15380911f56016454f879d04aa2964144401ba12a18e48494003803603dc00d801720ca00ac012810f0036005c2d290c10006430c0148393216d00ae00d8017063d006e00d802b002e0574024800320b200b4032872b0d5641340148027025e3f3200dc02b002e057402490110036412400190590c6a415402780551bb2050c03883f5030a398c63e80c720a1015600d802b002e057402490490006404482c863520aa013c7a68777209a00a411240518c0e01546fd40498092014c016800300ae0694571810d0392017c03287530e5611840878027004a1c9c02883c7219d017e029805715c607242d285a1009200b400181af06d60f7c08780250141015e029800300ae017c107804f0a6d017e00180571c060124016805f1bee0fd4055872d076e371c0108d9e80bf) (ReplayFast.packedGroup 5 0x41ea402d812600b200ac015005500ce00082d08063101c0188407001e20da018c001001e413a017c00104c500b671e8fab04023eb2015c0010535009e00580b70e2e06ec00984e107a60e6200fc3c9017a02fc1a5401d80020fa200dc0210033000408c4017906e000482740118002150a005c48300fa0ca2003c00b106d000e77c8eab1b563bec0888ef48003001c00c8027002200040b08053000641340808029174201241928fcc800700040138019000e000c0b0805320a6074c00b8ecf003e398c00d87c120921fa42d7802a802f327c06b400180021684008802d01d2001c00c800320a6005c0aa8023003900b600380190002000c2d090530ee2412400d8108802f001c1198027003200040018017209a081c07987710e5641241c08ca501f5004601380190002001c00180110b42414c82c802f046635440e4802c805f001c00080190022168482c800320a6009c0e9802d805a412400d8e63003e3b3c660859d20ad00b62d788eb097e4152008c00700020064001802f005a004482690530b3a1dc45bb86a1209100be00c80010b423762016c02d0032000c00b802f0022008c033402f805a006401785af209200f4029402f8002168401380190006414c82c90550dbe0dd4248802f20ae1bec0b182a700520112017c59d000100b6008801900720002013c0190002168481e4019801200b400c802720c500b600b800102ba000c004906d01ca41cc2d7800b20de1fb401a8f510dbe05bc130823f0eca21da015c6cb22ee01ba013c02700460852013c337000e002400c800320da1754018401d9cc6006c8244019800e000c8369063007e39a2008c5a10001001e00085a101ed000600b800120ca000c0008017217a000407b80170002001c85d861f0b5e005c85f80530066430c31a80630dbe07c43af87ff195d001e0008017000e004485390bb002e000c85e861f003e03641038023216e2f7c5fa40118002004406c80070006005c85e90a71cf2094c85d4011800e00040018017217a429c73c90bb03ae0ef45ec883900ee009c85b4007812a00060038033005a001c074801d0002004200ac21f14720f7a008c3ff040e000c7d090af215a0ecc42181d7025a39dc0108fe8800f00ac0168007003a000400180110d96013c2d28018802300ac2d2802b005a001c00e8001000600442d78605002a03ba008c02d003a000401780110ec20fd4614835b01561f6c27283b108aa195c1a3402f8006006609e8eed002b081c1ff80ba80230064015802d000e00540118010803300ac0168007003202d4008402d805e00ac016801f0006005c0298027004a00640d98c2b00d6)) (q (ReplayFast.packedGroup 4 0x2b40b6813f001a04e2001c0010026169c00885a1000600541b283470762007426280010056006c09f80cd0461006e015816d065a007c00d8e7e803f06d4015401d800200ac09c8e251dee075c0db4015800200ac00a81391c4a3bd477b841d051606345884015800200ac00880150fb2450c1968047027e0036006801b840e28ba00ac26d0021004e01585a70022043c01a81f9023e1f6c2d2815f000208dc86240038002048c2d38001000607b45b5828d0b4a2b8c5d681a50096004412f80150026060400d8bfd024202bc00f810f0322009a00ac00103da2b8c0d2801d0139000e2d0800304d609a42264003800600540174003800200440c0800303f2046401480b0804f000486590c7218a0734866401d800207b40d280f515c5005600081ed034e009a002c031080e00cc002802e801b00040a34005800200b400281a50b4e2b8c0e4800d0246043a006c015002100162d08001005a0064002800d0b4a1a8a006c02d00320084012810f003a326c128818d0052011c8a1811f0b4e004445e8051001a37da00ec16f22aa006401080290b4e00e400e402d806e006c0168c9b04a21fbc0d2849a8073000400888bd17ae070201bc0370b4e004201bc001006e09443f78b6b0936008408c40378b4200d40b79155000204640108732806b) (q (ReplayFast.packedGroup 2 0x600b805302c200142038007001e000c1cf8000800f001c000c001001e000c8274007800e000e0178001000607b438b8483235a0944005804d0171000e00180250031000e00085a10b4e0044009800d0006008c010803517be047c0b687db22c20cb44f1802b02e6432404290c6801b00040158799227e) (ReplayFast.packedGroup 0 0x80090055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32229 : (runProg 6 (evenMask 217) (s32229,get4 s32229 0) p32229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h67 h75 h85 h89 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u51 := (R u115 Z2575 115)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s32229 := ⟨⟨⟨⟨⟨⟨Z141,Z3713,Z7455,Z141⟩,⟨Z1160,Z5186,Z1160,Z1160⟩,⟨(R u55 Z1997 55),Z5990,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6837 u25 25) u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z400,Z3879,(R Z7654 u85 85),Z400⟩,⟨(R u32 Z1424 32),Z5312,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2180,(R Z6188 u85 85),Z2180,Z2180⟩,⟨(R Z3025 u51 51),(R (R Z6987 u25 25) u89 89),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z660,Z4900,Z7770,Z660⟩,⟨(R u96 Z1605 96),Z5530,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2332,Z6426,Z2332,Z2332⟩,⟨Z3234,Z7130,Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5058,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1847,Z5749,Z1847,Z1847⟩,⟨(R u112 Z2475 112),Z6656,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3498,(R Z7311 u75 75),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3767,(R Z7507 u85 85),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1215 32),Z5225,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R Z6040 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u55 Z2843 55),(R Z6885 u75 75),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R u9 Z469 9),Z4749,(R Z7681 u85 85),(R u9 Z469 9)⟩,⟨Z1474,Z5372,Z1474,Z1474⟩,⟨Z2212,(R (R Z6248 u75 75) u85 85),Z2212,Z2212⟩,⟨Z3075,(R (R Z7042 u25 25) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z704,Z4929,Z7830,Z704⟩,⟨(R u96 Z1648 96),Z5561,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2352 48),(R Z6470 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7157,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1016,Z5082,Z1016,Z1016⟩,⟨(R (R Z1894 u5 5) u33 33),Z5787,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6723,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3528,(R (R (R Z7343 u25 25) u75 75) u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3823,(R Z7569 u85 85),(R u69 Z281 69)⟩,⟨(R Z1328 u25 25),Z5266,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u9 Z2093 9),Z6092,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2950,(R Z6926 u75 75),Z2950,Z2950⟩⟩,⟨⟨Z519,Z4779,(R (R Z7703 u25 25) u89 89),Z519⟩,⟨(R u32 Z1531 32),Z5413,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z6300,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3118,Z7076,Z3118,Z3118⟩⟩,⟨⟨Z748,Z4977,Z748,Z748⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5603,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2390 112),(R (R Z6522 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3378,Z7193,Z3378,Z3378⟩⟩,⟨⟨Z1044,Z5130,Z1044,Z1044⟩,⟨Z1950,Z5837,Z1950,Z1950⟩,⟨(R u115 Z2662 115),(R Z6774 u75 75),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3616,(R Z7382 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u69 Z328 69),Z3860,Z7612,(R u69 Z328 69)⟩,⟨Z1369,Z5291,Z1369,Z1369⟩,⟨Z2158,(R (R Z6128 u25 25) u89 89),Z2158,Z2158⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6959 u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z618,Z4861,(R (R Z7722 u25 25) u89 89),Z618⟩,⟨Z1572,Z5463,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z6344,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3176,(R Z7109 u85 85),Z3176,Z3176⟩⟩,⟨⟨Z883,Z5029,Z883,Z883⟩,⟨(R u115 Z1808 115),Z5691,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2434 112),Z6584,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,(R (R Z7242 u25 25) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z1134,Z5160,Z1134,Z1134⟩,⟨Z1972,Z5879,Z1972,Z1972⟩,⟨(R u49 Z2699 49),Z6812,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3654,(R Z7429 u85 85),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3724,Z7468,Z161⟩,⟨(R u55 Z1167 55),Z5192,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2025,Z5998,Z2025,Z2025⟩,⟨(R u55 Z2789 55),Z6848,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z405,Z3883,(R Z7659 u85 85),Z405⟩,⟨(R u32 Z1431 32),Z5331,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2185,(R (R Z6192 u25 25) u89 89),Z2185,Z2185⟩,⟨(R u115 Z3033 115),Z6992,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z676,Z4907,Z7781,Z676⟩,⟨(R u32 Z1628 32),Z5537,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2337,Z6442,Z2337,Z2337⟩,⟨(R Z3258 u119 119),Z7139,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u115 Z980 115),Z5064,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1857,Z5759,Z1857,Z1857⟩,⟨(R u112 Z2479 112),Z6680,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3505,(R (R (R Z7321 u25 25) u75 75) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3774,(R (R Z7515 u25 25) u89 89),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z1221 32),Z5231,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z6048,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2887 u119 119),Z6893,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z478,Z4758,(R (R Z7689 u25 25) u89 89),Z478⟩,⟨(R Z1489 u25 25),Z5381,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2226,(R Z6254 u75 75),Z2226,Z2226⟩,⟨Z3081,(R (R Z7056 u75 75) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z723,Z4933,Z7852,Z723⟩,⟨(R u96 Z1652 96),Z5565,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),(R Z6492 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,(R Z7175 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z1025,Z5088,Z1025,Z1025⟩,⟨(R u69 Z1901 69),Z5801,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R (R u115 Z2626 115) u119 119),(R Z6736 u85 85),(R (R u115 Z2626 115) u119 119),(R (R u115 Z2626 115) u119 119)⟩,⟨Z3566,(R (R (R Z7347 u25 25) u75 75) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z288,Z3828,(R (R Z7578 u25 25) u89 89),Z288⟩,⟨Z1347,Z5271,Z1347,Z1347⟩,⟨(R u9 Z2102 9),(R Z6108 u75 75),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2959,(R (R Z6935 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z528 9),Z4812,(R (R Z7707 u25 25) u89 89),(R u9 Z528 9)⟩,⟨(R u32 Z1535 32),Z5420,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6310,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3127,Z7082,Z3127,Z3127⟩⟩,⟨⟨(R Z773 u75 75),Z4998,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5651,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2406 48),Z6534,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3388,Z7206,Z3388,Z3388⟩⟩,⟨⟨Z1095,Z5136,Z1095,Z1095⟩,⟨Z1956,Z5849,Z1956,Z1956⟩,⟨Z2672,Z6783,Z2672,Z2672⟩,⟨Z3620,Z7404,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),Z3866,(R (R (R Z7636 u25 25) u85 85) u89 89),(R u69 Z340 69)⟩,⟨Z1395,Z5296,Z1395,Z1395⟩,⟨Z2165,Z6138,Z2165,Z2165⟩,⟨(R Z2998 u114 114),(R (R (R Z6971 u25 25) u85 85) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u9 Z624 9),Z4866,(R (R Z7730 u25 25) u89 89),(R u9 Z624 9)⟩,⟨(R u32 Z1576 32),Z5477,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2303,Z6377,Z2303,Z2303⟩,⟨Z3184,(R Z7116 u85 85),Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5036,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1820,Z5704,Z1820,Z1820⟩,⟨(R u48 Z2456 48),Z6600,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3455,(R (R Z7247 u25 25) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z1140,Z5168,Z1140,Z1140⟩,⟨Z1976,Z5956,Z1976,Z1976⟩,⟨Z2749,(R Z6820 u85 85),Z2749,Z2749⟩,⟨Z3661,(R (R Z7434 u25 25) u89 89),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3758,(R (R Z7490 u25 25) u89 89),Z186⟩,⟨(R (R Z1197 u85 85) u119 119),Z5203,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2029 u119 119),Z6012,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u55 Z2797 55),Z6857,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4734,(R Z7664 u85 85),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1446 96),Z5338,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2193,Z6212,Z2193,Z2193⟩,⟨(R Z3048 u121 121),Z7004,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z680,Z4914,Z7801,Z680⟩,⟨(R u32 Z1638 32),Z5543,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2341,(R (R (R Z6452 u25 25) u85 85) u89 89),Z2341,Z2341⟩,⟨Z3264,Z7147,Z3264,Z3264⟩⟩,⟨⟨Z991,Z5068,Z991,Z991⟩,⟨Z1865,Z5766,Z1865,Z1865⟩,⟨(R u112 Z2483 112),Z6708,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3512,(R Z7326 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z262,Z3799,(R (R Z7521 u25 25) u89 89),Z262⟩,⟨(R u96 Z1238 96),Z5246,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R (R Z6057 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2892,Z6900,Z2892,Z2892⟩⟩,⟨⟨Z504,Z4764,(R (R Z7694 u25 25) u89 89),Z504⟩,⟨(R (R Z1514 u85 85) u89 89),Z5395,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2237 u75 75),(R Z6272 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3103,(R Z7060 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z737,Z4946,Z737,Z737⟩,⟨(R u96 Z1656 96),Z5571,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2376 112),(R (R Z6503 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R Z7180 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z1030,Z5107,Z1030,Z1030⟩,⟨Z1924,Z5817,Z1924,Z1924⟩,⟨Z2647,Z6740,Z2647,Z2647⟩,⟨Z3589,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z300,Z3832,(R (R Z7582 u25 25) u89 89),Z300⟩,⟨Z1353,Z5280,Z1353,Z1353⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6116,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z2968 u50 50),Z6944,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z588,Z4819,(R (R Z7712 u25 25) u89 89),Z588⟩,⟨(R u96 Z1549 96),Z5427,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6320,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7097,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5012,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5671,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z6552,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R (R (R Z7227 u25 25) u85 85) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1101,Z5147,Z1101,Z1101⟩,⟨Z1962,Z5861,Z1962,Z1962⟩,⟨(R u55 (R u49 Z2682 49) 55),Z6797,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3639,Z7416,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z353,Z3871,(R (R (R Z7641 u25 25) u85 85) u89 89),Z353⟩,⟨(R (R Z1409 u75 75) u89 89),Z5301,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2169,Z6152,Z2169,Z2169⟩,⟨Z3006,(R Z6975 u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u9 Z631 9),Z4880,Z7735,(R u9 Z631 9)⟩,⟨(R u32 Z1580 32),Z5501,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,(R Z6402 u85 85),Z2312,Z2312⟩,⟨Z3206,(R (R Z7120 u25 25) u89 89),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5043,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1833,Z5720,Z1833,Z1833⟩,⟨(R u48 Z2465 48),Z6612,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3463,(R (R Z7295 u75 75) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R Z1144 u85 85),Z5173,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1984,(R Z5966 u75 75),Z1984,Z1984⟩,⟨(R Z2756 u50 50),(R Z6827 u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3670,(R (R Z7438 u25 25) u89 89),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3762,(R (R (R Z7501 u25 25) u85 85) u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨Z1201,Z5213,Z1201,Z1201⟩,⟨(R u48 Z2039 48),Z6026,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6864,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u9 Z460 9),Z4743,(R Z7670 u85 85),(R u9 Z460 9)⟩,⟨(R u96 Z1456 96),Z5357,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,(R Z6238 u75 75),Z2204,Z2204⟩,⟨Z3061,Z7017,Z3061,Z3061⟩⟩,⟨⟨Z695,Z4920,Z7820,Z695⟩,⟨(R u96 Z1644 96),Z5551,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2345,(R Z6460 u85 85),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7152,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1005,Z5076,Z1005,Z1005⟩,⟨Z1869,Z5775,Z1869,Z1869⟩,⟨(R u49 Z2499 49),Z6717,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3519,(R (R Z7337 u75 75) u85 85),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3816,Z7534,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5253,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨(R u49 Z2904 49),(R Z6919 u75 75),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4769,(R (R Z7698 u25 25) u89 89),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1521 32),Z5402,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2241 u75 75),(R Z6286 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3109,(R Z7066 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z741,Z4971,Z741,Z741⟩,⟨Z1723,Z5582,Z1723,Z1723⟩,⟨(R u112 Z2386 112),(R (R Z6509 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3352,Z7189,Z3352,Z3352⟩⟩,⟨⟨Z1038,Z5111,Z1038,Z1038⟩,⟨Z1932,Z5831,Z1932,Z1932⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6764 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3595,(R Z7364 u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z320,Z3852,(R (R Z7587 u25 25) u89 89),Z320⟩,⟨(R Z1357 u89 89),Z5287,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2144,(R Z6124 u85 85),Z2144,Z2144⟩,⟨Z2985,Z6950,Z2985,Z2985⟩⟩,⟨⟨(R Z612 u75 75),Z4848,(R (R Z7717 u25 25) u89 89),(R Z612 u75 75)⟩,⟨(R u96 Z1559 96),Z5455,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z6332,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7101,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5017,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5685,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z6570,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,(R (R Z7238 u25 25) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z1114,Z5153,Z1114,Z1114⟩,⟨Z1968,Z5868,Z1968,Z1968⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z6807 u25 25) u89 89),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3645,(R (R (R Z7423 u25 25) u85 85) u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z378,Z3875,(R Z7649 u85 85),Z378⟩,⟨(R u32 Z1414 32),Z5305,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2176,Z6164,Z2176,Z2176⟩,⟨Z3015,(R (R Z6983 u25 25) u89 89),Z3015,Z3015⟩⟩,⟨⟨(R u69 Z653 69),Z4885,Z7762,(R u69 Z653 69)⟩,⟨(R u96 Z1600 96),Z5513,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2318,Z6410,Z2318,Z2318⟩,⟨Z3211,(R (R Z7125 u25 25) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z941,Z5052,Z941,Z941⟩,⟨Z1843,Z5743,Z1843,Z1843⟩,⟨(R u48 Z2471 48),Z6628,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R Z7301 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z1148,Z5181,Z1148,Z1148⟩,⟨(R u55 Z1991 55),Z5978,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2775,(R (R Z6832 u25 25) u89 89),Z2775,Z2775⟩,⟨Z3704,(R (R Z7443 u25 25) u89 89),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3715,Z7458,Z158⟩,⟨(R u55 Z1161 55),Z5188,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2004,Z5992,Z2004,Z2004⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6838 u25 25) u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z401,Z3880,(R Z7655 u85 85),Z401⟩,⟨(R u32 Z1425 32),Z5320,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2182,(R (R Z6189 u25 25) u89 89),Z2182,Z2182⟩,⟨(R u115 Z3030 115),(R (R Z6989 u25 25) u89 89),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R u69 Z664 69),Z4902,Z7773,(R u69 Z664 69)⟩,⟨(R u96 Z1607 96),Z5531,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2333,Z6428,Z2333,Z2333⟩,⟨Z3249,Z7131,Z3249,Z3249⟩⟩,⟨⟨Z967,Z5059,Z967,Z967⟩,⟨Z1848,Z5751,Z1848,Z1848⟩,⟨(R u112 Z2476 112),Z6662,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3500,(R Z7313 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3769,(R (R Z7512 u25 25) u89 89),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u32 Z1216 32),Z5227,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z6044,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 Z2844 55),(R Z6889 u85 85),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z471,Z4751,(R Z7685 u85 85),Z471⟩,⟨Z1480,Z5373,Z1480,Z1480⟩,⟨Z2214,(R (R (R Z6249 u25 25) u75 75) u89 89),Z2214,Z2214⟩,⟨Z3077,Z7043,Z3077,Z3077⟩⟩,⟨⟨Z719,Z4930,Z7831,Z719⟩,⟨(R u96 Z1649 96),Z5562,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2359 48),(R Z6472 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,Z7162,Z3318,Z3318⟩⟩,⟨⟨Z1017,Z5083,Z1017,Z1017⟩,⟨(R (R Z1896 u5 5) u33 33),Z5788,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6724,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3533,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3824,(R Z7572 u85 85),(R u69 Z282 69)⟩,⟨(R Z1329 u25 25),Z5267,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2095,Z6100,Z2095,Z2095⟩,⟨Z2952,(R Z6927 u75 75),Z2952,Z2952⟩⟩,⟨⟨Z522,Z4783,(R (R Z7704 u25 25) u89 89),Z522⟩,⟨(R u32 Z1532 32),Z5414,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R Z6302 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,Z7079,Z3121,Z3121⟩⟩,⟨⟨Z749,Z4992,Z749,Z749⟩,⟨Z1749,Z5618,Z1749,Z1749⟩,⟨Z2401,(R (R Z6524 u25 25) u89 89),Z2401,Z2401⟩,⟨Z3380,Z7196,Z3380,Z3380⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5131,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1951,Z5839,Z1951,Z1951⟩,⟨(R u115 Z2663 115),(R Z6778 u75 75),(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3617,(R (R Z7400 u25 25) u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u69 Z329 69),Z3861,(R (R (R Z7633 u25 25) u85 85) u89 89),(R u69 Z329 69)⟩,⟨Z1378,Z5292,Z1378,Z1378⟩,⟨Z2159,Z6132,Z2159,Z2159⟩,⟨(R Z2995 u121 121),(R (R Z6960 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u9 Z619 9),Z4862,(R (R Z7724 u25 25) u89 89),(R u9 Z619 9)⟩,⟨(R u32 Z1573 32),Z5464,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6348,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3179,(R Z7110 u85 85),Z3179,Z3179⟩⟩,⟨⟨Z894,Z5030,Z894,Z894⟩,⟨(R (R Z1813 u67 67) u97 97),Z5692,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2435 112),Z6590,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,(R (R Z7243 u25 25) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1137,Z5164,Z1137,Z1137⟩,⟨Z1973,Z5930,Z1973,Z1973⟩,⟨(R u49 Z2700 49),Z6816,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3656,(R Z7431 u85 85),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3738,Z7473,(R (R Z164 u2 2) u3 3)⟩,⟨(R u55 Z1168 55),Z5196,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R Z2026 u119 119),Z6004,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 Z2791 55),Z6850,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3885,(R Z7660 u85 85),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1432 32),Z5332,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2188,Z6196,Z2188,Z2188⟩,⟨Z3035,Z7001,Z3035,Z3035⟩⟩,⟨⟨Z677,Z4909,Z7790,Z677⟩,⟨(R u32 Z1634 32),Z5538,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨Z3260,Z7143,Z3260,Z3260⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5065,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1858,Z5760,Z1858,Z1858⟩,⟨(R u112 Z2480 112),Z6684,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3506,(R Z7322 u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z3793,(R (R Z7516 u25 25) u89 89),(R (R u69 Z244 69) u85 85)⟩,⟨(R u96 Z1229 96),Z5233,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6052,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2888 u119 119),Z6894,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z497,Z4760,(R (R Z7690 u25 25) u89 89),Z497⟩,⟨Z1502,Z5389,Z1502,Z1502⟩,⟨Z2227,(R Z6257 u75 75),Z2227,Z2227⟩,⟨Z3092,(R (R (R Z7057 u25 25) u75 75) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z724,Z4935,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5566,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2363 48),(R (R Z6494 u25 25) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,(R (R Z7176 u75 75) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1027,Z5093,Z1027,Z1027⟩,⟨(R u69 Z1906 69),Z5813,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨Z2628,(R (R Z6737 u25 25) u89 89),Z2628,Z2628⟩,⟨Z3569,(R (R (R Z7348 u25 25) u75 75) u89 89),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z289,Z3829,(R (R Z7579 u25 25) u89 89),Z289⟩,⟨Z1348,Z5272,Z1348,Z1348⟩,⟨(R Z2104 u33 33),Z6110,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2962,Z6937,Z2962,Z2962⟩⟩,⟨⟨Z531,Z4815,(R (R Z7709 u25 25) u89 89),Z531⟩,⟨(R u96 Z1546 96),Z5422,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6312,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3130,(R (R Z7084 u25 25) u89 89),Z3130,Z3130⟩⟩,⟨⟨Z774,Z5000,Z774,Z774⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5652,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2407 48),Z6536,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3390,(R Z7215 u85 85),Z3390,Z3390⟩⟩,⟨⟨Z1096,Z5137,Z1096,Z1096⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨Z2673,Z6784,Z2673,Z2673⟩,⟨Z3632,(R Z7411 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u69 Z341 69),Z3868,(R (R (R Z7637 u25 25) u85 85) u89 89),(R u69 Z341 69)⟩,⟨Z1404,Z5297,Z1404,Z1404⟩,⟨Z2166,Z6140,Z2166,Z2166⟩,⟨Z2999,(R Z6972 u85 85),Z2999,Z2999⟩⟩,⟨⟨(R u9 Z625 9),Z4875,(R (R Z7731 u25 25) u89 89),(R u9 Z625 9)⟩,⟨(R u32 Z1577 32),Z5480,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2306,Z6380,Z2306,Z2306⟩,⟨Z3189,(R Z7117 u85 85),Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5038,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z5706,Z1821,Z1821⟩,⟨(R u48 Z2457 48),Z6604,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,Z7265,Z3456,Z3456⟩⟩,⟨⟨Z1141,Z5170,Z1141,Z1141⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨Z2750,(R Z6821 u85 85),Z2750,Z2750⟩,⟨Z3663,(R (R Z7435 u25 25) u89 89),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3759,Z7491,Z187⟩,⟨(R (R Z1198 u85 85) u119 119),Z5206,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2030,Z6018,Z2030,Z2030⟩,⟨(R u55 Z2807 55),Z6858,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4737,(R Z7665 u85 85),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1450 96),Z5339,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2201,Z6216,Z2201,Z2201⟩,⟨Z3052,Z7008,Z3052,Z3052⟩⟩,⟨⟨Z689,Z4915,Z7802,Z689⟩,⟨(R u32 Z1640 32),Z5544,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2342,(R Z6456 u85 85),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7149,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z992,Z5069,Z992,Z992⟩,⟨Z1866,Z5768,Z1866,Z1866⟩,⟨(R u112 Z2484 112),Z6710,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3514,(R Z7330 u75 75),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z263,Z3800,Z7525,Z263⟩,⟨(R u96 Z1241 96),Z5248,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R (R Z6058 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u49 Z2895 49),Z6902,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4766,(R (R Z7695 u25 25) u89 89),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1515 u89 89),Z5396,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2238 u75 75),(R Z6276 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3104,(R Z7061 u75 75),Z3104,Z3104⟩⟩,⟨⟨Z738,Z4950,Z738,Z738⟩,⟨(R u96 Z1657 96),Z5575,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2377 112),(R (R Z6505 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,(R Z7181 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z1031,Z5108,Z1031,Z1031⟩,⟨Z1927,Z5819,Z1927,Z1927⟩,⟨Z2648,Z6742,Z2648,Z2648⟩,⟨Z3591,(R Z7355 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z308,Z3842,(R (R Z7583 u25 25) u89 89),Z308⟩,⟨(R Z1354 u89 89),Z5284,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6118,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2970 u50 50),Z6945,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z590,Z4822,(R (R Z7713 u25 25) u89 89),Z590⟩,⟨(R u96 Z1556 96),Z5429,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6324,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7098,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5013,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5679,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),Z6560,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R Z7233 u85 85),Z3397,Z3397⟩⟩,⟨⟨Z1102,Z5149,Z1102,Z1102⟩,⟨Z1963,Z5862,Z1963,Z1963⟩,⟨(R u49 Z2686 49),Z6799,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3641,Z7417,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z354,Z3872,(R (R (R Z7642 u25 25) u85 85) u89 89),Z354⟩,⟨(R (R Z1410 u75 75) u89 89),Z5302,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2170,Z6158,Z2170,Z2170⟩,⟨Z3009,(R Z6980 u85 85),Z3009,Z3009⟩⟩,⟨⟨Z634,Z4881,Z7757,Z634⟩,⟨(R u32 Z1581 32),Z5505,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,(R Z6404 u85 85),Z2313,Z2313⟩,⟨Z3207,(R (R Z7121 u25 25) u89 89),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5045,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1834,Z5727,Z1834,Z1834⟩,⟨(R u48 Z2467 48),Z6620,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,(R (R (R Z7296 u25 25) u75 75) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R Z1145 u85 85),Z5174,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1988,(R Z5968 u75 75),Z1988,Z1988⟩,⟨(R Z2757 u50 50),(R (R Z6829 u25 25) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3672,(R (R Z7439 u25 25) u89 89),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3763,(R Z7503 u85 85),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z5217,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z6032,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6866,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u9 Z463 9),Z4744,(R Z7671 u85 85),(R u9 Z463 9)⟩,⟨(R u96 Z1457 96),Z5361,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,(R Z6240 u75 75),Z2205,Z2205⟩,⟨Z3066,Z7022,Z3066,Z3066⟩⟩,⟨⟨Z697,Z4921,Z7822,Z697⟩,⟨(R u96 Z1645 96),Z5555,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2349 48),(R Z6462 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7153,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1009,Z5078,Z1009,Z1009⟩,⟨Z1870,Z5777,Z1870,Z1870⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6718,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3521,(R (R Z7338 u75 75) u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3817,Z7547,(R (R Z272 u2 2) u5 5)⟩,⟨Z1307,Z5256,Z1307,Z1307⟩,⟨Z2084,Z6076,Z2084,Z2084⟩,⟨(R u49 Z2907 49),(R (R Z6920 u75 75) u85 85),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z511 u66 66),Z4774,(R (R Z7699 u25 25) u89 89),(R Z511 u66 66)⟩,⟨(R u32 Z1522 32),Z5404,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,(R Z6288 u75 75),Z2242,Z2242⟩,⟨Z3112,(R (R Z7071 u25 25) u89 89),Z3112,Z3112⟩⟩,⟨⟨Z742,Z4972,Z742,Z742⟩,⟨(R (R Z1733 u33 33) u50 50),Z5583,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),(R (R Z6510 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3357,(R Z7190 u85 85),Z3357,Z3357⟩⟩,⟨⟨Z1039,Z5113,Z1039,Z1039⟩,⟨Z1934,Z5833,Z1934,Z1934⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6768 u25 25) u75 75) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3613,(R Z7370 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3854,Z7590,(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1358 u89 89),Z5288,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2153,(R (R Z6125 u25 25) u89 89),Z2153,Z2153⟩,⟨Z2988,Z6951,Z2988,Z2988⟩⟩,⟨⟨(R Z614 u75 75),Z4854,(R (R Z7718 u25 25) u89 89),(R Z614 u75 75)⟩,⟨(R u96 Z1560 96),Z5456,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z6338,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7105,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5019,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z5686,Z1796,Z1796⟩,⟨(R u112 Z2431 112),Z6572,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,(R (R Z7239 u25 25) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z1116,Z5155,Z1116,Z1116⟩,⟨Z1969,Z5870,Z1969,Z1969⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6808,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3649,(R Z7424 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z379,Z3876,(R Z7651 u85 85),Z379⟩,⟨(R u32 Z1418 32),Z5306,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2177,Z6168,Z2177,Z2177⟩,⟨Z3018,(R (R Z6984 u25 25) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z654,Z4887,Z7766,Z654⟩,⟨(R u96 Z1601 96),Z5524,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,Z6414,Z2326,Z2326⟩,⟨(R u55 Z3222 55),(R (R Z7126 u25 25) u89 89),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5053,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1844,Z5744,Z1844,Z1844⟩,⟨(R u112 Z2472 112),Z6632,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,(R Z7306 u75 75),Z3491,Z3491⟩⟩,⟨⟨(R u55 Z1152 55),Z5183,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z1992,(R Z5982 u85 85),Z1992,Z1992⟩,⟨Z2776,(R (R Z6833 u25 25) u89 89),Z2776,Z2776⟩,⟨Z3708,Z7444,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3716,Z7460,Z159⟩,⟨(R u55 Z1163 55),Z5189,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z2014,Z5994,Z2014,Z2014⟩,⟨(R (R Z2785 u114 114) u117 117),Z6839,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z403,Z3881,(R Z7657 u85 85),Z403⟩,⟨(R u32 Z1426 32),Z5328,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,(R (R Z6190 u25 25) u89 89),Z2183,Z2183⟩,⟨Z3031,(R (R Z6990 u25 25) u89 89),Z3031,Z3031⟩⟩,⟨⟨(R Z667 u73 73),Z4903,Z7774,(R Z667 u73 73)⟩,⟨(R u96 Z1608 96),Z5533,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2334,Z6438,Z2334,Z2334⟩,⟨Z3250,Z7132,Z3250,Z3250⟩⟩,⟨⟨(R u115 Z969 115),Z5061,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1854,Z5752,Z1854,Z1854⟩,⟨(R u112 Z2477 112),Z6664,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3501,(R Z7314 u75 75),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3771,(R (R Z7513 u25 25) u89 89),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1218 32),Z5228,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z6045,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,(R (R Z6890 u25 25) u89 89),Z2866,Z2866⟩⟩,⟨⟨Z472,Z4752,(R Z7687 u85 85),Z472⟩,⟨Z1482,Z5374,Z1482,Z1482⟩,⟨Z2217,(R (R (R Z6250 u25 25) u75 75) u89 89),Z2217,Z2217⟩,⟨Z3078,Z7045,Z3078,Z3078⟩⟩,⟨⟨Z720,Z4931,Z7832,Z720⟩,⟨(R u96 Z1650 96),Z5563,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2360 48),(R Z6476 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,Z7166,Z3320,Z3320⟩⟩,⟨⟨Z1018,Z5086,Z1018,Z1018⟩,⟨(R (R Z1897 u5 5) u33 33),Z5792,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6730,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3563,(R (R (R Z7345 u25 25) u75 75) u89 89),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),Z3825,(R Z7573 u85 85),(R u69 Z283 69)⟩,⟨(R Z1330 u25 25),Z5269,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u9 Z2096 9),Z6104,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2956,Z6933,Z2956,Z2956⟩⟩,⟨⟨(R u9 Z524 9),Z4785,(R (R Z7705 u25 25) u89 89),(R u9 Z524 9)⟩,⟨(R u32 Z1533 32),Z5416,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),(R (R Z6306 u25 25) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3124,Z7080,Z3124,Z3124⟩⟩,⟨⟨Z766,Z4994,Z766,Z766⟩,⟨(R (R Z1759 u97 97) u114 114),Z5624,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2403 48),(R (R Z6530 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3384,Z7201,Z3384,Z3384⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5132,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1953,Z5841,Z1953,Z1953⟩,⟨(R u115 Z2664 115),Z6780,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3618,Z7401,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u69 Z330 69),Z3862,(R (R (R Z7634 u25 25) u85 85) u89 89),(R u69 Z330 69)⟩,⟨Z1380,Z5293,Z1380,Z1380⟩,⟨Z2162,Z6134,Z2162,Z2162⟩,⟨(R (R Z2996 u114 114) u121 121),Z6962,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z621,Z4863,(R (R Z7725 u25 25) u89 89),Z621⟩,⟨(R u32 Z1574 32),Z5473,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3181,(R Z7111 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5032,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R u112 Z2436 112),Z6592,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,(R (R Z7245 u25 25) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z1138,Z5165,Z1138,Z1138⟩,⟨Z1974,Z5934,Z1974,Z1974⟩,⟨Z2734,(R (R (R Z6818 u25 25) u85 85) u89 89),Z2734,Z2734⟩,⟨Z3658,(R Z7432 u85 85),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3741,Z7478,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1195 u85 85),Z5200,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2027 u119 119),Z6006,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 Z2795 55),Z6854,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3886,(R Z7661 u85 85),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1440 96),Z5333,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨(R u115 Z3042 115),Z7002,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z678,Z4912,Z7797,Z678⟩,⟨(R u32 Z1635 32),Z5540,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2339,(R (R (R Z6449 u25 25) u85 85) u89 89),Z2339,Z2339⟩,⟨(R Z3261 u119 119),Z7145,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z989,Z5066,Z989,Z989⟩,⟨Z1859,Z5761,Z1859,Z1859⟩,⟨(R u112 Z2481 112),Z6688,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3509,(R Z7323 u75 75),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z247,Z3794,(R (R Z7519 u25 25) u89 89),Z247⟩,⟨(R u96 Z1232 96),Z5234,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z6054 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2890 u119 119),Z6895,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z498,Z4761,(R (R Z7691 u25 25) u89 89),Z498⟩,⟨Z1508,Z5390,Z1508,Z1508⟩,⟨Z2229,(R Z6262 u75 75),Z2229,Z2229⟩,⟨Z3094,(R Z7058 u75 75),Z3094,Z3094⟩⟩,⟨⟨Z735,Z4938,Z735,Z735⟩,⟨(R u96 Z1654 96),Z5568,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),(R (R Z6498 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R (R (R Z7177 u25 25) u75 75) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z1028,Z5101,Z1028,Z1028⟩,⟨(R u69 Z1912 69),Z5815,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨Z2645,Z6738,Z2645,Z2645⟩,⟨Z3572,(R (R (R Z7350 u25 25) u75 75) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z293,Z3830,(R (R Z7580 u25 25) u89 89),Z293⟩,⟨Z1350,Z5273,Z1350,Z1350⟩,⟨Z2110,Z6112,Z2110,Z2110⟩,⟨Z2965,Z6941,Z2965,Z2965⟩⟩,⟨⟨Z565,Z4816,(R (R Z7710 u25 25) u89 89),Z565⟩,⟨(R u96 Z1547 96),Z5423,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z6316,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3131,Z7086,Z3131,Z3131⟩⟩,⟨⟨(R Z775 u75 75),Z5001,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z6546,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,(R (R Z7216 u25 25) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z1099,Z5143,Z1099,Z1099⟩,⟨Z1958,Z5858,Z1958,Z1958⟩,⟨Z2674,Z6787,Z2674,Z2674⟩,⟨Z3633,(R (R Z7412 u25 25) u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u69 Z342 69),Z3869,(R (R (R Z7638 u25 25) u85 85) u89 89),(R u69 Z342 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5298,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2167,Z6146,Z2167,Z2167⟩,⟨Z3003,(R Z6973 u85 85),Z3003,Z3003⟩⟩,⟨⟨Z628,Z4876,(R (R Z7732 u25 25) u89 89),Z628⟩,⟨(R u32 Z1578 32),Z5484,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2309,Z6384,Z2309,Z2309⟩,⟨Z3192,(R (R Z7118 u25 25) u89 89),Z3192,Z3192⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5040,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1822,Z5707,Z1822,Z1822⟩,⟨(R u48 Z2461 48),Z6606,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3458,(R Z7293 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R Z1142 u85 85),Z5171,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1978,Z5960,Z1978,Z1978⟩,⟨Z2754,(R Z6823 u85 85),Z2754,Z2754⟩,⟨Z3665,(R (R Z7436 u25 25) u89 89),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3760,Z7492,(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1199 u119 119),Z5208,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2035 48),Z6020,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6861,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4741,(R Z7666 u85 85),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1451 96),Z5353,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2202,Z6224,Z2202,Z2202⟩,⟨Z3054,Z7011,Z3054,Z3054⟩⟩,⟨⟨Z693,Z4916,Z7810,Z693⟩,⟨(R u32 Z1642 32),Z5547,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2343,(R Z6458 u85 85),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7150,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z993,Z5072,Z993,Z993⟩,⟨Z1867,Z5770,Z1867,Z1867⟩,⟨(R u112 Z2485 112),Z6713,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3515,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z267,Z3810,Z7531,Z267⟩,⟨(R u96 Z1242 96),Z5250,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R (R Z6059 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2898 49),(R Z6905 u85 85),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4767,(R (R Z7696 u25 25) u89 89),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1516 u85 85),Z5397,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2239 u75 75),(R Z6282 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3105,(R Z7062 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z739,Z4951,Z739,Z739⟩,⟨(R u96 Z1658 96),Z5577,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2378 112),(R (R Z6506 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,(R Z7186 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z1036,Z5109,Z1036,Z1036⟩,⟨Z1930,Z5825,Z1930,Z1930⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6748 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3593,(R Z7356 u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z309,Z3847,(R (R Z7585 u25 25) u89 89),Z309⟩,⟨(R Z1355 u89 89),Z5285,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6120,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z2971 u50 50),Z6946,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z591,Z4824,(R (R Z7715 u25 25) u89 89),Z591⟩,⟨(R u96 Z1557 96),Z5430,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z6326,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3154 u121 121),Z7099,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5014,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5680,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6564,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,(R Z7235 u85 85),Z3399,Z3399⟩⟩,⟨⟨Z1104,Z5150,Z1104,Z1104⟩,⟨Z1966,Z5865,Z1966,Z1966⟩,⟨(R u49 Z2687 49),Z6800,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3642,Z7420,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z366,Z3873,(R Z7644 u85 85),Z366⟩,⟨(R Z1411 u75 75),Z5303,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2171,Z6160,Z2171,Z2171⟩,⟨Z3011,(R Z6981 u85 85),Z3011,Z3011⟩⟩,⟨⟨(R u9 Z637 9),Z4882,Z7758,(R u9 Z637 9)⟩,⟨(R u32 Z1582 32),Z5507,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,(R (R Z6406 u25 25) u89 89),Z2314,Z2314⟩,⟨Z3208,(R (R Z7122 u25 25) u89 89),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5046,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1839,Z5731,Z1839,Z1839⟩,⟨(R u48 Z2468 48),Z6622,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3467,(R Z7298 u75 75),Z3467,Z3467⟩⟩,⟨⟨(R Z1146 u85 85),Z5177,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u55 Z1989 55),Z5972,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R Z2759 u50 50),(R (R Z6830 u25 25) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3677,(R (R Z7441 u25 25) u89 89),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z3764,(R Z7504 u85 85),(R Z193 u66 66)⟩,⟨(R u32 Z1209 32),Z5221,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z6036,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z6868,Z2840,Z2840⟩⟩,⟨⟨(R u9 Z465 9),Z4745,(R Z7672 u85 85),(R u9 Z465 9)⟩,⟨(R u96 Z1458 96),Z5362,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2208,(R Z6242 u75 75),Z2208,Z2208⟩,⟨Z3067,Z7038,Z3067,Z3067⟩⟩,⟨⟨Z702,Z4923,Z7824,Z702⟩,⟨(R u96 Z1646 96),Z5558,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),(R Z6464 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7155,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1014,Z5080,Z1014,Z1014⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6719 u85 85),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3524,(R (R Z7340 u75 75) u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3820,(R (R (R Z7567 u25 25) u85 85) u89 89),(R u69 Z276 69)⟩,⟨Z1325,Z5257,Z1325,Z1325⟩,⟨(R u9 Z2087 9),Z6080,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2910 49),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u9 Z513 9),Z4775,(R (R Z7700 u25 25) u89 89),(R u9 Z513 9)⟩,⟨(R u32 Z1523 32),Z5406,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z6293,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,Z7073,Z3115,Z3115⟩⟩,⟨⟨Z743,Z4973,Z743,Z743⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5586,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R (R Z6512 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3372,(R (R Z7191 u25 25) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z1040,Z5114,Z1040,Z1040⟩,⟨Z1943,Z5834,Z1943,Z1943⟩,⟨(R u115 Z2659 115),(R Z6771 u75 75),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3614,(R Z7372 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3855,Z7598,(R (R Z323 u3 3) u5 5)⟩,⟨Z1359,Z5289,Z1359,Z1359⟩,⟨Z2154,(R (R Z6126 u25 25) u89 89),Z2154,Z2154⟩,⟨Z2991,Z6952,Z2991,Z2991⟩⟩,⟨⟨(R Z616 u75 75),Z4859,(R (R Z7720 u25 25) u89 89),(R Z616 u75 75)⟩,⟨(R u96 Z1561 96),Z5459,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z6340,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,(R (R (R Z7107 u25 25) u85 85) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5022,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u115 Z1797 115),Z5687,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2432 112),Z6578,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,(R (R Z7240 u25 25) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z1119,Z5156,Z1119,Z1119⟩,⟨Z1970,Z5871,Z1970,Z1970⟩,⟨(R u55 (R u49 Z2694 49) 55),Z6809,(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,⟨Z3651,(R Z7425 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z380,Z3877,(R Z7652 u85 85),Z380⟩,⟨(R u32 Z1419 32),Z5309,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2178,Z6182,Z2178,Z2178⟩,⟨(R Z3020 u51 51),(R (R Z6985 u25 25) u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u69 Z658 69),Z4888,Z7767,(R u69 Z658 69)⟩,⟨(R u96 Z1602 96),Z5525,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,Z6418,Z2327,Z2327⟩,⟨(R u55 Z3228 55),(R (R Z7127 u25 25) u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5055,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z5745,Z1845,Z1845⟩,⟨(R u112 Z2473 112),Z6636,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,(R (R (R Z7309 u25 25) u75 75) u89 89),Z3495,Z3495⟩⟩,⟨⟨(R u55 Z1155 55),Z5184,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u55 Z1993 55),(R Z5984 u85 85),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2780,(R (R Z6834 u25 25) u89 89),Z2780,Z2780⟩,⟨Z3710,Z7447,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3719,Z7467,Z160⟩,⟨(R u55 Z1164 55),Z5191,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R Z2024 u119 119),Z5996,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2786 u114 114),Z6840,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z404,Z3882,(R Z7658 u85 85),Z404⟩,⟨(R u32 Z1430 32),Z5330,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2184,(R (R Z6191 u25 25) u89 89),Z2184,Z2184⟩,⟨Z3032,(R (R Z6991 u25 25) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z671,Z4904,Z7777,Z671⟩,⟨Z1624,Z5534,Z1624,Z1624⟩,⟨Z2335,Z6440,Z2335,Z2335⟩,⟨Z3253,Z7138,Z3253,Z3253⟩⟩,⟨⟨(R u115 Z971 115),Z5062,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1856,Z5757,Z1856,Z1856⟩,⟨(R u112 Z2478 112),Z6666,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3503,(R (R Z7320 u75 75) u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3773,(R (R Z7514 u25 25) u89 89),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1219 32),Z5230,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z6046,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2878,Z6892,Z2878,Z2878⟩⟩,⟨⟨Z475,Z4754,(R (R Z7688 u25 25) u89 89),Z475⟩,⟨Z1486,Z5376,Z1486,Z1486⟩,⟨Z2218,(R (R (R Z6252 u25 25) u75 75) u89 89),Z2218,Z2218⟩,⟨Z3080,(R Z7055 u75 75),Z3080,Z3080⟩⟩,⟨⟨Z721,Z4932,Z7847,Z721⟩,⟨(R u96 Z1651 96),Z5564,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2361 48),(R Z6484 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,(R Z7173 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z1019,Z5087,Z1019,Z1019⟩,⟨Z1899,Z5794,Z1899,Z1899⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6735,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3564,(R (R (R Z7346 u25 25) u75 75) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z287,Z3827,(R Z7576 u85 85),Z287⟩,⟨Z1333,Z5270,Z1333,Z1333⟩,⟨(R u9 Z2099 9),(R Z6106 u75 75),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2958,(R Z6934 u85 85),Z2958,Z2958⟩⟩,⟨⟨(R u9 Z525 9),Z4793,(R (R Z7706 u25 25) u89 89),(R u9 Z525 9)⟩,⟨(R u32 Z1534 32),Z5417,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),(R (R Z6308 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3126,Z7081,Z3126,Z3126⟩⟩,⟨⟨(R Z772 u75 75),Z4995,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5649,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2405 48),(R (R Z6532 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3385,(R (R Z7204 u25 25) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5134,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1955,Z5848,Z1955,Z1955⟩,⟨Z2671,(R (R Z6782 u25 25) u89 89),Z2671,Z2671⟩,⟨Z3619,Z7402,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z335,Z3863,(R (R (R Z7635 u25 25) u85 85) u89 89),Z335⟩,⟨Z1385,Z5294,Z1385,Z1385⟩,⟨Z2164,Z6136,Z2164,Z2164⟩,⟨(R (R Z2997 u114 114) u121 121),Z6965,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z622,Z4864,(R (R Z7726 u25 25) u89 89),Z622⟩,⟨(R u32 Z1575 32),Z5476,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2300,Z6352,Z2300,Z2300⟩,⟨Z3182,(R Z7113 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5035,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1819,Z5701,Z1819,Z1819⟩,⟨(R u112 Z2437 112),Z6594,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,(R (R Z7246 u25 25) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z1139,Z5166,Z1139,Z1139⟩,⟨Z1975,Z5942,Z1975,Z1975⟩,⟨Z2748,(R Z6819 u85 85),Z2748,Z2748⟩,⟨Z3660,(R Z7433 u85 85),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3756,Z7487,Z185⟩,⟨(R (R Z1196 u85 85) u119 119),Z5202,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2028 u119 119),Z6008,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 Z2796 55),Z6856,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4733,(R Z7662 u85 85),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1444 96),Z5334,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2192,Z6208,Z2192,Z2192⟩,⟨(R u115 Z3045 115),Z7003,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z679,Z4913,Z7798,Z679⟩,⟨(R u32 Z1636 32),Z5541,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2340,(R (R (R Z6450 u25 25) u85 85) u89 89),Z2340,Z2340⟩,⟨(R Z3262 u119 119),Z7146,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z990,Z5067,Z990,Z990⟩,⟨Z1860,Z5764,Z1860,Z1860⟩,⟨(R u112 Z2482 112),Z6704,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,(R Z7325 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z261,Z3795,(R (R Z7520 u25 25) u89 89),Z261⟩,⟨(R u96 Z1235 96),Z5242,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z6056 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2891 u119 119),Z6896,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z501,Z4762,(R (R Z7692 u25 25) u89 89),Z501⟩,⟨(R (R Z1513 u85 85) u89 89),Z5391,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2236,(R Z6270 u75 75),Z2236,Z2236⟩,⟨Z3101,(R Z7059 u75 75),Z3101,Z3101⟩⟩,⟨⟨Z736,Z4940,Z736,Z736⟩,⟨(R u96 Z1655 96),Z5570,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),(R (R Z6502 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,(R Z7179 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z1029,Z5104,Z1029,Z1029⟩,⟨(R (R Z1918 u97 97) u117 117),Z5816,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2646,Z6739,Z2646,Z2646⟩,⟨Z3575,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3831,(R (R Z7581 u25 25) u89 89),(R Z299 u66 66)⟩,⟨Z1351,Z5275,Z1351,Z1351⟩,⟨(R (R Z2130 u97 97) u121 121),Z6114,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z2967 u50 50),Z6943,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z567,Z4818,(R (R Z7711 u25 25) u89 89),Z567⟩,⟨(R u96 Z1548 96),Z5426,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z6318,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R (R Z7096 u25 25) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z777,Z5007,Z777,Z777⟩,⟨Z1770,Z5666,Z1770,Z1770⟩,⟨(R u48 Z2409 48),Z6548,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,Z7220,Z3394,Z3394⟩⟩,⟨⟨Z1100,Z5146,Z1100,Z1100⟩,⟨Z1960,Z5859,Z1960,Z1960⟩,⟨(R Z2680 u114 114),Z6796,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3635,Z7414,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3870,(R (R (R Z7640 u25 25) u85 85) u89 89),(R Z351 u67 67)⟩,⟨(R Z1408 u89 89),Z5299,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2168,Z6148,Z2168,Z2168⟩,⟨Z3005,(R Z6974 u85 85),Z3005,Z3005⟩⟩,⟨⟨(R u9 Z630 9),Z4877,Z7734,(R u9 Z630 9)⟩,⟨(R u32 Z1579 32),Z5487,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2310,Z6392,Z2310,Z2310⟩,⟨Z3193,(R (R Z7119 u25 25) u89 89),Z3193,Z3193⟩⟩,⟨⟨Z920,Z5041,Z920,Z920⟩,⟨Z1828,Z5712,Z1828,Z1828⟩,⟨(R u48 Z2462 48),Z6608,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3460,(R Z7294 u75 75),Z3460,Z3460⟩⟩,⟨⟨(R Z1143 u85 85),Z5172,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1981,Z5964,Z1981,Z1981⟩,⟨(R Z2755 u50 50),(R Z6826 u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3668,(R (R Z7437 u25 25) u89 89),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3761,Z7495,(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5211,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2038 48),Z6022,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6863,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z459,Z4742,(R Z7668 u85 85),Z459⟩,⟨(R u96 Z1452 96),Z5356,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,Z6228,Z2203,Z2203⟩,⟨Z3060,Z7016,Z3060,Z3060⟩⟩,⟨⟨Z694,Z4919,Z7811,Z694⟩,⟨(R u96 Z1643 96),Z5549,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2344,(R Z6459 u85 85),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7151,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z999,Z5074,Z999,Z999⟩,⟨Z1868,Z5772,Z1868,Z1868⟩,⟨(R u112 Z2487 112),(R Z6715 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3517,(R (R Z7336 u75 75) u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3813,Z7533,(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z5251,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2079,(R (R Z6060 u25 25) u89 89),Z2079,Z2079⟩,⟨(R u49 Z2901 49),(R (R Z6906 u25 25) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4768,(R (R Z7697 u25 25) u89 89),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1520 32),Z5399,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2240 u75 75),(R Z6284 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3108,(R Z7063 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z740,Z4957,Z740,Z740⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R u112 Z2385 112),(R (R Z6507 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,Z7188,Z3341,Z3341⟩⟩,⟨⟨Z1037,Z5110,Z1037,Z1037⟩,⟨Z1931,Z5827,Z1931,Z1931⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6753 u25 25) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3594,(R Z7363 u75 75),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z310,Z3848,(R (R Z7586 u25 25) u89 89),Z310⟩,⟨(R Z1356 u89 89),Z5286,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2136,(R Z6122 u85 85),Z2136,Z2136⟩,⟨Z2984,(R (R Z6948 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z606,Z4825,(R (R Z7716 u25 25) u89 89),Z606⟩,⟨(R u96 Z1558 96),Z5453,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6328,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3155 u117 117),Z7100,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5015,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5684,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z6568,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,(R Z7237 u85 85),Z3432,Z3432⟩⟩,⟨⟨Z1105,Z5151,Z1105,Z1105⟩,⟨Z1967,Z5867,Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R Z6806 u85 85),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3644,Z7421,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z377,Z3874,(R Z7647 u85 85),Z377⟩,⟨(R (R Z1412 u75 75) u89 89),Z5304,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2172,Z6162,Z2172,Z2172⟩,⟨Z3012,(R (R Z6982 u25 25) u89 89),Z3012,Z3012⟩⟩,⟨⟨(R u69 Z652 69),Z4883,Z7761,(R u69 Z652 69)⟩,⟨(R u96 Z1599 96),Z5508,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,(R (R Z6408 u25 25) u89 89),Z2315,Z2315⟩,⟨Z3210,(R (R Z7123 u25 25) u89 89),Z3210,Z3210⟩⟩,⟨⟨Z936,Z5049,Z936,Z936⟩,⟨Z1840,Z5733,Z1840,Z1840⟩,⟨(R u48 Z2469 48),Z6624,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3488,(R Z7300 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1147,Z5179,Z1147,Z1147⟩,⟨Z1990,Z5977,Z1990,Z1990⟩,⟨Z2774,(R (R Z6831 u25 25) u89 89),Z2774,Z2774⟩,⟨Z3703,(R (R Z7442 u25 25) u89 89),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3765,(R Z7506 u85 85),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u32 Z1210 32),Z5223,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R Z6038 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z2841 55),Z6884,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R u9 Z466 9),Z4747,(R Z7680 u85 85),(R u9 Z466 9)⟩,⟨Z1466,Z5368,Z1466,Z1466⟩,⟨Z2209,(R (R Z6246 u75 75) u85 85),Z2209,Z2209⟩,⟨Z3074,(R Z7041 u85 85),Z3074,Z3074⟩⟩,⟨⟨Z703,Z4927,Z7826,Z703⟩,⟨(R u96 Z1647 96),Z5559,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2351 48),(R Z6468 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7156,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1015,Z5081,Z1015,Z1015⟩,⟨Z1873,Z5785,Z1873,Z1873⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z6720 u25 25) u89 89),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3525,(R (R Z7341 u75 75) u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z3821,(R Z7568 u85 85),(R u69 Z277 69)⟩,⟨Z1327,Z5263,Z1327,Z1327⟩,⟨(R u9 Z2090 9),Z6084,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2946,(R Z6924 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z518,Z4777,(R (R Z7702 u25 25) u89 89),Z518⟩,⟨(R u32 Z1530 32),Z5407,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),Z6298,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3117,Z7074,Z3117,Z3117⟩⟩,⟨⟨Z747,Z4975,Z747,Z747⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5597,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R (R Z6516 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3375,Z7192,Z3375,Z3375⟩⟩,⟨⟨Z1041,Z5128,Z1041,Z1041⟩,⟨Z1948,Z5836,Z1948,Z1948⟩,⟨(R u115 Z2660 115),(R Z6773 u75 75),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3615,(R Z7375 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3859,Z7610,(R (R Z326 u3 3) u5 5)⟩,⟨Z1360,Z5290,Z1360,Z1360⟩,⟨Z2156,(R (R Z6127 u25 25) u89 89),Z2156,Z2156⟩,⟨(R (R Z2993 u114 114) u121 121),Z6953,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z617,Z4860,(R (R Z7721 u25 25) u89 89),Z617⟩,⟨Z1570,Z5462,Z1570,Z1570⟩,⟨(R u112 Z2285 112),Z6342,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3163,(R Z7108 u85 85),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5028,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u115 Z1799 115),Z5689,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2433 112),Z6580,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,(R (R Z7241 u25 25) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1121,Z5158,Z1121,Z1121⟩,⟨Z1971,Z5872,Z1971,Z1971⟩,⟨(R u49 Z2698 49),Z6811,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3653,(R Z7428 u85 85),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z386,Z3878,(R Z7653 u85 85),Z386⟩,⟨(R u32 Z1420 32),Z5311,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,Z6184,Z2179,Z2179⟩,⟨(R Z3023 u51 51),(R (R Z6986 u25 25) u89 89),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u69 Z659 69),Z4899,Z7768,(R u69 Z659 69)⟩,⟨(R u96 Z1604 96),Z5526,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2331,Z6420,Z2331,Z2331⟩,⟨(R u55 Z3229 55),Z7128,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5056,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1846,Z5746,Z1846,Z1846⟩,⟨(R u112 Z2474 112),Z6644,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,(R Z7310 u75 75),Z3496,Z3496⟩⟩,⟨⟨Z1159,Z5185,Z1159,Z1159⟩,⟨(R u55 Z1996 55),(R (R Z5986 u25 25) u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6836 u25 25) u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3712,Z7454,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32229 ok32229)
