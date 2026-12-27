import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27147 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 7379454319987958022172) (lf 1155209) (lf 1155209)) (node (lf 11879702673) (lf 1157540562082611208) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158293) (lf 7305550241306580729868) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153060609204256956) (lf 891803990382493734) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 9346855575561) (lf 9150566932148176764958) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001528610971) (lf 945844442366623764) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407855819) (lf 7748299121773691174926) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522847) (lf 1126007667169984562) (lf 3522847) (lf 3522847))) (node (node (lf 3959676955) (lf 7600896323561772761134) (lf 3959676955) (lf 3959676955)) (node (lf 1459212463857270853) (lf 17247387690) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 137454793089226) (lf 1125981278890704916) (lf 137454793089226) (lf 137454793089226)) (node (lf 3490133) (lf 9076861049233799479378) (lf 3490133) (lf 3490133))) (node (node (lf 12215238823) (lf 9371927876426256826426) (lf 12215238823) (lf 12215238823)) (node (lf 130305886871693) (lf 115457378861138) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135041812513849524) (lf 7453376403172240179226) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 9297870661063897497616))) (node (node (node (lf 1188989886728896521) (lf 8043699236229295472668) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64324987412501) (lf 1157516373094875148) (lf 64324987412501) (lf 64324987412501)) (node (lf 972894631594852500) (lf 6125057699778824273932) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1056889) (lf 891803993067012134) (lf 1056889) (lf 1056889))) (node (node (lf 221205) (lf 7527055302971760164908) (lf 221205) (lf 221205)) (node (lf 12685107357) (lf 882794047985975322) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 891790796242894862) (lf 8389369933) (lf 8389369933)) (node (lf 3326251) (lf 1126015363751493682) (lf 3326251) (lf 3326251))) (node (node (lf 85835946946058649289785356) (lf 9150548926545760272430) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14362935495) (lf 108862456250418) (lf 14362935495) (lf 14362935495)) (node (lf 139104127393965) (lf 7453376399873705295892) (lf 139104127393965) (lf 139104127393965)) (lf 3244397)) (node (node (lf 1342104577880981547) (lf 9298122895628379537484) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 100949364644900102929465414) (lf 1126035157578367094) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144050661371822262) (lf 1107970178648227866) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9371765723749927010320))) (node (node (node (lf 42334217707533) (lf 9297933719155262193694) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669479) (lf 141296640311308) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 1107962482066276364) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 108856349179946) (lf 3178761) (lf 3178761))) (node (node (lf 117108525703317) (lf 9371756731943835041836) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325111) (lf 1125988427864424474) (lf 12819325111) (lf 12819325111)) (node (lf 761945) (lf 9076689875064563744782) (lf 761945) (lf 761945)) (node (lf 3440961) (lf 945863681269973060) (lf 3440961) (lf 3440961))) (node (node (lf 10551960982613844549658) (lf 8855392017465150701620) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 13490495625) (lf 141304022384690) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 9003074038853966594068) (lf 1974385) (lf 1974385)) (lf 3449251)) (node (node (lf 130304812884109) (lf 9372026969911710318676) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465169) (lf 6125057697579801018376) (lf 5436465169) (lf 5436465169)) (node (lf 69827243499579) (lf 1062939679261081636) (lf 69827243499579) (lf 69827243499579)) (lf 9372080975723843518480))) (node (node (node (lf 43432789811215) (lf 9371783745845017919518) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 1157533965415399438) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 891789699415851020) (lf 14564368537) (lf 14564368537)) (node (lf 3375385) (lf 1126008766681628714) (lf 3375385) (lf 3375385))) (node (node (lf 14362787998) (lf 9371864818334892130348) (lf 14362787998) (lf 14362787998)) (node (lf 1564849) (lf 1157562554194542628) (lf 1564849) (lf 1564849)) (node (lf 909351) (lf 7748371182666264117268) (lf 909351) (lf 909351)) (node (lf 3539273) (lf 945864780781600838) (lf 3539273) (lf 3539273))) (node (node (lf 1315079681447624741) (lf 9371927874227233570870) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128657491869899) (lf 1157554859894734918) (lf 128657491869899) (lf 128657491869899)) (node (lf 1126035163149394130) (lf 9076545766473557393434) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3383707)) (node (node (lf 105015105872015) (lf 137449759055994) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 7748515291257270468616) (lf 16174948497) (lf 16174948497)) (node (lf 9298289549712696230074) (lf 9076707901557701165092) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7600959361861928157208)))) (node (node (node (node (lf 1220749) (lf 7527046286976412385308) (lf 1220749) (lf 1220749)) (node (lf 11879653521) (lf 1157559253780561928) (lf 11879653521) (lf 11879653521)) (node (lf 102762089264516544363790356) (lf 666609713483513868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827243663423) (lf 91266847490086) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 44531361898505) (lf 9372026940224896368670) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126004373065261210) (lf 1098966829697499156) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 137453652033738) (lf 7305649321597894688782) (lf 137453652033738) (lf 137453652033738)) (node (lf 3309861) (lf 108859033698354) (lf 3309861) (lf 3309861))) (node (node (lf 120407194837147) (lf 9371783754641110941742) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747322053) (lf 141300800765994) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129722466349) (lf 945837291111596052) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391835) (lf 1126015363751723090) (lf 3391835) (lf 3391835))) (node (node (lf 10920724719606218129416) (lf 9372062984415078187066) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1062963875027697860) (lf 1157562557281550418) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69827109511255) (lf 9076689881661633511450) (lf 69827109511255) (lf 69827109511255)) (lf 6862963493724590800912))) (node (node (node (lf 13490069641) (lf 9150566931048665137180) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460757) (lf 141296639819788) (lf 134702859460757) (lf 134702859460757)) (node (lf 12617996333166656897094) (lf 9076536751577721241612) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2105593) (lf 7748542329347709157414) (lf 2105593) (lf 2105593))) (node (node (lf 679963) (lf 9371729710346070769708) (lf 679963) (lf 679963)) (node (lf 16980091061) (lf 945840589646340122) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 909805195020877838) (lf 6376087631) (lf 6376087631)) (node (lf 3457327) (lf 134148204118066) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663781805736230924) (lf 9298239972726016966702) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166948361) (lf 141300800766002) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135037413930401964) (lf 9002902902068126203924) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3309935)) (node (node (lf 1417261) (lf 9372026965513663807564) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 7748263089678137262088) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872528070710259515480) (lf 7748380198661611896868) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 8855274904083629555728))) (node (node (node (lf 1207006484530167821) (lf 7600842271570151194654) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1107989974287311014) (lf 1157562552583929868) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973385289) (lf 945832893065084940) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 134148203626538) (lf 3178765) (lf 3178765))) (node (node (lf 12147990677) (lf 8043618180232095678508) (lf 12147990677) (lf 12147990677)) (node (lf 17114325175) (lf 141298250432548) (lf 17114325175) (lf 17114325175)) (node (lf 1056857) (lf 9002956941965119864846) (lf 1056857) (lf 1056857)) (node (lf 3547567) (lf 9003074065242245660740) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802187406) (lf 9372080995515052818484) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1663051) (lf 1157540566109143108) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323012656) (lf 1107966880113344532) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3219847)) (node (node (lf 1062952877965025420) (lf 9298239996915272777818) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965257) (lf 7305658325498614562824) (lf 7583965257) (lf 7583965257)) (node (lf 140204713140459) (lf 7305793448880598712356) (lf 140204713140459) (lf 140204713140459)) (lf 8043492068447412797464))) (node (node (node (lf 1216014782356914191) (lf 8855337962174994251806) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416524441) (lf 725164212334313492) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 7748542315054057996300) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 1098993765584617514) (lf 3490073) (lf 3490073))) (node (node (lf 10330573028833030774792) (lf 9371900847131911159852) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548465) (lf 1157532867514368038) (lf 1548465) (lf 1548465)) (node (lf 16712081609) (lf 747678905359712276) (lf 16712081609) (lf 16712081609)) (node (lf 3260747) (lf 1098987168515080262) (lf 3260747) (lf 3260747))) (node (node (lf 99517413531813) (lf 8043681238323460374586) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 141300532625478) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528305913909) (lf 84669777657882) (lf 66528305913909) (lf 66528305913909)) (lf 3539327)) (node (node (lf 855780697969049742) (lf 725157614459142152) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410953392339) (lf 9002902895471056437256) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084797) (lf 9224317882944665042980) (lf 68727732084797) (lf 68727732084797)) (lf 9371846792941266337816)))) (node (node (node (node (lf 1613973) (lf 7379481341585722294300) (lf 1613973) (lf 1613973)) (node (lf 3959857203) (lf 725157614727577612) (lf 3959857203) (lf 3959857203)) (node (lf 134704738771155) (lf 7453151215494289850380) (lf 134704738771155) (lf 134704738771155)) (node (lf 115457138711701987074490430) (lf 7305793449980110340134) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 82209907429036952849072136) (lf 7379517376979811090472) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 1125988427461771284) (lf 4094124061) (lf 4094124061)) (node (lf 1126020317460381850) (lf 7231871352502177021966) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309863) (lf 945866977925742642) (lf 3309863) (lf 3309863))) (node (node (lf 119859250954395) (lf 9298077843139431333934) (lf 119859250954395) (lf 119859250954395)) (node (lf 116561924391109) (lf 17247879210) (lf 116561924391109) (lf 116561924391109)) (node (lf 1639378441399271468) (lf 1107966880112853012) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3375457) (lf 1108015258624966764) (lf 3375457) (lf 3375457))) (node (node (lf 97318121824393) (lf 9371900862525073948744) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 1157562559026380908) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 8707809043382299934746) (lf 69826975031351) (lf 69826975031351)) (lf 8043555114444149587984))) (node (node (node (lf 92919001391241) (lf 9372080982320913285148) (lf 92919001391241) (lf 92919001391241)) (node (lf 1098981675520925844) (lf 891789696731193356) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14564384967) (lf 7305658327697637818380) (lf 14564384967) (lf 14564384967)) (node (lf 3318163) (lf 9002956955159259398182) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 7527082324569524437036) (lf 5704458261) (lf 5704458261)) (node (lf 4228341815) (lf 1062938033081122842) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 1107963581577969678) (lf 8523604055) (lf 8523604055)) (node (lf 3277107) (lf 7748524331441874059332) (lf 3277107) (lf 3277107))) (node (node (lf 846764701413228692) (lf 9372080992216517935150) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12101460473106039078920) (lf 141303082745906) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7584210991) (lf 8707773011286746021908) (lf 7584210991) (lf 7584210991)) (lf 3441009)) (node (node (lf 59926403964941) (lf 9150548944137946316878) (lf 59926403964941) (lf 59926403964941)) (node (lf 936862535504150670) (lf 6124985639985762959368) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16712130805) (lf 891802890870800420) (lf 16712130805) (lf 16712130805)) (lf 7822320286348798918672))) (node (node (node (lf 112711552868493) (lf 7379508364282998194206) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 1157509776159227918) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 7305793435686459179020) (lf 5973286937) (lf 5973286937)) (node (lf 3211535) (lf 945863679390810154) (lf 3211535) (lf 3211535))) (node (node (lf 954862087519273109) (lf 7527172396562072010796) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 516153) (lf 945846092506480676) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 693635709831168020) (lf 1777825) (lf 1777825)) (node (lf 3293509) (lf 9224471022924181962820) (lf 3293509) (lf 3293509))) (node (node (lf 270361) (lf 9371846809433940754486) (lf 270361) (lf 270361)) (node (lf 181425459019851) (lf 1157559257807093828) (lf 181425459019851) (lf 181425459019851)) (node (lf 16174948529) (lf 738675004639838234) (lf 16174948529) (lf 16174948529)) (lf 3375485)) (node (node (lf 26941189349415) (lf 9372063014101892137072) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448521) (lf 74774173007880) (lf 14027448521) (lf 14027448521)) (node (lf 140204578791643) (lf 7748524313849688014884) (lf 140204578791643) (lf 140204578791643)) (lf 7822194189957278826520))) (node (node (node (lf 113811198713999) (lf 9298077834343338311710) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638576050203) (lf 1157516373631746068) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 9076743917160580661260) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473693) (lf 135247849963562) (lf 3473693) (lf 3473693))) (node (node (lf 7969822190145161560200) (lf 9372026947921477763116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515681) (lf 1157540564095877158) (lf 1515681) (lf 1515681)) (node (lf 16644964552) (lf 747678909386244116) (lf 16644964552) (lf 16644964552)) (node (lf 3457357) (lf 9224480031222948347974) (lf 3457357) (lf 3457357))) (node (node (lf 98967590600869) (lf 8043708259921224646714) (lf 98967590600869) (lf 98967590600869)) (node (lf 100344237589254090412032012) (lf 1157554860163170378) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664576213) (lf 945840589646479386) (lf 139104664576213) (lf 139104664576213)) (lf 6346382602065745772560)) (node (node (lf 7583703087) (lf 1157506477221642248) (lf 7583703087) (lf 7583703087)) (node (lf 133055269994707) (lf 8707809033486695284744) (lf 133055269994707) (lf 133055269994707)) (node (lf 139105067245805) (lf 1125990074984284196) (lf 139105067245805) (lf 139105067245805)) (lf 6346391615862070296604)))) (node (node (node (node (lf 22541666230281) (lf 7527109337371195686940) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834789) (lf 725164211797442572) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319253) (lf 9076464693983683182604) (lf 134704470319253) (lf 134704470319253)) (node (lf 140754603131070) (lf 9076680881059448520742) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 7674566190327676371080) (lf 7822320299542938452008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107757) (lf 88521021145114) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 8707610878401625505806) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 1062964968028782642) (lf 3195179) (lf 3195179))) (node (node (lf 33537051025429) (lf 9298086850338686091310) (lf 33537051025429) (lf 33537051025429)) (node (lf 5839069255) (lf 141304022384682) (lf 5839069255) (lf 5839069255)) (node (lf 139104127639757) (lf 882786898207604756) (lf 139104127639757) (lf 139104127639757)) (lf 3490145)) (node (node (lf 11342766217) (lf 8855392030659290234956) (lf 11342766217) (lf 11342766217)) (node (lf 52232104534031) (lf 141303753916526) (lf 52232104534031) (lf 52232104534031)) (node (lf 136905775308983) (lf 9224317877447106904090) (lf 136905775308983) (lf 136905775308983)) (lf 9371729694952907980816))) (node (node (node (lf 900812294652559497) (lf 6641602572536254922782) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1499191) (lf 945844441829752844) (lf 1499191) (lf 1499191)) (node (lf 16577650899) (lf 9076545758776975998988) (lf 16577650899) (lf 16577650899)) (node (lf 3482023) (lf 1107976775717994534) (lf 3482023) (lf 3482023))) (node (node (lf 46732801155093) (lf 8043591158634331406380) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309023) (lf 84671053283354) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 7748524301755060109326) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 9076689904751377694788) (lf 3359035) (lf 3359035))) (node (node (lf 34636696870927) (lf 9371783757939645825076) (lf 34636696870927) (lf 34636696870927)) (node (lf 14564270279) (lf 141303619682354) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 9002956945263654748180) (lf 8523735119) (lf 8523735119)) (lf 3252619)) (node (node (lf 130304007577765) (lf 9298239990318203011150) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 7748299118475156291592) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 882795691481907236) (lf 2056315) (lf 2056315)) (lf 9371846788543219826704))) (node (node (node (lf 112711552966797) (lf 7527109338470707314718) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639529) (lf 141296773971982) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 9076680866765797359628) (lf 16711885015) (lf 16711885015)) (node (lf 3440913) (lf 945864778902454314) (lf 3440913) (lf 3440913))) (node (node (lf 14429905055) (lf 8043699245025388494892) (lf 14429905055) (lf 14429905055)) (node (lf 1056817) (lf 141298250924068) (lf 1056817) (lf 1056817)) (node (lf 1990891) (lf 9076491719979493965844) (lf 1990891) (lf 1990891)) (node (lf 3260743) (lf 9002920943954426413126) (lf 3260743) (lf 3260743))) (node (node (lf 1319065) (lf 9150512902146787754038) (lf 1319065) (lf 1319065)) (node (lf 129207314800843) (lf 1157536168196784198) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 7305658335394219212826) (lf 16443662547) (lf 16443662547)) (lf 3473789)) (node (node (lf 61026049810447) (lf 88520619204628) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948557) (lf 909801896485994504) (lf 16174948557) (lf 16174948557)) (node (lf 9372081034555501134042) (lf 9076689887159191650340) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 9371765728147973521432))) (node (node (node (lf 113261375783055) (lf 9371873817837565493278) (lf 113261375783055) (lf 113261375783055)) (node (lf 67623924949019) (lf 882794047583322132) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 6124985643284297842702) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408159) (lf 945863679390810162) (lf 3408159) (lf 3408159))) (node (node (lf 50029859676187) (lf 9150395804158429397038) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105505) (lf 1157559255793827878) (lf 2105505) (lf 2105505)) (node (lf 136355549610152) (lf 945837291111530516) (lf 136355549610152) (lf 136355549610152)) (node (lf 3457359) (lf 9224317903835385970762) (lf 3457359) (lf 3457359))) (node (node (lf 100617059377319) (lf 8043735281518988918842) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323595) (lf 1157562556744679498) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664330421) (lf 1107970178647736346) (lf 139104664330421) (lf 139104664330421)) (lf 6862900443329807499280)) (node (node (lf 7583703081) (lf 88519813251080) (lf 7583703081) (lf 7583703081)) (node (lf 48933972369477) (lf 9224317867551502254088) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153060609606975724) (lf 945847186716180518) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 8043492070646436053020))))) (node (node (node (node (node (lf 1220745) (lf 8043537106642709839900) (lf 1220745) (lf 1220745)) (node (lf 16174686383) (lf 1157554855733985288) (lf 16174686383) (lf 16174686383)) (node (lf 64327403610181) (lf 7748272099076415275020) (lf 64327403610181) (lf 64327403610181)) (node (lf 2089087) (lf 909818389160411174) (lf 2089087) (lf 2089087))) (node (node (lf 26939175854093) (lf 9298140884738121613342) (lf 26939175854093) (lf 26939175854093)) (node (lf 104466222637210) (lf 1157540562887917588) (lf 104466222637210) (lf 104466222637210)) (node (lf 120410684874907) (lf 9076464695083194810382) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 909835981346619442) (lf 3178789) (lf 3178789))) (node (node (lf 6107160603) (lf 8043618181331607306286) (lf 6107160603) (lf 6107160603)) (node (lf 178125984563269) (lf 141300398063658) (lf 178125984563269) (lf 178125984563269)) (node (lf 1941613) (lf 882786895388885012) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 9224435001823744327762) (lf 3539285) (lf 3539285))) (node (node (lf 1384489) (lf 9298239979323086733370) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 141301337931858) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135043461982617780) (lf 7748524308352129875994) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371657637358869921808))) (node (node (node (lf 1188989886728962057) (lf 9371864809538799108124) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 64325524299813) (lf 88520081621004) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098997070630109332) (lf 738667308058443788) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1056881) (lf 9002902911963730853926) (lf 1056881) (lf 1056881))) (node (node (lf 417813) (lf 7600842279266732589100) (lf 417813) (lf 417813)) (node (lf 16980091067) (lf 891801247240732698) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 945833992576647182) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 129749754937394) (lf 3391789) (lf 3391789))) (node (node (lf 85837127537679366701088780) (lf 9371909855430677545006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14362984647) (lf 108860308766770) (lf 14362984647) (lf 14362984647)) (node (lf 1135039063399416012) (lf 7748524305053594992660) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3309933)) (node (node (lf 163830319906859) (lf 8855419052257054507084) (lf 163830319906859) (lf 163830319906859)) (node (lf 100948774286038799349235726) (lf 1157562559697469558) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1117028513516011702) (lf 747687701452734500) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7527109330774125920272))) (node (node (node (lf 42334217805837) (lf 9371720695450234617886) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292327) (lf 1157559254048997388) (lf 12819292327) (lf 12819292327)) (node (lf 5973401673) (lf 882782497342373900) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 115454224252970) (lf 3211529) (lf 3211529))) (node (node (lf 12147957909) (lf 9371765739143089799212) (lf 12147957909) (lf 12147957909)) (node (lf 12819325103) (lf 1157562553523453978) (lf 12819325103) (lf 12819325103)) (node (lf 761937) (lf 9224263827654508593166) (lf 761937) (lf 761937)) (node (lf 3473729) (lf 9002956971651933814852) (lf 3473729) (lf 3473729))) (node (node (lf 86441664369572614550798350) (lf 9298113875234985246772) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14027399305) (lf 1157533969039278148) (lf 14027399305) (lf 14027399305)) (node (lf 62129856946257) (lf 9076861015148939018260) (lf 62129856946257) (lf 62129856946257)) (lf 3473785)) (node (node (lf 846773498580074636) (lf 9372081013107238862932) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 747672307753074696) (lf 5436448841) (lf 5436448841)) (node (lf 1702428837122097210) (lf 90167335862308) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7379400274593406222360))) (node (node (node (lf 43433863553039) (lf 7600959365160463040542) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 1062938032275816462) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 9002902897670079692812) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 945866977925742634) (lf 3408153) (lf 3408153))) (node (node (lf 1253401) (lf 8855364991469339918380) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 91270269976614) (lf 1564833) (lf 1564833)) (node (lf 974919) (lf 8707601874500905631764) (lf 974919) (lf 974919)) (node (lf 3162443) (lf 9002956972751445442630) (lf 3162443) (lf 3162443))) (node (node (lf 160531650773029) (lf 9372026953419035902006) (lf 160531650773029) (lf 160531650773029)) (node (lf 1679437) (lf 108859033698337) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 84665751126042) (lf 2007157) (lf 2007157)) (lf 3408255)) (node (node (lf 855780697969049742) (lf 725156514947497992) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1728595) (lf 7453376393276635529224) (lf 1728595) (lf 1728595)) (node (lf 9372076526007534436538) (lf 8707809048879858073636) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7822320290746845429784)))) (node (node (node (node (lf 1351821) (lf 8043555121041219354652) (lf 1351821) (lf 1351821)) (node (lf 16174686377) (lf 1107974028146950152) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 666609714020384780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975227999) (lf 1098969576328544294) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 44531361882121) (lf 9372080983420424912926) (lf 44531361882121) (lf 44531361882121)) (node (lf 137451571470490) (lf 1157559254585868308) (lf 137451571470490) (lf 137451571470490)) (node (lf 120410617757850) (lf 7748371179367729233934) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326245) (lf 1098987168514752562) (lf 3326245) (lf 3326245))) (node (node (lf 102265185861787) (lf 7600959373956556062766) (lf 102265185861787) (lf 102265185861787)) (node (lf 13758963909) (lf 115459526115370) (lf 13758963909) (lf 13758963909)) (node (lf 68726792233005) (lf 1062930883168059412) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473755) (lf 9076897078030818508882) (lf 3473755) (lf 3473755))) (node (node (lf 97318121824421) (lf 9372080998813587701818) (lf 97318121824421) (lf 97318121824421)) (node (lf 936861435992506508) (lf 141303082762348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69827109511223) (lf 7748542322750639390746) (lf 69827109511223) (lf 69827109511223)) (lf 7379472327789397770256))) (node (node (node (lf 11342651529) (lf 9298140883638609985564) (lf 11342651529) (lf 11342651529)) (node (lf 134702322458773) (lf 882794047046451212) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 747674506776330252) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105585) (lf 909818391576526886) (lf 2105585) (lf 2105585))) (node (node (lf 679987) (lf 6715425585324827770924) (lf 679987) (lf 679987)) (node (lf 12684992669) (lf 945844442769276954) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 945833992576712718) (lf 8523604059) (lf 8523604059)) (node (lf 3162419) (lf 135247849963570) (lf 3162419) (lf 3162419))) (node (node (lf 86322065875085) (lf 9372026949020989390894) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101460473106039095364) (lf 115459526115378) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1135039063399170220) (lf 9076689878363098628116) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3342703)) (node (node (lf 59926672416811) (lf 9298276018015710412876) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858267791) (lf 630578722004631560) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955258445950812216) (lf 747687705479266340) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9297996761853464100880))) (node (node (node (lf 11611021453) (lf 8855220868584682405918) (lf 11611021453) (lf 11611021453)) (node (lf 3825655849) (lf 725160913396727822) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 1062926485121548300) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 135247849472042) (lf 3244301) (lf 3244301))) (node (node (lf 14295474325) (lf 8855274919476792344620) (lf 14295474325) (lf 14295474325)) (node (lf 12819226783) (lf 1157532867380150308) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 9076743918260092289038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178821) (lf 1107993268392411204) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 8043618185729653817398) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 1157554859760517188) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132188794928) (lf 1125981278891261972) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3277179)) (node (node (lf 1062952877763625100) (lf 9372026973210245202010) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436416017) (lf 7748380183268449107976) (lf 5436416017) (lf 5436416017)) (node (lf 140204713140443) (lf 7748515306650433257508) (lf 140204713140443) (lf 140204713140443)) (lf 6641602569237720039448))) (node (node (node (lf 1216014783430656015) (lf 9150485867354883948574) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622825) (lf 738678859507204116) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278219) (lf 8707809035685718540300) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375389) (lf 1108000964973576234) (lf 3375389) (lf 3375389))) (node (node (lf 84628054252200188107194376) (lf 8855419034664868462636) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 1157533967026012198) (lf 1548449) (lf 1548449)) (node (lf 16712081577) (lf 7231871355800711905300) (lf 16712081577) (lf 16712081577)) (node (lf 3293515) (lf 1107994367904038982) (lf 3293515) (lf 3293515))) (node (node (lf 11611218085) (lf 8043699252721969889338) (lf 11611218085) (lf 11611218085)) (node (lf 59928551710733) (lf 1157560357452955718) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329169461) (lf 882790193923768346) (lf 68727329169461) (lf 68727329169461)) (lf 6346364587667236257808)) (node (node (lf 3288719405) (lf 1157503178686709768) (lf 3288719405) (lf 3288719405)) (node (lf 133605361361107) (lf 9076689871766028861448) (lf 133605361361107) (lf 133605361361107)) (node (lf 114852675792889672658288700) (lf 1062939679395774500) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9371864807339775852568)))) (node (node (node (node (lf 1613989) (lf 9371729701549977747484) (lf 1613989) (lf 1613989)) (node (lf 1378133375436881971) (lf 1157503178955145228) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 119311307530389) (lf 7748299120674179547148) (lf 119311307530389) (lf 119311307530389)) (node (lf 140754603163894) (lf 7748515307749944885286) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 82209907429036952849055752) (lf 9371765736944066543656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 1157562553120800788) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 7305658328797149446158) (lf 6241869909) (lf 6241869909)) (node (lf 3424553) (lf 1062960569982206002) (lf 3424553) (lf 3424553))) (node (node (lf 119859250970779) (lf 9371864819434403758126) (lf 119859250970779) (lf 119859250970779)) (node (lf 1630279) (lf 141303619682346) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 1125981278890770452) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408225) (lf 1108019656671527022) (lf 3408225) (lf 3408225))) (node (node (lf 11879653543) (lf 9372026963314640552008) (lf 11879653543) (lf 11879653543)) (node (lf 52232104534087) (lf 141303619682414) (lf 52232104534087) (lf 52232104534087)) (node (lf 140204444672243) (lf 945840591525789722) (lf 140204444672243) (lf 140204444672243)) (lf 9297933711458680799248))) (node (node (node (lf 110511187435657) (lf 7379454321087469649950) (lf 110511187435657) (lf 110511187435657)) (node (lf 1098979476296204436) (lf 891801246301208588) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16577667287) (lf 7748380185467472363532) (lf 16577667287) (lf 16577667287)) (node (lf 3350935) (lf 9076743931454231822374) (lf 3350935) (lf 3350935))) (node (node (lf 5704687637) (lf 7600869300864496861228) (lf 5704687637) (lf 5704687637)) (node (lf 4228341807) (lf 1157554856941944858) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 7305793436785970806798) (lf 6376054815) (lf 6376054815)) (node (lf 3309875) (lf 8707755023276515573828) (lf 3309875) (lf 3309875))) (node (node (lf 846764701413228684) (lf 9371765743541136310324) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 114912455614661) (lf 7382384673) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574799) (lf 909808495971876884) (lf 69826572574799) (lf 69826572574799)) (lf 3457393)) (node (node (lf 59926403915789) (lf 9371909873022863589454) (lf 59926403915789) (lf 59926403915789)) (node (lf 114363102478478) (lf 666607514460258312) (lf 114363102478478) (lf 114363102478478)) (node (lf 16712130777) (lf 945846087204552740) (lf 16712130777) (lf 16712130777)) (lf 8043681215233716191248))) (node (node (node (lf 11611119757) (lf 8043591150937750011934) (lf 11611119757) (lf 11611119757)) (node (lf 3825639449) (lf 738678859104550926) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 7748515293456293724172) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 107759522054186) (lf 3293455) (lf 3293455))) (node (node (lf 12282224793) (lf 8043681230626878980140) (lf 12282224793) (lf 12282224793)) (node (lf 516145) (lf 1157540563961659428) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 7305604288900155785236) (lf 2105553) (lf 2105553)) (node (lf 3342661) (lf 9224480030123436720196) (lf 3342661) (lf 3342661))) (node (node (lf 270353) (lf 9298077847537477845046) (lf 270353) (lf 270353)) (node (lf 120410416455883) (lf 1157560357318737988) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011597390000) (lf 7748371185964799000602) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3391869)) (node (node (lf 25841409253391) (lf 9372081028500401651824) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948559) (lf 1107960283043020808) (lf 16174948559) (lf 16174948559)) (node (lf 140204578660539) (lf 8707755005684329529380) (lf 140204578660539) (lf 140204578660539)) (lf 8043555118842196099096))) (node (node (node (lf 113811198828687) (lf 8043708244528061857822) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624193450011) (lf 88520618491924) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195851) (lf 9224317869750525509644) (lf 67626341195851) (lf 67626341195851)) (node (lf 3490077) (lf 1108019656671526954) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 9372080991117006307372) (lf 1269787) (lf 1269787)) (node (lf 2105529) (lf 1157554857747251238) (lf 2105529) (lf 2105529)) (node (lf 16644964520) (lf 9076545763175022510100) (lf 16644964520) (lf 16644964520)) (node (lf 3490125) (lf 8707809069770579001418) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 8855364999165921312826) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 141300801060938) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104933028053) (lf 1062934181702942746) (lf 139104933028053) (lf 139104933028053)) (lf 6862891436130552741904)) (node (node (lf 3288702993) (lf 725164211529007112) (lf 3288702993) (lf 3288702993)) (node (lf 133055538430163) (lf 945830695921139720) (lf 133055538430163) (lf 133055538430163)) (node (lf 139105067245757) (lf 91262820892710) (lf 139105067245757) (lf 139105067245757)) (lf 6862900449926877265948)))) (node (node (node (node (lf 40133852274697) (lf 8043618171436002656284) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299827) (lf 738678858970333196) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771141) (lf 693631311247785996) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105473) (lf 7453376409769309945894) (lf 2105473) (lf 2105473))) (node (node (lf 7674638256168252850316) (lf 9372026945722454507560) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 141297579278362) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 747675610851360782) (lf 6241820749) (lf 6241820749)) (node (lf 3244331) (lf 115456103563314) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069845) (lf 9371873826633658515502) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468220762757857351) (lf 107762944606258) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 139104396091597) (lf 9002893894868871446548) (lf 139104396091597) (lf 139104396091597)) (lf 3514795)) (node (node (lf 11342749833) (lf 9150539935839179931724) (lf 11342749833) (lf 11342749833)) (node (lf 61028197556239) (lf 141304022384750) (lf 61028197556239) (lf 61028197556239)) (node (lf 135805995245751) (lf 1062934181837635610) (lf 135805995245751) (lf 135805995245751)) (lf 6862999522521609830416))) (node (node (node (lf 1155085) (lf 6862963501421172195358) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 1157540562351046668) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650887) (lf 76969169731596) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 1125991174495911974) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 8855247897879028072492) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243487) (lf 141297579835418) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 8707754993589701623822) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 9224263857341322543172) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915343) (lf 7822320306140008218676) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512009) (lf 135250735710258) (lf 13490512009) (lf 13490512009)) (node (lf 8523735087) (lf 9076743921558627172372) (lf 8523735087) (lf 8523735087)) (lf 3375481)) (node (node (lf 130304007577741) (lf 9372062995410194464846) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465229) (lf 9002677715489687502856) (lf 5436465229) (lf 5436465229)) (node (lf 69827377979483) (lf 891802890870865956) (lf 69827377979483) (lf 69827377979483)) (lf 9371864802941729341456))) (node (node (node (lf 918828892453732493) (lf 8043618172535514284062) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639513) (lf 88520215904270) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 7453376395475658784780) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 1062958370958917674) (lf 3457297) (lf 3457297))) (node (node (lf 12215107736) (lf 8855355984270085161004) (lf 12215107736) (lf 12215107736)) (node (lf 96718788214909369626001440) (lf 1157559255659610148) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1982698) (lf 6125057704176870785044) (lf 1982698) (lf 1982698)) (node (lf 3293511) (lf 9076707920249398837318) (lf 3293511) (lf 3293511))) (node (node (lf 1319057) (lf 9371873831031705026614) (lf 1319057) (lf 1319057)) (node (lf 119860593524939) (lf 945864778902454305) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846348531) (lf 7453232287984164061210) (lf 16846348531) (lf 16846348531)) (lf 3506557)) (node (node (lf 61026049777679) (lf 88521021857818) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 945830694041829384) (lf 14027432081) (lf 14027432081)) (node (lf 9372081034555501134010) (lf 9224263839749136498724) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 8043618169236979400728))) (node (node (node (lf 927837191354318991) (lf 8043735266125826129950) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67623924883483) (lf 1157532866306408468) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072629275) (lf 666610812995141646) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440927) (lf 1062957271447273522) (lf 3440927) (lf 3440927))) (node (node (lf 3959660571) (lf 9371756733043346669614) (lf 3959660571) (lf 3959660571)) (node (lf 9445588753034933305504) (lf 1157560355305472038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16846266603) (lf 1062930883167993876) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 1107996566927294538) (lf 3162451) (lf 3162451))) (node (node (lf 100067236446375) (lf 8855419042361449857082) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912724082829) (lf 1062964971585765458) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135043461982863572) (lf 1125984577425653786) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7379409277394614468624)) (node (node (lf 7583703057) (lf 909815644542287880) (lf 7583703057) (lf 7583703057)) (node (lf 51132995625029) (lf 1107960283043577864) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445872513900345131196) (lf 1062940778772643878) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 8855148809891132719132))))) (node (node (node (node (node (lf 1351817) (lf 6641602571436743295004) (lf 1351817) (lf 1351817)) (node (lf 11879686313) (lf 88519813742600) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045637) (lf 6051198665889813790732) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827243729007) (lf 945847186716246054) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 44531361898509) (lf 9371927861033094037534) (lf 44531361898509) (lf 44531361898509)) (node (lf 137451705696443) (lf 1157554856539291668) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003407855771) (lf 6125012664882062114830) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195173) (lf 945864778902454322) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 8855274920576303972398) (lf 50031738740763) (lf 50031738740763)) (node (lf 178126521434181) (lf 108862456250410) (lf 178126521434181) (lf 178126521434181)) (node (lf 68727060930637) (lf 891794094777843732) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 1098993765584846930) (lf 3359063) (lf 3359063))) (node (node (lf 22542605918217) (lf 9372026955618059157562) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 1157559258746617938) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 8707755000186771390490) (lf 2023543) (lf 2023543)) (lf 7379454313390888255504))) (node (node (node (lf 10268844169) (lf 9371900838335818137628) (lf 10268844169) (lf 10268844169)) (node (lf 64324987297813) (lf 141296639754252) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070629994644) (lf 7305649320498383061004) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2105599) (lf 9076689888258703278118) (lf 2105599) (lf 2105599))) (node (node (lf 679957) (lf 8855220876281263800364) (lf 679957) (lf 679957)) (node (lf 12685058221) (lf 909815645750247450) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 882783596854001678) (lf 8389369885) (lf 8389369885)) (node (lf 3457325) (lf 1108015258624950322) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663781805736280084) (lf 9298140893534214635566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 141300532297778) (lf 1646665) (lf 1646665)) (node (lf 1135039063399415980) (lf 8707754996888236507156) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342701)) (node (node (lf 163831125213227) (lf 9298140910026889052236) (lf 163831125213227) (lf 163831125213227)) (node (lf 100949364644900102929465358) (lf 6124949611188743929864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144050661371592886) (lf 7231871364596804927524) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7822257235954015617040))) (node (node (node (lf 1206988891270283277) (lf 6862972508620426952734) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 135802505322663) (lf 1107974028415385612) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 891789696731332620) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 129749620244522) (lf 3293449) (lf 3293449))) (node (node (lf 14295441557) (lf 7379535393577343860780) (lf 14295441557) (lf 14295441557)) (node (lf 17114325179) (lf 141298250367012) (lf 17114325179) (lf 17114325179)) (node (lf 1056861) (lf 7748542316153569624078) (lf 1056861) (lf 1056861)) (node (lf 3506497) (lf 9076743947946906239044) (lf 3506497) (lf 3506497))) (node (node (lf 10551960982613844549646) (lf 9298140896832749518900) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14564270217) (lf 1157536168062566468) (lf 14564270217) (lf 14564270217)) (node (lf 13577380161132323242064) (lf 9224434967738883866644) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3506553)) (node (node (lf 1062952877965025444) (lf 9372026971011221946454) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7583965261) (lf 747672308289945608) (lf 7583965261) (lf 7583965261)) (node (lf 1702429936633724986) (lf 1098968476816916516) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 8043483061248158040088))) (node (node (node (lf 43433863667727) (lf 7822320294045380313118) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622761) (lf 141296774529038) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 9076689873965052117004) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 1062964968028782634) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846089) (lf 9298086849239174463532) (lf 48932092846089) (lf 48932092846089)) (node (lf 2105535) (lf 141298384584742) (lf 2105535) (lf 2105535)) (node (lf 974887) (lf 738671710131486740) (lf 974887) (lf 974887)) (node (lf 3195211) (lf 9076743949046417866822) (lf 3195211) (lf 3195211))) (node (node (lf 160532187643941) (lf 9372062982216054931510) (lf 160532187643941) (lf 160532187643941)) (node (lf 59928820162635) (lf 108862456578118) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867093) (lf 945840589646413850) (lf 68727597867093) (lf 68727597867093)) (lf 3473791)) (node (node (lf 104465417232550) (lf 630578723279699976) (lf 104465417232550) (lf 104465417232550)) (node (lf 6107603027) (lf 7748524298456525225992) (lf 6107603027) (lf 6107603027)) (node (lf 2072701) (lf 945846089083928612) (lf 2072701) (lf 2072701)) (lf 8043681219631762702360)))) (node (node (node (node (lf 1613965) (lf 9297933718055750565916) (lf 1613965) (lf 1613965)) (node (lf 16174686353) (lf 1157560353292206088) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400518164) (lf 7231790286609372577804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 115457138711704186634616894) (lf 1107976775717503014) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 82209907356971112272592904) (lf 6641602578033813061672) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 137451705688218) (lf 1107974028952256532) (lf 137451705688218) (lf 137451705688218)) (node (lf 137453652033690) (lf 738668411596603406) (lf 137453652033690) (lf 137453652033690)) (node (lf 3162407) (lf 1107994367903711282) (lf 3162407) (lf 3162407))) (node (node (lf 119857371906203) (lf 9371846805035894243374) (lf 119857371906203) (lf 119857371906203)) (node (lf 14295834821) (lf 141301337702442) (lf 14295834821) (lf 14295834821)) (node (lf 1639378441600868428) (lf 81371242840084) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3539291) (lf 9224471030620763357266) (lf 3539291) (lf 3539291))) (node (node (lf 101716168335525) (lf 8855355999663247949896) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062963875027697804) (lf 1157559260491448428) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147447) (lf 909811794506760218) (lf 8121147447) (lf 8121147447)) (lf 7527046280379342618640))) (node (node (node (lf 13490135177) (lf 9371927859933582409756) (lf 13490135177) (lf 13490135177)) (node (lf 846777897163456660) (lf 882782501436162060) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135804250415315) (lf 747674507313201164) (lf 135804250415315) (lf 135804250415315)) (node (lf 3187075) (lf 8707809049979369701414) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 6862999537914772619308) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 945840592800858138) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 1062927584633176078) (lf 6376087583) (lf 6376087583)) (node (lf 3195187) (lf 137447141654578) (lf 3195187) (lf 3195187))) (node (node (lf 103914386186389) (lf 9298276001523035996206) (lf 103914386186389) (lf 103914386186389)) (node (lf 99135164195684672269221896) (lf 141301337702450) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523751535) (lf 9224263830953043476500) (lf 8523751535) (lf 8523751535)) (lf 3375473)) (node (node (lf 24741897609229) (lf 9372062994310682837068) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 639585917232857096) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259286072) (lf 9076545771971115532324) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 9371783738148436525072))) (node (node (node (lf 13758505101) (lf 9297942726354516951070) (lf 13758505101) (lf 13758505101)) (node (lf 3825655833) (lf 1157506477624295438) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 76973196328972) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 137447141163050) (lf 3293453) (lf 3293453))) (node (node (lf 117110136348821) (lf 9297996777246626889772) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325167) (lf 1157533966891794468) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 9224317870850037137422) (lf 1777873) (lf 1777873)) (node (lf 3195205) (lf 1126007667170328644) (lf 3195205) (lf 3195205))) (node (node (lf 270367) (lf 9297996782744185028662) (lf 270367) (lf 270367)) (node (lf 181424653697099) (lf 107762944950340) (lf 181424653697099) (lf 181424653697099)) (node (lf 16175177937) (lf 9076897043945958047764) (lf 16175177937) (lf 16175177937)) (lf 3309947)) (node (node (lf 8707709976289488437388) (lf 9298276025712291807322) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965201) (lf 74770146476040) (lf 7583965201) (lf 7583965201)) (node (lf 139105067163867) (lf 9076680879959936892964) (lf 139105067163867) (lf 139105067163867)) (lf 6862963498122637312024))) (node (node (node (lf 96217938927759) (lf 9298059819944828796958) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622809) (lf 1157515274120101908) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978123) (lf 945832894944395276) (lf 67626206978123) (lf 67626206978123)) (node (lf 3391773) (lf 1126015363751493674) (lf 3391773) (lf 3391773))) (node (node (lf 10268876937) (lf 9298140892434703007788) (lf 10268876937) (lf 10268876937)) (node (lf 2105533) (lf 1157536166049300518) (lf 2105533) (lf 2105533)) (node (lf 16174882985) (lf 7305658332095684329492) (lf 16174882985) (lf 16174882985)) (node (lf 3342667) (lf 1126008766681956422) (lf 3342667) (lf 3342667))) (node (node (lf 12148088997) (lf 8855355991966666555450) (lf 12148088997) (lf 12148088997)) (node (lf 59928551661581) (lf 1157562556476244038) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028083) (lf 891797393312727066) (lf 139104933028083) (lf 139104933028083)) (lf 6862873421732043227152)) (node (node (lf 3288719401) (lf 725160912994074632) (lf 3288719401) (lf 3288719401)) (node (lf 133605361377491) (lf 9224263824355973709832) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672121417788) (lf 9076861023945032040484) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9372026936926361485336)))) (node (node (node (node (lf 882795696851353736) (lf 7379508363183486566428) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 1482805) (lf 725160913262510092) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 8707529812508821061644) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153061709118619838) (lf 8707745999584586399782) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 79724190736521) (lf 8043618178033072422952) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 738678859909857306) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 7453232281387094294542) (lf 6241869901) (lf 6241869901)) (node (lf 3506473) (lf 111058056986674) (lf 3506473) (lf 3506473))) (node (node (lf 1286173) (lf 8043708253324154880046) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 141303753916458) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057873101) (lf 7305793440084505690132) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440993) (lf 1126035154961088622) (lf 3440993) (lf 3440993))) (node (node (lf 101716168335497) (lf 9372081006510169096264) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197556295) (lf 135247849963553) (lf 61028197556295) (lf 61028197556295)) (node (lf 140204444672215) (lf 9002956948562189631514) (lf 140204444672215) (lf 140204444672215)) (lf 9371720687753653223440))) (node (node (node (lf 110512261177481) (lf 8043537107742221467678) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675319459988) (lf 891789700690919436) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116164807) (lf 8707610877302113878028) (lf 135804116164807) (lf 135804116164807)) (node (lf 3416479) (lf 9224317884044176670758) (lf 3416479) (lf 3416479))) (node (node (lf 29139004497941) (lf 7822230229749414133804) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341791) (lf 84669777584154) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 7748515294555805351950) (lf 8523604047) (lf 8523604047)) (node (lf 3424567) (lf 891820485741428804) (lf 3424567) (lf 3424567))) (node (node (lf 846764701413179532) (lf 8043618184630142189620) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13490512069) (lf 8657944626) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574767) (lf 8707809040083765051412) (lf 69826572574767) (lf 69826572574767)) (lf 3482023)) (node (node (lf 90673421238059478307651596) (lf 9298140911126400680014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114363102445710) (lf 7305577260705321746440) (lf 114363102445710) (lf 114363102445710)) (node (lf 16712114393) (lf 90167335796772) (lf 16712114393) (lf 16712114393)) (lf 9150485859658302554128))) (node (node (node (lf 13758603405) (lf 7379517371482252951582) (lf 13758603405) (lf 13758603405)) (node (lf 8120639541) (lf 1157515273717448718) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 8707745985290935238668) (lf 14564384981) (lf 14564384981)) (node (lf 3375377) (lf 1107993268392067114) (lf 3375377) (lf 3375377))) (node (node (lf 14429708441) (lf 7822338316140471222316) (lf 14429708441) (lf 14429708441)) (node (lf 499769) (lf 1157554857613033508) (lf 499769) (lf 499769)) (node (lf 1712289) (lf 7748326146669990330388) (lf 1712289) (lf 1712289)) (node (lf 3162439) (lf 7748542346939895201862) (lf 3162439) (lf 3162439))) (node (node (lf 1319071) (lf 9371864823832450269238) (lf 1319071) (lf 1319071)) (node (lf 129206509478091) (lf 1157562556342026308) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577896691) (lf 738675008666370074) (lf 16577896691) (lf 16577896691)) (lf 3416479)) (node (node (lf 61026049810471) (lf 9372081032898448162936) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448465) (lf 882780298319118344) (lf 14027448465) (lf 14027448465)) (node (lf 138005018534075) (lf 891802893555384356) (lf 138005018534075) (lf 138005018534075)) (lf 7379508360984463310872))) (node (node (node (lf 95668115996815) (lf 8855364983772758523934) (lf 95668115996815) (lf 95668115996815)) (node (lf 32439015923739) (lf 141297176625172) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 1107962482066833420) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522845) (lf 891820483057057842) (lf 3522845) (lf 3522845))) (node (node (lf 2080612379) (lf 7379508373079091216430) (lf 2080612379) (lf 2080612379)) (node (lf 1450145) (lf 91270270533670) (lf 1450145) (lf 1450145)) (node (lf 16107765928) (lf 81367216242708) (lf 16107765928) (lf 16107765928)) (node (lf 3539277) (lf 945866979804856394) (lf 3539277) (lf 3539277))) (node (node (lf 3154452519) (lf 9298086856935755857978) (lf 3154452519) (lf 3154452519)) (node (lf 100344827939109294114897932) (lf 1157559258209747018) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104933028021) (lf 84669777723418) (lf 139104933028021) (lf 139104933028021)) (lf 7379400270195359711248)) (node (node (lf 7583703085) (lf 738678858701897736) (lf 7583703085) (lf 7583703085)) (node (lf 133055538446547) (lf 9002956938666584981512) (lf 133055538446547) (lf 133055538446547)) (node (lf 139105067180221) (lf 882796790993469478) (lf 139105067180221) (lf 139105067180221)) (lf 7379409283991684235292)))) (node (node (node (node (lf 40134926016521) (lf 9297996768450533867548) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 1157515273583230988) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 7305604284502109274124) (lf 134704470204565) (lf 134704470204565)) (node (lf 1056895) (lf 7748524314949199642662) (lf 1056895) (lf 1056895))) (node (node (lf 7674638256168252850312) (lf 9372080988917983051816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 88521021210650) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 9076545759876487626766) (lf 8389369941) (lf 8389369941)) (node (lf 3260715) (lf 1098993765584617522) (lf 3260715) (lf 3260715))) (node (node (lf 33537051025421) (lf 9150539919346505515054) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393167559) (lf 141300398063666) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091565) (lf 9076680871163843870740) (lf 139104396091565) (lf 139104396091565)) (lf 3539297)) (node (node (lf 6789194545579406164104) (lf 9298113888429124780108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028197523471) (lf 1157560360539963508) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204310192311) (lf 9224434971037418749978) (lf 140204310192311) (lf 140204310192311)) (lf 7379508356586416799760))) (node (node (node (lf 24740957921293) (lf 7600833264370896437278) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544570728486) (lf 1157554856002420748) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1108004270019068102) (lf 891789696731267084) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3547567) (lf 9224480013630762303526) (lf 3547567) (lf 3547567))) (node (node (lf 10537345173) (lf 9150395803058917769260) (lf 10537345173) (lf 10537345173)) (node (lf 8523341871) (lf 1098966830100152346) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 891790798927478798) (lf 778329) (lf 778329)) (node (lf 3375425) (lf 7748542345840383574084) (lf 3375425) (lf 3375425))) (node (node (lf 52231030431771) (lf 7822338320538517733428) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027399365) (lf 141303753916466) (lf 14027399365) (lf 14027399365)) (node (lf 69826438094895) (lf 9224317874148572020756) (lf 69826438094895) (lf 69826438094895)) (lf 3408249)) (node (node (lf 130304812884133) (lf 9372081009808703979598) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465225) (lf 9076464691784659927048) (lf 5436465225) (lf 5436465225)) (node (lf 69827377979451) (lf 909817289648783396) (lf 69827377979451) (lf 69827377979451)) (lf 9371900831738748370960))) (node (node (node (lf 1171471) (lf 8855274911780210950174) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 1157532865903755278) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 7748524300655548481548) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 108859033698346) (lf 3490065) (lf 3490065))) (node (node (lf 14362591384) (lf 9150503889449974857772) (lf 14362591384) (lf 14362591384)) (node (lf 1564861) (lf 1157560355171254308) (lf 1564861) (lf 1564861)) (node (lf 974959) (lf 738671706104954900) (lf 974959) (lf 974959)) (node (lf 3424585) (lf 9224281872839343685702) (lf 3424585) (lf 3424585))) (node (node (lf 1351717) (lf 9371900852629469298742) (lf 1351717) (lf 1351717)) (node (lf 128656686547147) (lf 945864784204152902) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577880275) (lf 7748380193164053757978) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 91277957943850287122137102) (lf 141303082745889) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948553) (lf 74774173073416) (lf 16174948553) (lf 16174948553)) (node (lf 9372081034555501002938) (lf 7748542328248197529636) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 9297996766251510611992))) (node (node (node (lf 113261375897743) (lf 8043744273325080887326) (lf 113261375897743) (lf 113261375897743)) (node (lf 94905178124558541550665754) (lf 891801246838079508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 7305577264003856629774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473695) (lf 107759522054194) (lf 3473695) (lf 3473695))) (node (node (lf 6107144219) (lf 7896026214343152943150) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 1157562554328760358) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 81371242774548) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 1062964968163213394) (lf 3391829) (lf 3391829))) (node (node (lf 11678318759) (lf 9150566947541339553850) (lf 11678318759) (lf 11678318759)) (node (lf 130305886871749) (lf 1157554860700041298) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135043461982863540) (lf 7305793443383040573466) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7526983229984559317008)) (node (node (lf 11879702701) (lf 1157536164036034568) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158341) (lf 9076897037348888281096) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609606975676) (lf 1107976775717437478) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 9297870667660967264284))))) (node (node (node (node (node (lf 1613961) (lf 7379472334386467536924) (lf 1613961) (lf 1613961)) (node (lf 16174686381) (lf 141296371875848) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 6124985642184786214924) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243663455) (lf 1062940778772709414) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 26939175854089) (lf 9298239963929923944478) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004373065261210) (lf 141297177182228) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407790235) (lf 738668407570071566) (lf 138003407790235) (lf 138003407790235)) (node (lf 3227941) (lf 1062958370958917682) (lf 3227941) (lf 3227941))) (node (node (lf 6107389979) (lf 9297996778346138517550) (lf 6107389979) (lf 6107389979)) (node (lf 178126521466949) (lf 141300532297770) (lf 178126521466949) (lf 178126521466949)) (node (lf 68727060930605) (lf 909808493555761172) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 1108000964973805650) (lf 3359067) (lf 3359067))) (node (node (lf 10920724719606218145800) (lf 9298276008120105762874) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 130305886822541) (lf 1157560358258262098) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523817079) (lf 891797395997245466) (lf 8523817079) (lf 8523817079)) (lf 6641602564839673528336))) (node (node (node (lf 11342585993) (lf 8855419025868775440412) (lf 11342585993) (lf 11342585993)) (node (lf 134702859460773) (lf 88520081686540) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 7748371178268217606156) (lf 1761367) (lf 1761367)) (node (lf 2105597) (lf 9224263840848648126502) (lf 2105597) (lf 2105597))) (node (node (lf 417819) (lf 9297942734051098345516) (lf 417819) (lf 417819)) (node (lf 12685058205) (lf 1157536165243994138) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 891790796242960398) (lf 6376087639) (lf 6376087639)) (node (lf 3506477) (lf 1126029657402867762) (lf 3506477) (lf 3506477))) (node (node (lf 85837127663781805736280076) (lf 9371927869829187059758) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 111061479538738) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218401956012) (lf 891794097462362132) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3285391)) (node (node (lf 163831125229611) (lf 9298239989218691383372) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912858300615) (lf 630578717978099720) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144050111280234678) (lf 7305658340891777351716) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 8043618164838932889616))) (node (node (node (lf 1207006484530069517) (lf 7379481342685233922078) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16577388711) (lf 1157560353560641548) (lf 16577388711) (lf 16577388711)) (node (lf 5973401625) (lf 909804095509250060) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 7382384682) (lf 3326217) (lf 3326217))) (node (node (lf 117110136316053) (lf 7527109346167288709164) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292335) (lf 90170758414372) (lf 12819292335) (lf 12819292335)) (node (lf 729169) (lf 945833994456023054) (lf 729169) (lf 729169)) (node (lf 3522881) (lf 9224317900536851087428) (lf 3522881) (lf 3522881))) (node (node (lf 10671579279) (lf 9372026952319524274228) (lf 10671579279) (lf 10671579279)) (node (lf 7969930299079227113608) (lf 945863684692525124) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 111225898279995991998988336) (lf 1098959680724385812) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3187075)) (node (node (lf 1062946280693858444) (lf 9372081014206750490710) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448785) (lf 7231871349203642138632) (lf 5436448785) (lf 5436448785)) (node (lf 140204713140467) (lf 1107975676205875236) (lf 140204713140467) (lf 140204713140467)) (lf 7379409281792660979736))) (node (node (node (lf 1215997190170869775) (lf 8043681222930297585694) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622837) (lf 1157559254183215118) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 9224263826554996965388) (lf 16711884953) (lf 16711884953)) (node (lf 3473689) (lf 115456103563306) (lf 3473689) (lf 3473689))) (node (node (lf 10330573028833030774804) (lf 9371873825534146887724) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548473) (lf 141298384650278) (lf 1548473) (lf 1548473)) (node (lf 581671) (lf 747678904822841364) (lf 581671) (lf 581671)) (node (lf 3244363) (lf 9224317901636362715206) (lf 3244363) (lf 3244363))) (node (node (lf 160532187676709) (lf 9372080996614564446262) (lf 160532187676709) (lf 160532187676709)) (node (lf 59928551710789) (lf 108860309094470) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867061) (lf 1062934181702877210) (lf 68727597867061) (lf 68727597867061)) (lf 3506559)) (node (node (lf 104465417232526) (lf 1157502079175065608) (lf 104465417232526) (lf 104465417232526)) (node (lf 1522266157846528083) (lf 891787500392595464) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727732084845) (lf 9076743930354720194596) (lf 68727732084845) (lf 68727732084845)) (lf 9298059816646293913624)))) (node (node (node (node (lf 1351829) (lf 9371720694350722990108) (lf 1351829) (lf 1351829)) (node (lf 3691421747) (lf 1125988426656464904) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 7305577262904345001996) (lf 119311307530437) (lf 119311307530437)) (node (lf 115457138711704186097745982) (lf 1125991174495420454) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 82209907429036952849072140) (lf 7379508369780556333096) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548349) (lf 1157560354097512468) (lf 1548349) (lf 1548349)) (node (lf 137453651968154) (lf 747675606824828942) (lf 137453651968154) (lf 137453651968154)) (node (lf 3211559) (lf 1126008766681628722) (lf 3211559) (lf 3211559))) (node (node (lf 981886983952629915) (lf 8043699246124900122670) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14295867589) (lf 141303082745898) (lf 14295867589) (lf 14295867589)) (node (lf 1639371844329504812) (lf 1098959680723894292) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3318163) (lf 9224480037820018114642) (lf 3318163) (lf 3318163))) (node (node (lf 11342766245) (lf 9298077857433082495048) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027648652) (lf 1157560360003092588) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 66528440148023) (lf 9076707896060143026202) (lf 66528440148023) (lf 66528440148023)) (lf 7822194185559232315408))) (node (node (node (lf 13490266249) (lf 9372026939125384740892) (lf 13490266249) (lf 13490266249)) (node (lf 1098981675520925860) (lf 1157532865769537548) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384979) (lf 7231871351402665394188) (lf 14564384979) (lf 14564384979)) (node (lf 3252619) (lf 945847188595556390) (lf 3252619) (lf 3252619))) (node (node (lf 1946361877) (lf 7379508371979579588652) (lf 1946361877) (lf 1946361877)) (node (lf 16980091037) (lf 1157540563290570778) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 78072707956750) (lf 6376054863) (lf 6376054863)) (node (lf 3227955) (lf 1126035154961088562) (lf 3227955) (lf 3227955))) (node (node (lf 103914386186381) (lf 9372062977818008420398) (lf 103914386186381) (lf 103914386186381)) (node (lf 12101460473106039095304) (lf 129753177489458) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584211023) (lf 7748542319452104507412) (lf 7584211023) (lf 7584211023)) (lf 3408241)) (node (node (lf 59926403964965) (lf 9372081008709192351820) (lf 59926403964965) (lf 59926403964965)) (node (lf 114363102478534) (lf 7748272096877392019464) (lf 114363102478534) (lf 114363102478534)) (node (lf 13872528070710125068344) (lf 90163309264932) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 7600959357463881646096))) (node (node (node (lf 112710479126669) (lf 9371729702649489375262) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639543) (lf 725164211931660302) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 1107962482066341900) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 891820483057057834) (lf 3326221) (lf 3326221))) (node (node (lf 14295670933) (lf 9371783753541599313964) (lf 14295670933) (lf 14295670933)) (node (lf 516157) (lf 1157536165915082788) (lf 516157) (lf 516157)) (node (lf 2105561) (lf 1107963581578461198) (lf 2105561) (lf 2105561)) (node (lf 3227973) (lf 9076897070334237114436) (lf 3227973) (lf 3227973))) (node (node (lf 270365) (lf 9371783759039157452854) (lf 270365) (lf 270365)) (node (lf 181425459003467) (lf 141300398407748) (lf 181425459003467) (lf 181425459003467)) (node (lf 16175177905) (lf 9224480003735157653524) (lf 16175177905) (lf 16175177905)) (lf 3342715)) (node (node (lf 1433647) (lf 9372081016405773746266) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 945830694041763848) (lf 14027448525) (lf 14027448525)) (node (lf 139105067032763) (lf 7453376408669798318116) (lf 139105067032763) (lf 139105067032763)) (lf 7527046284777389129752))) (node (node (node (lf 113810124972175) (lf 8043699237328807100446) (lf 113810124972175) (lf 113810124972175)) (node (lf 1531963) (lf 747686058761961492) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 9002956940865608237068) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440925) (lf 1126029657402867754) (lf 3440925) (lf 3440925))) (node (node (lf 14563877001) (lf 9371927868729675431980) (lf 14563877001) (lf 14563877001)) (node (lf 1515697) (lf 945847192018108454) (lf 1515697) (lf 1515697)) (node (lf 16711753897) (lf 7748380189865518874644) (lf 16711753897) (lf 16711753897)) (node (lf 3391821) (lf 9076897071433748742214) (lf 3391821) (lf 3391821))) (node (node (lf 12148121765) (lf 9298077849736501100602) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114947140) (lf 1157540566511796298) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905641320629) (lf 909811792090644506) (lf 136905641320629) (lf 136905641320629)) (lf 7379382255796850196496)) (node (node (lf 3288719377) (lf 666607520298729480) (lf 3288719377) (lf 3288719377)) (node (lf 119861130461395) (lf 7748542312855034740744) (lf 119861130461395) (lf 119861130461395)) (node (lf 114852675792886373586534460) (lf 1107975676206366756) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9372080980121890029592)))) (node (node (node (node (lf 1122313) (lf 9371765730346996776988) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 1157506477490077708) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 666609718046916620) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754603163838) (lf 882796793812254758) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 6493974569610265067656) (lf 9371783751342576058408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094009373) (lf 747686059164614682) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 7748380186566983991310) (lf 8389369947) (lf 8389369947)) (node (lf 3162411) (lf 1107996566926999602) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 8855364992568851546158) (lf 15944730714125) (lf 15944730714125)) (node (lf 5302198343) (lf 137449758998570) (lf 5302198343) (lf 5302198343)) (node (lf 132507057873069) (lf 7748515297854340235284) (lf 132507057873069) (lf 132507057873069)) (lf 3473761)) (node (node (lf 12416524455) (lf 9298086866831360507980) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 135248588226670) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672183) (lf 9076743924857162055706) (lf 140204444672183) (lf 140204444672183)) (lf 7379481334988652527632))) (node (node (node (lf 110512261243017) (lf 6420241643651337650206) (lf 110512261243017) (lf 110512261243017)) (node (lf 9002857885867424645268) (lf 1157533965281181708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 747674511339733004) (lf 14430134471) (lf 14430134471)) (node (lf 3449251) (lf 1098969576329035814) (lf 3449251) (lf 3449251))) (node (node (lf 46731190542357) (lf 7896017206044386557996) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341883) (lf 88521021702170) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 7453376396575170412558) (lf 6375989279) (lf 6375989279)) (node (lf 3506487) (lf 9002902928456405270596) (lf 3506487) (lf 3506487))) (node (node (lf 1302559) (lf 9297996781644673400884) (lf 1302559) (lf 1302559)) (node (lf 14027399367) (lf 17247879218) (lf 14027399367) (lf 14027399367)) (node (lf 62129856700463) (lf 945837292990906388) (lf 62129856700463) (lf 62129856700463)) (lf 3506545)) (node (node (lf 90673421238059478307602444) (lf 9371927887421373104206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 113813011087502) (lf 7453151213295266594824) (lf 113813011087502) (lf 113813011087502)) (node (lf 9445854497302812229816) (lf 1107975676205809700) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9298059812248247402512))) (node (node (node (lf 13758734477) (lf 8043600158137004769310) (lf 13758734477) (lf 13758734477)) (node (lf 3825541145) (lf 1157516373229092878) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 882782500161093644) (lf 14564384969) (lf 14564384969)) (node (lf 3408145) (lf 909835981346619434) (lf 3408145) (lf 3408145))) (node (node (lf 14429905049) (lf 7896125292435443646508) (lf 14429905049) (lf 14429905049)) (node (lf 466993) (lf 90170758905892) (lf 466993) (lf 466993)) (node (lf 140751985574048) (lf 693635713857699860) (lf 140751985574048) (lf 140751985574048)) (node (lf 3211591) (lf 909835983762571334) (lf 3211591) (lf 3211591))) (node (node (lf 1319069) (lf 7896134305132256542774) (lf 1319069) (lf 1319069)) (node (lf 129207314784459) (lf 909835987185123398) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846332147) (lf 747682203894595610) (lf 16846332147) (lf 16846332147)) (lf 3441021)) (node (node (lf 34637770743823) (lf 88520082333708) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027432137) (lf 891787497708077064) (lf 14027432137) (lf 14027432137)) (node (lf 138004481663163) (lf 9002902910864219226148) (lf 138004481663163) (lf 138004481663163)) (lf 7379517368183718068248))) (node (node (node (lf 113260302041231) (lf 9298086841542593069086) (lf 113260302041231) (lf 113260302041231)) (node (lf 67623924949035) (lf 88520618557460) (lf 67623924949035) (lf 67623924949035)) (node (lf 50033349713947) (lf 9076897039547911536652) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359007) (lf 909834881834975282) (lf 3359007) (lf 3359007))) (node (node (lf 32437673631771) (lf 7822230230848925761582) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105521) (lf 141298385141798) (lf 2105521) (lf 2105521)) (node (lf 16644636840) (lf 891794094777778196) (lf 16644636840) (lf 16644636840)) (node (lf 3359055) (lf 9076743951245441122378) (lf 3359055) (lf 3359055))) (node (node (lf 1324087980348211239) (lf 9371873833230728282170) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912724082885) (lf 1157560357721391178) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905641074869) (lf 1098962979258777626) (lf 136905641074869) (lf 136905641074869)) (lf 9371648630159615164432)) (node (node (lf 3288670225) (lf 88519813185544) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 9076743914961557405704) (lf 1744981) (lf 1744981)) (node (lf 139104664527037) (lf 891803990382428198) (lf 139104664527037) (lf 139104664527037)) (lf 7600770212876601507868)))) (node (node (node (node (lf 40134926082057) (lf 9371783744745506291740) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 747686058225090572) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098997070630109380) (lf 8707556834106585333772) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1056893) (lf 8707755006783841157158) (lf 1056893) (lf 1056893))) (node (node (lf 7674638256168252833928) (lf 6641611587432091074604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 141297579343898) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 78068681359374) (lf 6241820701) (lf 6241820701)) (node (lf 3309867) (lf 1108000964973576242) (lf 3309867) (lf 3309867))) (node (node (lf 51129237069837) (lf 9371900848231422787630) (lf 51129237069837) (lf 51129237069837)) (node (lf 13826064583) (lf 108856349179937) (lf 13826064583) (lf 13826064583)) (node (lf 132507057627309) (lf 9224254823753788719124) (lf 132507057627309) (lf 132507057627309)) (lf 3178861)) (node (node (lf 32438747504683) (lf 9371900864724097204300) (lf 32438747504683) (lf 32438747504683)) (node (lf 61029271330831) (lf 1157562559563251828) (lf 61029271330831) (lf 61029271330831)) (node (lf 1144050661371822294) (lf 1098962979259269146) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7379517363785671557136))) (node (node (node (lf 42333143965709) (lf 8043555122140730982430) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639143) (lf 88520082178060) (lf 12416639143) (lf 12416639143)) (node (lf 1777753) (lf 945832893065019404) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 107756703334442) (lf 3383707) (lf 3383707))) (node (node (lf 99516339658901) (lf 9297969755648862617644) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341855) (lf 1107974029354909722) (lf 8523341855) (lf 8523341855)) (node (lf 1056863) (lf 9002902898769591320590) (lf 1056863) (lf 1056863)) (node (lf 3408193) (lf 8707809066472044118084) (lf 3408193) (lf 3408193))) (node (node (lf 10551960966121102983182) (lf 9371864822732938641460) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14564270277) (lf 137449758998578) (lf 14564270277) (lf 14564270277)) (node (lf 13503584177088541343790) (lf 1062930883302752276) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3424633)) (node (node (lf 130303739076749) (lf 9298140914424935563348) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965263) (lf 7748326140072920563720) (lf 7583965263) (lf 7583965263)) (node (lf 68727731871803) (lf 945846087204618276) (lf 68727731871803) (lf 68727731871803)) (lf 9372026932528314974224))) (node (node (node (lf 25840603766799) (lf 9297996769550045495326) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 891801246435426318) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 8707754992490189996044) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 1107994367903711274) (lf 3522833) (lf 3522833))) (node (node (lf 14362787992) (lf 9298077842039919706156) (lf 14362787992) (lf 14362787992)) (node (lf 1564857) (lf 1125990077601628196) (lf 1564857) (lf 1564857)) (node (lf 909383) (lf 7305649324896429572116) (lf 909383) (lf 909383)) (node (lf 3457353) (lf 8707809067571555745862) (lf 3457353) (lf 3457353))) (node (node (lf 29140078370853) (lf 9298140897932261146678) (lf 29140078370853) (lf 29140078370853)) (node (lf 128657491853515) (lf 945864782056669254) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846315731) (lf 747682207921127450) (lf 16846315731) (lf 16846315731)) (lf 3359103)) (node (node (lf 97318524477583) (lf 17247879201) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 1107960283043086344) (lf 14027399313) (lf 14027399313)) (node (lf 9372081034554964132026) (lf 909817292064899108) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9371783742546483036184))) (node (node (node (lf 1187857) (lf 8855419026968287068190) (lf 1187857) (lf 1187857)) (node (lf 138001394393243) (lf 1157536164841340948) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357895706) (lf 7453151216593801478158) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490079) (lf 1107993268392067122) (lf 3490079) (lf 3490079))) (node (node (lf 50031738724379) (lf 9150404811357684154414) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 10804936746) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846250187) (lf 1107966880112787476) (lf 16846250187) (lf 16846250187)) (node (lf 3424597) (lf 9003074072938827055186) (lf 3424597) (lf 3424597))) (node (node (lf 12215189671) (lf 9298140900131284402234) (lf 12215189671) (lf 12215189671)) (node (lf 112713566560397) (lf 115456103563297) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117027414004367540) (lf 7748515301152875118618) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 8043492064049366286352)) (node (node (lf 11879702697) (lf 945844441561317384) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 9224479997138087886856) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609606910140) (lf 882796790993535014) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 9371657643955939688476))))))
set_option maxRecDepth 524288 in
private def p27147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc339854b02520f241e6803b12a21e8401b809e817f3f74056862b0c4e06dc29185250a061894314896512c6186c7ef85af0e7a1cfc3a286350c6e18ec3a987310cd202fc3ec815101d6005c7e087a11fc707ec1e6854a817f189c31289670c36030405f895d1266127414ac2950bdd3f7e12d82550fb202fc4994fdd853218ac31381b70a46149431282f905da3f747ef8fe1902e016409a4fdf8a06189431489650c56258c31389670c36133c17c82f3094a0a6c2f78fcf0ea60b5c12c825b0c6a224c3ec872f01e2152c01b83c912a13f76312862912ca189c4b384cf0ac61594211895c9f9f0a6c25285af0bde1cf47e6c7550ea53f0626982f905ee014404f4299853229b27a6c94f060d29b6314862b09e5253e369868b02cd1a9634486a38e1e1b4214cc62b0c4e06dc29286250c5225944b382f305da0b940fa84db0abe3e0449985671fa2253a0fac55909b506de17681b705e63f0431484d90c4e3f34116857c836f189431489650c4e259c7ee81b70ac615947e7895d09fa18ac314862709a613cc278816914da14aa0dbcf4d02ba140c312862b12c6189c4b3861b007606fc46181f5053206dc35186a50c6a18e439787590bde130c2a54f4d9fba3f0427e84d90a061894314862b12c6189c4b3861b09a60be41768135102e129414d85ef0ea618d43978f4d0af63f64536852b12aa05a41e2889303f2152a7eec4d90c4a18a44b2862712ce24cc2be85671f9e3d327e0c00f1f813f6e0b484f29fb318a431584f09faf13647e9c6290c4e08ac2be494f850a253a7e0c00909fa136431586290c4e134c17b82ed038614ac1c58fc1083a15ea7e0cfd31f813f5607f85bf15853f4e312862912ca189c4b382f305da159c11789329f9f00247e74fd1973e2c4c13b8b389f9f00ec28186250c52259431589630c4e259c30d84cf1f9a05740df88c30a5607d414c81b7070e1a94212863912ba1d642b2849d0bdd3f36312862912ca189c4b382f305da08dc4998fcb8ace3f1e56d8fc715153f265ce84dd17253f0e5878a3d035a2b527a6c62505f20bcc1768fc3151604d440b8f4d15b608dc4998fc7843a2ce27a6c625099e0be41798f4d000a257407880b70fb13f065898a430c4a0bdc1768fc115b53f160e488c29f87290c31282f705da003c56d8b131f83070c0d688c29f7f0a140894fbd96fa3eee0558b309f6b051c0864f4386d23d0a7d9c369035a02043c646418d1a1d1c32046cb8c56189c5888b731716148c29584d90352068c34b869f0c5a18c434186cb0dd63ecc5a78fb5172600445438fb700262b627dcc43706453ede11281669f6b18a4313857b083a105454380a517053ece31586270a4614ac0d484d90c523ecc5c9857d042a3ed40b38ad89f6b18a4313857d04562a1c0518b369f6718ac313852309f62e6c29581a90c5218947d98ad9037e29041b4834f060e16ec2b289ac9f6718ac3148163030613ca102c20502d206727d8c2db0b5a3e4c3604f9f87ae3e7a7d7cf9102513eb617281489f4f132c7d3860c9f5714cc7d4c4cb0c223e9e3af87109f4b055c26b4f9b9f36122a7d1c55709b53e860fe81c89f3f0c241a34a2f945628bc17d4a6d86120e2a535ca6d14d60bea7cec6bf05b53e6e1f783f10abe123a485c3530719218e431806300c2211a431c86300be242a7ccc5550b413e5e2228f909f2b18f438e4f938c6e1cfa7c8c4cb0cda1d543894f8f94e204827c6c7550d451c6631d871909951a9e14c84a18942142c0db83750d4e1bce38d86f28ebf1d843af4f8b89f614a27c4c41d045d3e1e10282a502d2286e50e8a1b05f53e1610282a502d2070a56fcadf15c20bea7c1c55b09b53e060b482a5045d3dfe27d84da94e319cc16d863b0d8929be5378a7105f53df65808aff05f52b8e5718ae505f529d65398a7505f53cfe1a68f3f03491d36387874c8d731d8435c46118c3a18427bdc7550cd93de631185491eef0b6c39987350d853dd620b83f29ee7132c38387610e213dc63b087049edf1cb47b6c7610ded1c7e3a3871e9ed73cfc1a74f698d2e18b438f85108a1b18b438f850c9ecf18ac3138625137a14d44dc48a78c4e229c4884a5983aa076c52c49138c56189c3128931125614144894f6585ee0b940f24f2d89a6001c000838e8db71574796469b8e1e1b6a317c62f0d3518ce31986a09ec71a8418186330da53d861a88f5f9e7e069a328c7490ca11b9e39c86e69e773cec2708abb01522e0a345c6330d153d4631586271ea13d760d78f5b82ce3d667a586968df73ccc37d4f57808228f27aac33509e13d4e0ea81a29ea30df42914f3b8abe3cea7a7cb99072a2daa796c6290c4a3cb27a6c4cf001e004c2124f4b8e8e1a0a7a4c7470c913d1e3148627083215ea358c7270d613d162c8892e9377163c4dd4f2f9e7a0d42453c62b0c4e3cbc4534f43869e3d0679a83029e7f1a7c79ec70f0dd53cee27084e71e3e3cc45b44f398dae1b9279bc34f060e3cd63718f338e8e1b2a798c6290c4a10d42cf4f2f8c56189c284850b12513cb621c859e914f229c28288a49e5706cc1b5811700913ca60d78ad89e4f0d9c1834f25835e059a36bc7490dad1a6e34d81a49e471ce434d4f21886e0fd278fc4e509c22e6278ec5090a16272278dcb7309ba2dda347c7490d1d3c665c181d515e13c5e1e481f90a91) (q (ReplayFast.packedGroup 6 0x27744e946318c52189c318857d019e15ea318c0530ab218c4115896300120bdc17681cd127e26b2318c559030618a4313858307ee258c029862b0c4e18941b68fc5060a1b4431886891592058a7e2c009001e2872514cb1d1452014a564c5090a16274a514cb3106da00245144299830618ac31486270a560a6429181a9042a08ac26c8f470af60fdc7e28ac902c22c727e2c6a502c202ac56946a581562d220b0c1610d4a0c123f5cb31171e0bcc17287ea9f1308ac0604f2d96a60d9c5bb4a038c52189c31289d50b1e271a4eec50911e526b631386250c56274c26982f905ee0bb404f81cd0f8223cc0208509147924fe3158625127d26a6315862909f124fe282850b11e12386315862909a6133c1a384f08fb3107404a40538fb2014c312862b1352189c4d7893f0a0e0304470499f848e169249fc93f12cb060c536493f80a61f6456a86250c5226b431389af127e267c2b28b8d0b0602547ec821516960c944aa8302927f014c59887d915aa189431489ad0c4e26bc1fb893f169625742b3821d171a2a1420c896381562df249fc05316621f6456a86290c4a26b431389af12c224fc2b3821d171a1074542496185e60bb47c4822c92bb0c1c4aac6a502c925463158629033213ca499c63d0cbd230e17b87d90c4a014c31389af0c5626a417681cd11c2141c7e148938c52189c267857d0b06156421047d980161f62411c4d305f20bdc01a809e8fb318a431584f30c4a1f640b6893e902f18ac314818f09e51f6602986290c4a26b431389af0c560bcc17282150ace1f645c6857d166215542798b8f031e1fae3d08af28fb30bb402982f70c4a18ac4d48627135e141c0e488e08f43092436fc23b00b118de181849d8d4a058a14cc62b0c52189c2be84d90a4506de33687550cc504c631c873280a7189c315852b0a0618a431289ad135e186c26782f905e60bb409880530012208c00080f1036e1fac49f845304b63f3c2b1800b046d06de3148625135a095431389af0ace140c30d84cf05f20bcc09880530012208c0788fcf08a61faa098c5030c5218944d68627135e186c26782f905e60bb4098800502de003c49f80f1026a159c12a87eb1046114c7e7413185ee0bb40e140c385ee0bb40b780010399030617b82ed038902fe39a86de80b33f6405f86250c52259431589630c4e259c06089550a0a01644ae8565036e2e3204ac6290c4e0bcc17685830022004c11640598186003431280c112aa016400b84d305f20bdc04a40c38c4a03044aa8059002e134c17c82f70186025604f80950f41030e0048059002e133c269834705f20bcc0788421086e037a060c0c1017e030c5c684d305320c24098838e853302fc3148627036f15ec2ac8fbc826302fc06080c3171a016400b84d3099e0c247cf8389001210842ac84db06aa3ee2061c0bf0c4a18a44b2862712ce134c26785630aca2574184842500120e3a060c0bf0c4a18ac4b1862712ce134c28388c30182015c1c740c18c4a18ac4b1862712ce141c46180c300b2005c31489650c36133c17c82f305da0bf4184895d0aca112c24e85af0e7a18d437e840d015a03c43ec80b71fc10256312862b12c6189c4b38505017e0bdc1768a3d00823f1202cc0bf0c4a18a44b2862b12c6189c4b384d3012a141c28288c312aa030c31b81b7071e00ec02880590f42205c0a981fb094a0a6c06086570c6a19b409381290262114c3ec8f2d0531030e312862912ca133c17c82f304b609544b087d91266030c07846378c4a18a44b2895d0896189c4b385650c56258c04a850512aa141c46180bf0c360bdc17685af0e7e18dc32c88931f8228243d081fb0b0603047ed81cc91271894314896512ba112c31389670aca186c2d7873f0c6e19643158963012a14144aa8507118602fc269895101820d041c740c1807601443d081530181025605f86250c52259431589630c4e259c30d8a0306760d044a880950e6218dc39f8961112625742b2895b889616ba449c6250c52259405f8a0312c20cec1a0862b12c6254404a87310c6e1a4c5b0895b08a61f6401b889309ce061a4b0c25904b6224c01b87d892b702fc501833b06821894315896312a2025439886370e7e19944ee862912ca189c4b3861b099e16bc2b18567084a24cc07480c70fb1025605f86250c56258c30d84d30a960f141df83cd12aa256c3d0838f012a0ed24a8c1f903f6224c01a87a08533133c17c82f3018a03c20dbc0bf0c4a18ac4b1862712ce0c244aa85050682280a098c0f3017e189431489650c56258c31389670c36134c26782f905da02b421281310ac6205c2d78fcf022e1cfc28385050c6e230c4aa8659071e01443d081fb01830f3404940bf836e140c312862912ca18ac4b1862712ce186c26785250a460a6405f84c1098e112c227845312ba25443ec8309083e10842b180c1102e0a6c2f7875301da18d47e0872f0f4207ec2a540bf853218ac31381b70a46140c312862912ca259c30d84cf1fba02b405f85630aca159c4ae8933083e031c066837d0fb2205c0a884a505363f7c31a866d0ea604942f680f30916258423c8fe588f62dba7efc6250c52259412d81510cc6039a05fcfdd015a140c312862912ca18ac4b1862712ce186c26982f905ee02fc40b814f094a0a6c7e785ef05ae096412d87530eb6224c3ec86350c76) (ReplayFast.packedGroup 6 0xc441782ed1f8e0be409a86290c4e03240658582817b0954312862b09a60bdc17c8fc7013e1efc14a82ed006220bc0998135099e28240408a67017a1fb400d899300220e2c1c7834709fa0eb41b0810900ed02f67e386250c5600c441782ed05f202f409a429585da3f1c17c86250c5600c441781350c4e274c31489d10aca159c7e742558c4a18ac26982f705f23f1c04f87bf04aa0bb4018882f026a003c0e1425580a63f1c31586270c4a23c429586d11ead03b629586d11479031e0a780eb036e0492043c1c30a4902161f4842081070bb417b81c30c56189c029852b0da23f0a018c6270c4a18ac4e984a5006218d417980830c3618a44e88753010a140c14a894705da0a6c2f78563046e159406789c0810b020c7e3862b0c4a0bdc17982ed05ca07344788085010e286c0d78a24810f0214312862b1f8e0bb417b8083039a23c40d881b315890216312862b1f8e0bb417b8083039a3f0c4784083800a00c431a866d0c4e189431589d3094a053c7e3862913a2134c17c82f7013e1efc06385630ace251c0438963007a23c40b489a90c4a18ac0188635010a020c4e040878c56189404289c109a60bdc17c8fc7013e1efc377866d0c4e274c25284cf05e602b404380f1084a1fb417e830900a600fc1e380ed06e9031e3158625006218d404289c10ea619b431389d30536129430d85eb0bde140c0638083010d03b636889e702d2006444d40878c4a18ac17c82f3099e02b407887ed016a251c26982f71f8e027c3df89931352021c0b4803d11e1031e2dc86250c56134c17b82f91f8e027c3df862713a60a6c252814f12c6049401f80f311860e3c1848993018e107420b848d170a11e44e540c78c4a18ac26982f705f23f1c04f87bf099e0bcc07889f100361fb2042c6250c56134c17b82f91f8e027c3df87530dfa19b431389d3053612940a7862913a2186c2b2844b0bde140c0428963081a00fc17e838f118502163158625099e0be417980ad016e0212043c6250c56134c17b82f91f8e027c3df862713a60a6c252814f099e0bcc09489e7015a006c042c0f10fd9020e40b86250c56134c17b82f91f8e027c3df80310c6a1bbc336862713a60a6c252814f01060bf41848053007e0f1c0938a2106e203cc79d83491492123c3804083902e189431584d305ee0be47e3809f0f7e00c431a87530cda189c4e9829b094a18a44e8861b099e0d1c2798083007a00fc47888c302d20e3c4a385030529020e0a784cf05f20bcc09480ad01e2108421284370c62037a018c6270c4a18ac4e9829b029e3f1c31489d10c36134c26782f905ee198c39e8083128e00c43f6845304b603a40738017015a02dc04f89c10f7e006400d889b132602140ae816911e200f4043895b0849021e0f982fd0612014c1e384a0810b186c17982ed1fd100c67e386250c5218ac26982f905ee02143df809f006200cc27c40858c4a18a431589d1010e271422287130cf2189c4e984a5029e3f1c30d825505a20964127889b00b2031c06980ed111212cc2658145011202144f342558e7a18943158083128e18a44e88087138a111412a87130d7e19e431389d3053612940a78fc70c360bb417282db1fda3f1407685ab0b1e0164069888909660ad42658985050603cc7f5813f0112279a7f6c6250c56186c39e862913a2111426782f905e60bb407880051fd308dc4adc5630b5d031e17c82f3099e00ac07840878c4a18ac04189470e7a1afc31389d30536053c31489d10c36035406b888900b2093c15c82db010e3f14063895b1381021e312862b0106251c31484cf05f20bcc078808704aa1efc01884f884ab3f1c315862503ee07cc44d8f8511e1021e3158625006600dc3df81f71135020e35f86790cc6189c312862b13a60a6c0a78fc70c52274430d84d305f20bdc12a8fe90fda3fb425e8445138a035406b888900b20ae416d814500ba026c3df80870c5618941698083028a035444440878c4a18ac31489d11fda113c4c98445138a12f43318fe90fda095435f86790c4e274c14d814f1f8e186c06a80d71112016415c82db028a07dc043889b006e279a7f6c6250c5618a44e882550c4e274c2b3873d0c3616ba7f5c7130cf2189c312862b13a612940a78fc70c52274430d84d305f20bdc2c7805901a6222425984cb027e0174042809b0f7d3fa612a814f08a602d407347d982a21f627ccc6290c4a3e627f3c6290c4e10547f0c5590af51b0616d80e90d8219963a086649fbf08b44494fc78c56189431389d30c52274417982ed00160024006822d128e159c4498fc69fbb1b0416d4fdb82a203ac04986650e8219627e7c9c1019a251a380c47b139518ee31d87009f8b189c312862b13a618a44e885650ace270406389469f13076457b4ac98e3619a2514c1f10a9527765818b4f03aa2ba24d6c2470b41258e14d8128852b159c14a493f8c5618a4313857b09b2149232dc6650e821c5231cc6390cb519de31e870c8c931d8433b462d8dc618b432480488fb303ac0db8128853318a4312829881831f6400180c08c6318a431282f305ca09242aa82998876167a060c0530c5618a431382f305ca13cc2788325053228a4318893f0afa15545a980c1102e092436f8ae881832d2c06086d0927f014c315862909e613c41928299145218c45a58f890da318ac3138625127e))) (q (q (ReplayFast.packedGroup 6 0x30c4ee836916122bb40ea8b72810f134c17b82f9013e013c01b86270c560bb4172838b071e13f404e83ad00f2079440b8086813b2384027c0270c4e189431489d505f2134c26782f705e60bb4003800d0026004409a809f046e03c441887c112921fbc05a8a8b13e215a400d89c3061a265201bc03704aa00dc313862505f2134c17b804f0f8207e404e404f89f20fdc027830914aa29740138a670c7a189c31280030012031406589eb14261fbc418801b003200f424ec49d060913e6013830914ce013c31386250c52275417982ed138615a4117894888e3070c1c5852a8613013c01b86270c4a18a417c84d305ee3f6419d8335013a1f0412c830908e2035406989670b4a280c50680810012291a238c0371fb20cec17c86250c4e134c17b809d0f820b94445805f1262078c313862511163f6401b84d305ee0be419d809d0f8201844de831d01c2017c498841d82f229b2184c04f05e600dc7ec8335083a009c17684cf083e08bc184441d8c4e189431489d50fde114c12d804f006e3f6419d833504b202b426982f705f202743e0815306260b941f184371f72039c4e380dd0cc205243b087050852129c4e7848307650c2631286271292013c01b8fd906760cd412c84d305ee0be404e87c1004e18a44ea89c30ad2282404080091485096601386270c4a0be426782f305da08dc078863d084a25243f78a8b0172270a027c00f009d095619a8fd883f30cec7ec404f806e189c31286290c560be426982f7009e1f0404e833b09e1013e002800b009d061e2ae8f30809f189431382f905e6133c07887ef02ba009c1768135030e20c405b80b513862524212804f007a23cc0b48a6c809f0bf431386250c52275401882f305ca279c0278019132a22741848f8701d900de17b82e50c4a189c26982f9006e02743e083b503ce11c20c3ca1713e20204526404f88a60f340fd81530036024c198865f0d921b8201bc6270c4a18a44ea8fd904aa3f640fc8341009e189431385830f82054c00b81870e361974048809304b21ccc39a87430cd218a44ea861b12ca227401b819b0fde114c07585af015a18f212cc03b0062189c312861b09a615242a5863f0a0610745a141878c4a189c2c187c11fb207e400b862913aa1a5427c81730332227412c81868b0700a47ec44c3816e127c3ec404f802e009c31386250c52275401882f909a6133c17b84c709860f341e287c1135e026c01a803300a2013c01d889d0fde23cc4188259052e1f6405b858283f300c4313862503f207ec44e80350f8118fe313862509a60e741da89bc89f3134c17b82e509f118f601386270c4a18a44ea84cf05e60bb411b8425129215a44e14583815a10944e144f9876a07a4238c6270c4a26f401889310a6e189c31289bd1262018c53241058e6e03a638d865c818707ec1e6808e805b0544074402788e2005c08285630c4e189431489d5006218ac30d82f905da001c0008893026a20c40a7802d132a13e41e4844f0056009c3f787c104b607ec2d7873f0e82196439880931fc600f428180c311e500b6313862505da041417c8001026a20c40a78005002e158c31489d50062186c17b802d00521fbc3e0825b08a607ec1e685af0e7e1d0432c873101263f8c01e8503039a23ca238c10509a6133c17982ed1fb211c444983470106002c11644719fb202561868094883b0db41c789ae84ab096412d889d006e1fba082c0090106004400188e081830024041c10501060304008825481070414041862b0c4e189426982f905ee0bb409a847100a614ac07680bd0136027c0a38625017a001c012841d08ef10dc06e447188e20952076c62b0c4e03b402944718c52189c17982ed061e004c1168582883b1b445be8a850c4a133c2108b4b07fe209402188e884ab134c1c5838f09fa1072082c2f705da070c007810482df1d6c099c71b0ce504262aa84da820b05bc00988928107020c17682e505050326064882d103e04143ff40c984aa218407c898081070bb417c81330c52189c26982f7021211dc247848d09421564041857d000a05bc238809f019111de08482ed05f204cc31486270c4a134c17b85570bb613fc27d857b09160e340e483e901920c84014809e88e3134c1ab841d1fce0e3a041c2ed05ee070c01886270c4a262c467850701063f0c1ab841c8213042431386250aae1772084c2ed05f204cc31284d305ee0b9431e84a1130211c404d8fad0f5a218407c8a5100be079c08444718c4a12844c082ed05f204cc31e8471158611dc55384750c6a2aba23bc6290c4e134c1d6835b06c2136427e831f0af60c241c7447180ba1894313898b053612944c08563062600c430d86350cc62e242f5847708e21d445bc863f075a1bdc4bb83bf0745198e314862709a611ec23c8b6f14760eb41ad811706c22a0c26c84fd1fae15f42bd8961071d18d62ac8f208943128431a827904f62c0231ec6270c4a20c4416881f0b7e128431acb1904ea2d022d5c105158512ce31e868089432a6c5618277153d107631586270a490326315862700a614ac36880c8852b3ddc2a5425581fe03dc44241098c4a204c31386251262249c7ea89088193189417b82ed147a072405ec0bd0eee010c3ca40bd807e0104407403185da3f1c17c86250c5600c4417813500060a547e380c9017a290a064c6250c56) (ReplayFast.packedGroup 6 0xd3c0b1850f07f20fec1de891508de1c6a523c0471487193c3694a2986460c841c8832512b1279e27289e6944318cc0d14a1384b61af2501c333063d177e19a831e8bbb177c26c85dc93e306140b149eb83b2068a4eac4e313a9279e26e89dd815638224eac4dd1c41274e0528c0a8df31be438a49d1866a0c824e7c4590b6d271e10f8166938b02ac73e49c3814a34324e0c239030605fa4dec15902aa03724ddc14700e909fe13f828105f526de2e384da936b0abc09a49b38102011a4d8c0ab1b8526be0528cdc935302ac6dd499f86ce0ffc18349958306058a4c9c303131f1b3c3698f23131b1a2c3a44985828e1cfc03b81df013d25de326869e92e706040bf81cf0306259a4b8c32507220c7a4b3c1a312c73d640b149618d121a7c3a4495f8ec20d424adc36712b33d041a64957835e0d9c4a4c761069923a636787170a211d8637186ed1e961d56319874982c61d060d187398306073c0be473582560442390c36b06991c762a3871b82621c5227cc14d09f11c3e0a78fae8d93053c7c7403782a200da331c5b911d10be600782f889871134261449b889a198a184c15106110dd624d83748c7f187c31f46bb8c4628a22d7c6210b5d16b631085ac8b5318842d44127829e049a092c14f024904860a781208247053c0914129829e04a2306c61d0c19183e30e860e811b054c046409382a6024a047c153011d151631185448a97188c2a540eb82a203aa073c15101cd17ae30f85ea8bdf187c2f745ed8c3e17b22a3c6230a8d19d636486748cff1c6c33f464f8d76193a323c6bb0c8d1936387864c8c8b1c3c32246f98e6a1be2378c7350de11aa639a86a88dff1d0437f46dd8e821b7235ac7410d691c263aa87088e0f1d8438347178e721c82325c7390c95190e3a4864289971c7426547158e2e132a389c71509951c4638984ca8d8b1c4426542db8d8a0b6a361c6c305b504fe0a6813e828305340a04143829a050a048c153012105160a6814490f313fc43c465b8c4e196a4a3c29f1f41030e0a980c28b0712642c1492b8c463f8a491c45d1f3d08161328204924309947c0491f8d7e3d9a04fc15b013d02660ad8098812f056c04b409b82b6026a2a9c62b0aa524563118f1681e3056407848ff8ab23d1a363c4fd1ea1180631386008c33189430c45b78c5216da0a4c1550291185e31286168c2b189430a46138c4a184a2ffc6270bfd17f631385fc8bf7189c2fd45f98c4e17e2349c7410d251af616d84cb1f2a1b1a35cc0ab1b4509f616d827d0d721af247ec2db0d921b1a479c14700ed23c61b3830291d30bb4172848f050e1a52470c95111c1016602c86bf0b1d23462738af69187227457b47bf82f213ca3a6c6290c4a267a375c4df15ed016602c86290c4a1efa2e2c3510b8a1d3437547019e720d42043c6270c4a021a34ac6950e0a1c02452c0310c56189c45247018c4e189438048a592e616f44dc489d966e08ec5cc489b828e044a43cc6270c4a121c2ad85d890930ff418246538e1e194a2c8cf291621016631486250b2226ec02c45918b1216444ac48318aca247a3a5c6270c4a12042ec47278e4e1d2a417c0c501b920b60558b3c8f7f1efc4d9481f81562b9a409c81f10262da20edc82d03a6076c588482d9f122b9217cc2f9099e0bcc00280f101b920960d781a4903f0e6c1ce8b5890270e5c5b9480f8056037a23cc4791fca2aba23cc47908ea2a9a398c7310e0a189c02c87310b7a257a3a3c62b0c4e00c44e485bd12f51a0e3a3868302c51fbe30285c48fdb02ac5c147bf92ae162c4d847af81562cda3d0c14701c11dde35f862b0c4a25cc29a89768d431a842e286bb0e9d1d4e58a82f705ca0bcc1768ae30f423df232fc9050b7a24a22c7c6290c4a197c2c7858b0b1223f22c7c6250c52197c02c858f12451cfe0a3807c8e672bc411d8b2c8e63189c02c894b0b762532382c5c10b7e009a380c695136e16f44da46fd97160e545b046f786c60d3a34ac6270c4a25c44bb85bb12e91a06313805312de16ec4b54677914a14cc45145ab85ee017417281e706920bb4144848f0b5619dc480897103b21a5233bc349091e0be402e8fad07361a5442d8065120516ae1a4848f05f201747d686270c4a1a040ec839b0cee246c48c89150b7a16aa377ca4106d62e2a368cf6b03491afe29e853700611a5655d847b17351a0655d827b173519de315862510f221d429a88488ce726944d1850711b119b64c788d10a0e2632334c8630f5d198e0a780b704ae03aa330c57109b5197e47f8f45124119761eb84d68a93188c2a4465b8af217f232cc62704ce15d42db413582ae04d231fc29b0bd918f622b83d109ad0dd617f83c306e9160e0a7829101fe049227cc14108fa19dc3404309888e039a12cc2590f3207c43df425983f607bc49541f982a600fc251812881db053c14b803d0251027610f82251a09013e2ac841907e500de12d84530996196c0734027804e013c000800b00120962013c04f004e189c31282f705da00dc0028003038618f44798adb148606b458940878ab6176a01bc6270c4a0be426982f705da027c3e08087013a00dc0e4409d8c4a189c4d788f3008203b201bc6250c4e021c4d784d305ee0be404f87c102a6013c01b805d006218ac30d82ed05ca140c2958fe30386148c39b881709fa1c6c0f2865d1262)) (q (ReplayFast.packedGroup 6 0x18145c44a5985ee0bcc17682e514b2295c5714abb9632181458a4a378a6624123f6c2fd0c56189c26c85250a46134c3f6805707151fb6313862b09b2148c1c0852505ee0bb43f681c292bb0bcc1768fde8fdb189c31584d90a4a05ac53646c7962a181440b8752837f1a0c313862b09b2148c29281bf16e61b1c5a7895d02e62cdc17982e50fda09240558b83014e2aec21b84830146037c1f780c5150d257657b895d02f91fb60c387ec92bb2cdc4ae8b930ab21fb24aec18306c602ac5c18fb9086e0d4c1f783f702d62b6410f895c913b2bdc11c86290c4a227421d85a48e5b1cb43af8610837f134c1a481bf07661a0c59b8fb90fd906fe1a481bf0c56189c26c85250a4628dc02b8683069218ac31384d90a46134c4e8838a946f1a0c315862911a30c7427841bf8d0618ac31384d90a4a148c18f8323037e06040be8823006a3f02411c0d900f506fe341831f0c56189c26c85250a46134c17b82f314da095419d838b037e0672341ca3716d223447c48a370c5218ac27984f109a60ebc341881314ca3e3c41180788d0728dc40b8ad911c23e245b986290c5613cc0c182f705da1a0c00681c28d072c4431586270a560d8c1c3834d14821b8c0d68682946f3e2426983af05ee0bb47c88f95102e070c33b84df160e2b340d68a369f2b137c2708aea94c30e6c1ca8a6094af07640ea8a569f2313847c784df15d53e3e00688e08cef18ac3128676915304c43b244718c56189c26982f705da11c233bc8e70cee22a2473c6bf0c561894471853511cd3e2636384fd0c5618a431384d3099e0bdc17684f10a4a148c27983470702066c0e14f8789fa0d727c0c0530b760d3a16bc1530e2a1c4c31c866501220b5c0754f7780e62d327b9c2ab0391305e1018552969b0b2c0a44a4d8abe293257ac201013d28fe373834c8c9f193c376499f89ba1c2e38583290026002c4cf84e309ca2d347448367158628fc0d88af4947f28fc5208914969b2d3c5a689151d691c2e27283290026003c005899f09c61c2c0518d268e17029c2af83e30b723dcc1b38ac3182e06c438581a30d9e073c183898f07ee29346af4c178146305a7b9c0a31a312bd60d181cf131e2bd2385c7170dce3c8c0d8836b069a1c2c1a74f6f95860692385c4a903461444287849703e20efc23e854902621c2a57acaf515ee2452578c48513a52abe1b38af093bb1214572499f865227744cf8f6f09c63b840098aaf1d813dbe0d8800b18d93d9e69180a31d093d5e0d881a2955f0d9c56181a2947728ec51c82fa95572abc55582fa938b3dbc2a4499f93ba138c194800b001e27140d8899e938b029460b499f8652003c00981a30d3e1a8c4cf89c506ce2b0a7a8c5570af217827a3c43d01b93d160558f41814a341279dc0a51a05081e10385529e73028c68b4f3181b6116c21e45af9f2616ba794cf7308f93c860508d369e2f029c624499f9d6a267c6934ce987a60c7a5acc6e31e663c9a4eec1cf0652263c27289dd1c5d2d0e0558ad7814a33a2510c1b1008d263e0c7817c931b06c44d9463b94421bb2194c4dd0c760ca42718dd515ae2b6448ac4371f720c841e88f21064110ae2af83f10856135a31dc3290c76138c0d7855f122a263475a83670ec20d3c23483f307ee263c183498d89c6263420b8d2701463a224c6cb6916ca1d842af8b59168524567108f1707ee263448a8b4f169a0cdc790c33909ad26360d78367060e2b0c4c686d29e2f06bc3b0855f07e20fcc2158469069e0d441b38391169a2d3c18f833709ad388621b89d09c2f178c2ec82a30c012d9e0bc897292af098c2db4949866e0c7a194c63b065237940d789491d820d9c2718ee11586255c0d18391039e0c7c0be8325030618da4a4c4e31dc206bc19a831f072225241b5800d00222d8e62480a3182518be317868696b30fc422b833d09ad2d0e1f9831108d21bda5a0cdbb0146337a578c34f15cf11a4573463b89ca18ea573c3f307ee0c1a27cc4ad09f12b9621b89d28c7718ec6d54a4d890a0fca48ac437064118ee1948a4d09ca16e40d783670c761a2434386a31e7a3c8c38b8303060e0d341a781a50346143c1de84a9092607c42a4872d0e0e041c23e463b835e0d9c0b3816315ca1a7c34b86a31e7a1c7c1818307069e144428784490166124c2b58915081618ec39b4ae5835e06940b382111c112b0e34f89718d463cf418189710699275627289d4949b13944ea8a4d065210dc2728e2e9537178430082dd0c3129364e884e51c2d279e20a83f093a7157c1fa49b1815635424c9c197047e05fa235c12f02150fee0048a9b047e03c406e814707650f061e98552865313744d884dd13ce06bc4e984e313261d840548eb516ce2d8c6c38367014a255c52683fb069e349c13781a308d211bc2358735039e31840be81830332058c5f386890c9a1a8c02480470606160c1e083291f212a7e0c9817c9327279c4e981af153e1d841a68391063e0c944c989c4953f0d9c1b589d3153d2a9e7d2810c953f02ac0528d030012310a54dc17f01be065c0784a5d8ca61a7a4e9c9e713a606bc2718a5d14cf02ac7444a5d866a0c7c1c8894893a70dac00680110156274a52ac0a914a302ac6b643fb86ce1a7c34b86a31e7a3d2c38f830706060fec1a64a4d86ce06bc0d28f3f0d3e1a5c3518f3d1e961c7c183830307f7) (ReplayFast.packedGroup 6 0x2c3c3158627099e2c3421083ff11aa26664ce850713311a063138053134a16f434046738c56189c3394b01836218ea51ec2f705e60bb41728a3d06d628bc1b38a3d80962d2c1b48a3c95fb05e406d4adf869a3cf43444ac580962b543148627121a28f40b183690d12237c46e86a30aca0c1a51bc04b146e2e3255dcf930e250e56567839515992a2e3518304935b18a431289ac95072e3c0d78adc8e5b1cb42a44a37835e2c4a418c0270c56189c4188918943b1c5c287498580621414013496589ba2e1a4b1c4dd171d253e3298688927f120c1af492f835e18da480c5bb10c11dde3bb8900925b137c5b049298a12141c4b749279732061c5c149258a16068a490c1db14c90a662ad8298923b012c17b82f305da0b945c88adf035e2c6248dc0d900e924367e1890d158a06c450e490d835e06cc512473b8e761d7c306490596f20d9c5aa48fb824e1d2e3a5866a90f318145c9474b8c92050237bc4b30995198e13b81a6870f3d7c1a6404b809606fe1928fd88097012c315862705ee0bb417281bf0cc6149429183870386205c0f246638c52189426c862b037e13cc02582f704aa0b940f281790b42198c3a5868389c613745b446638c5218ac0df804b05ee095417281e50dee1a0c26983af03ce13c41a084d3001a261433146f78c52189426c862b037e13cc02582f704aa0b940f281790b4213ec5b684e31745163e0d68fb6837f06fc1b186290c5613cc025887902f2205c31386250dee2c0c56589730352149426c85a10b1d1bde314862b09e6012c43c8179102e060c34186270c4a24140d4852509b213ec2d083030d9e3c8c373890d1e361bdc47d490d974613745cd49058096073c4828f630345241631b8ac4837f18a431584f3009621e40bc88170306189c312852b0a4606a426c85a1037e23ee58a84dd162106fe02581cf03461a5c7a58163037d163e2c78b5291f32a0c5a88a371692100453d48f787d2122244ecb0d01562c0231dc63b069921e67b2804a905b2aec58846f78096073c31586270346069c0d487050dee14aa3a5c6831e9e2dda043c2ed05ca021c43c82828e3b157c3a541bf837e2b62350c94f06051a0e27e862b0c4e149402582f705ca079427e86270c56148c1c082f705da3e222d5c6a1034d163e26e8b4e837f137456e404b809613f40df43e787fa0f9a12cc52d122d012e02584fb037f06fc26d404b84b2012c0df868309ba0a645d1447389c2205c57e4259809606fc7bf8b9a8107258c0d2404b924a020c5b98b11169e012c1c8825908e62b644b2858f035216ac0048a868b1f058c344858f0d0d16ae31586270a560d8c1a686e31e660c1c1fb8407127e2e4a239c00b04b3134c0258391124a020c5a78b1116e618ac3138a4107160da429581a908e63cfa025c5b901062c445b9804b14ca16ac341825906461c740c085b90d970bb417280d91f7d012e341825906460604492804b10450966041825903b629942dc86cb0e7e123a365c0830b721a0c17982ed05ca0a1444e88f704921cc212cc08316e61a0c12c83910d9611d47dc8b828d971a0c12c86cb072218942dc89270e3b3ee4244425981062dcc588825906a21bb431981a708e709dc59b42598d061894365891b0c5224bc018808316e62c444ef8925037e140c315861b08d21c14239847508da069c5c1869f07ea3cf418e804b069a243412c83c5089e1c72365c08316222dcc0df86830a060a6447c86cb173218a4313882c91f32e6431486270b7620b62c3892c8d9716f436581a706c63daa32fc62b0c4e197a238c6270e8e14d441689028097134c17b804b08e2001404f404b8c56189c02546a58052027a1fdcfcd0e21012e025804d0a55020e2dc8925037e1a0c17982ed0d4a23e455d875301060604589881708e208bc1fd48f985ca0bb417982f70d4a3df4341818701562c32416c53510591a962dc82ed05ca0a1426e88f70d4a2cf413b87ed0c5614b448246bf9e5e1a7a352c62511ee2cf413b87ed121111e6117821f12710fee2dc84d3099e0bcc172824902fa11e47dc843706420fd401783fb091d11e601385b905da0b9414286290c4a134c267841f09121a9435f86950766226c25084791301020e3418083001603044ae48f7837e0a6434148318a6624a22c7cf3d1e460d4438281a4837f06fc2c787ed8a7614c401846df81562ce22c7c68304aa163a352c6a511ee2472352c5651061163e34187ed037e163c35286df16a520c62b588f88d4b061c35246df8c0a2d542af86a48b1f1a0c2c7817d0fda18ac31384d90a4a148c3148625004e24bc36f8b5100ae020a36fc5630ace248447d458f8fda1a0c3148625099e163c013892f0dbe061c2aa8831124b095434146df8fda1a0c545858f0fda1a0c12a86de90632d4420f88308dbf2ba417982e504921b7c58e458f8b1e156c49281be9f2b13745ce492589c2137457d459b89c22bea2c7c7ed0d060bcc172858f0c62166c124818706422494352c6a516392496313862b09b20c2c291482d8b7a24922c7c7ed0d06163c21d8437105a09545aa458f8d061fb431486250b1e1694545c25516a520b60df8b890c0a20b2541ca37170a0ffc5454a3787fa101c5414901946e24027c8c43b064528de3158625146e24227c7c43b0641166e2cd84370ac13e2640b81c291ef159c47b4b89970e)))) (q (q (ReplayFast.packedGroup 6 0xd962c38b14868312e415f8fa6861b14cc29a863a860302c4267832107e20c342124299904221bc07b896a84b31214086423b8fe220fc07f883a840b02540ee80b1124e1c2c58841eb80c2017c31d41e985e60bb4116419b824e061e06186390ce1053614c80b0820b012c058814d020a13745c781871f79053605882550c5618a4278833b05ee0bcc2798095033606740a6800b147905360cd810509a6012c05882550712014c30285b9029a07ac24481870b3505360cd810509a6012c05882550712014c30486070c5618a427880950c4e186c17b82e508da11ec2dd89a7135614d42a185331222265c0f48073063a017443889a1029a050c22286f683d7014c31582f705ca268c29a81e5121d066e08284d3009602c412a838900a6181431585b9012a205c0cd8add1596061c1b3848915a611d429689a280a72614029419b902e134c02580b104aa0e24315862909e20c9427981830b720bdc176819b038a07ac24481871e5a2d4c4978b1483d718ac31381eb11b223b428288ea83370414269804b016209541c4862b012a189c23a823b030e066c102423b820a134c02580b104aa0e2431586271e5a081602985bb0a5a269a0f5c1a90c56189c78e8672820b02540ee823b06ce04140f584d3009602c412a83890b72189c17b82ed038a081446f8301035e08940c3848904b22b4a180c23b040a02540ee8367020a134c02580b104aa0e242dc8627162a061c2448259161908ee08282f7016207ac0ee82550b72025402582ed05ca2d4c565818709122d2458e8285038a2c0c23a8277035e2322082c0b104aa2d3c31480b103ba134c025825507120254313836700a60414102c1eb0c5218ac17b84f1016202540ee83670bce0814269804b04aa0e2402985bb064a16e431382ed038a19cc24485590af60fdc47b830106461b3c1c88a3e840b18ac31484f1064a13cc0c18adb146e18da0f5c1dd102e07ac102823b0682179c2728af88683134c02580b104aa0e2404a836700a618a43138104847702c412a84e515d108160f5881703ba134c02580b104aa0e24315862909e20cec27985b9012a189c267823b16a62d440c385e70912107c5a48475134a27244e689bf0a1215a44768205128908ee04a80b104aa18ac31484f109e6060c19284d300960e240ee81eb06ce08ec269804b016209541c4862b0c5213c419d85b9012a189c5068a09030e179c2448a0104b311d44d2423b86ce23c436686cf0c861b9c01180211f0218ac3148627134e26ac12d8453079a07ec2d6854902621d0a0f5c1dd0162205c318862b0c5213c419d82f30b72189c26781eb0ab223fc2bd80f10c6a23dc06f41eb8162205c3188f9909a6012c12a83890b720254313848903d611d40cd8b8700a61ccc2dd895283d702c440b86311f32134c0258255071202540f586810e620d9c7968ae904762c720f5c5b9163107760258fbd009602c412a8b4b0c5618a4278832509e6060c3138187171e1394579881715aa077410a81650d121a8c18283f71fc20bcc176822e83bb0bb417b804b0162061c5c784e515e6205c0e2809504aa18ac3148b4b09a60e24279818303c62e3456280b104aa078c0258187171e1394579881703b9078e47f889283bb012c56a80b104aa18ac31484f116960c942798183171a07740b286890d460c142038009150907760258b8d15aa087c598419b80962df41b38b48820b161c4d540b18162066c17682f7009607140ee8173012a18ac31484d305e601740f584f309e2078c0ce801706820e240008a3d121a22843c6805311b607c429a83cd0a92041404841eb83ba05cc7b241e38c5618a417b82f309e613c401a819c8163077404a84d3076207ac489817305ee0b940f1804b0c56189c05884e7122e24645b0850704b107ae04a8a61102629920cdc62b0c52134c26784f309e2066c009834683bb134c1d781dd0dd62baa0eec2ed05ee012c40b81c50c5618a42798095124207ac37e81dd072a06bc5b3867683bb07ac409804b012a1bf4315862909e20c944a8881711c2248417682f7038a13cc0c184d316d2281c56c8a65072606bc0b189730d0a1a1c0bc86431e4600840d181a500fe00340f782b303ba208c1c686ef0d52235c02988dd0eca162430841eb8c5618a440b8921012a0bb417b804b038a13cc0c1862703d62e2c56c81af11c623940b1850515bd07ae04a8921009624b447082fd102e18a431584f3030607ac34384df159a06bc0b141eb85da0bdc02581c50c4e189479186e7069a0d441b5836508d207ac13787050bba247447381a283d7069c0d281eb123e06bc3534921960e137c588491389ce2c1a12cc63b0a0a245a112c04b150502c652b8920812b18a4315825909e6060c576895113fa205c56784f1064a012c5b88b09035e058c342864300460bb417b81c511c20bcc1868011012a29fc11b8b75044a02c445a425996e62bb40258b710c4e133c17982ed102e09545678b4504b213745bb81870ab615545b7841f16522de45ba822f0bce087c1fe894284b3134c0258255071218ac31484f109e62dcc5768b710c4a13743f68b770b42167c0bc831d122614e412c4f1b835e25ca576caed09c22dca5d1c43b049120ae4bf80f710552c6617682e5050929d623d827b1ec1241602589051721235658182f305da0bdc1728a750096) (q (ReplayFast.packedGroup 6 0x12c0f18b8a819b00bc01380310096189417b82ed05ca03345c68b130a0e233c0e2881703ca2be40ea8908819b00bc01380c10162012c2f38fba805f012c01781d1166100be06080510356155405880cd005e179c36f40cd8a5a076a017c16b005e02540f481db05da0b9414280b10c56189c17b81bf03ce137c29c80cd137209dc1d68b0682d71fb40ed402f8c5202540f484a101621c140ed82ed05ca0a1431582f705e613cc278821703ca07742388353005e067417c8a5902d6229a17cc14705f1085e3a681aa83d302c40ed86090c0e0bb417281ab050a18ac31382f7130614d4299890712ea07940f3817300ba01cc42f82470c4e18a44c38585129a093c11e81450cfe1ada0edcb3703a302ac06041ab8182076c05840c180a202c402581e9018215642ae81d103562e2c3028b8e83a321e45ce41ab83d20144060855d105a02c40e882770bce06aa0e8c1d1166d06ae17682e500a20304142855d03d218ac31382f705e6260c0d5881703ca0924483894d0a6a230a0d5c2ed05ca0144060828503d2157441680b10096189c17b81c5119a06bc112860515b103060f480b10096014417682e5161a2df45c181ab0aaa2e141428b2d04ee03020f4c0510162012c01381e90aaa15745c285e716f907a60f4820592ca2e0a0f4c02700a202c402586290c4a0bcc17682e50ab20a140f48b0f16622e343f58277102e26241178567127107a60288559004e02c42f38fc883c7179c5c941db81561ebc0e8c605167906ae5c48b82834320ac441405981f22072028c059009601445c58b0f01620bdc17682e516620a1413b877703ca012c02886290c4a10742d0896280b3012c0288b8b1662025426d835900b1014e029890680b3014402580a7156618a431284dd171e167c36585a080a724242dd890280a3136c058805305da0b941428059009618ac17b8b37162209dc02885e7172606ac0d088ca8357014c04a80b100a2179c5c98b11166e09dc17682e5050a016431285050356233c46385bb06ae23220d5c05300960bdc17681a1838a3f4c0518a8680a3014c04a8b1101622cdc13b82ed05ca0a1402c804b0c56189c17b8983119a07140e4805112fe0d644ba83bf0341014631380b104ee2334315898300a225bc1e281a18c4e18ac4c1802713be18a4279881702d23d9457b857d126e241c0e88b93042e086c15e8f7880a3009c25584690c4e233431489870c56260c04a80b106c60d5402886950f560efc0fd85110e4a18cc0d08587057a1cb202cc0950c56189c26d8591166e2c4413b81ab00b2260c494835506ae1a544bf84a9102e189c3158983077e02541a48f65120e076c4e283a480b3025431585070a1600c44b685bb06ae1d1a029c4db01620164234809505da0b940f185bb0062014c1aa82850a5e1a520f1c0b100b21c140f1862b0c4e0bb417282851305078e296802683bb247c4184059816218ac314862505ee0bcc17682e5050a01642f3802703ba20b42d084e10fda14b457187bf0cbd077605880590bce009c30282ed05ca0a143148625018209dc59e859f019b18ac31484df0a5a14e459288d1114903062f380270c56189c296898280b30bb41728285016218a431280c10b3e3e540668059167a09dc0ee80ab171223fc0518a8e83bb0254312805313020d5c26d40598c4a18a42cf809505ee0bcc17286050062009c029850703ba09240f2805906aa136a0eec0950096189417b82ed09b60d5c47788170389033605880950096189417b82ed105a00c401380530a0e1b1c26d81c506ae23ba060c2ed016218ac314862705e603347ca857b0afa0fdc10a814d105a014c3a986c709e2254411680c112450536315862909be138426e8b6b15f613cc2788255102e060c1928b5315ba08940b040cd819a2ce405584391709033631486250b420bb417282850c4e0bdc2bd857d135a079436d889d01b20534066848d0942240a066c4cf05da042c0668135001a10820dfc65f0061053636d81d5103e3c62082c955060902c6315862909e618ac314810516da13c419d8b9b08e60bdc1798183033a04145b6804b172218ac31484f104aa205c1928b5515c224740b186370d120db43518a49060a02c45cf800912b9041626f8b9a816309545aa840700122a4a04ac0b1012a04140a68255120905360a68105012a02c4315862905ee0bcc27984f1067606742398b9a829b06fc04a8105029a2d5440b891d012a0414315862909e6205c0c1863715c1053612a80b0812b0254005800906ca25740f480b1029a0254004855f060102561b280b103d205342af8095001e29b40b681e306010256025890d03d2053417b82ed0096072404a8365147a077431588db07c6014c296820486cb02c40f4814d0abe00447f38301886e0c020f4c04b09a60e340068388829b053400684cf0012108400581dd012a18ac31381e9112623e41b2836714f62d4458e8221128214144a143658c52189c4ce899b1f9624f20a6c04b0c5618a417b82ed029a07340b584f2829b11b40ee8509029a06c4025890d0026003c46a414d83ba18a446e8053029a0d940ee8053012a18ac1ca899f1731142623681dd00a602543158a250a120e54520450985ca0bdc17982ed1476012c3158627099e2434009800f145e285c21083ff133111b6058809504aa28f21cac30d11b5) (ReplayFast.packedGroup 6 0x5b400c80cf05e2055c175815f13f105b606782f102aa055c17a81590aca20040ce8afd02ae05543fa80cf05e2056c17580751022017c52d815f845a087440a40cf85e2056c0aa815705ea05644fa801901b6033c3fa8801033a05e403a815f1021033e0ac815513ea036c00c82f102b60bd405a80cf111e21440ce817900ea23d40afc05f14a5033e17882eb045902e628482f102b605540ab82eb05ea0b8c515859b01721dec3fa861b1066033c05a856510a205b450d40cf82b6055405c877b02ae1fd4124854310aa166c30d883302f2211c03a8a1100c614245158a1505161b5c17182f505e20bac0aa815902bd02e6067859b02b6055c05c80af0ee902e6067859b0a1228ac17882eb05ea0b8c2b4861b0a16287c124852f0a7208e44f18177000a1a3405c8a1a8a17166c30d80cf0a1228ac178815b05d60bd417181590b22278c00280391436159428581790a5d164606786250b35033e31382f102aa0bac17a82e302b2285400189e30a72164406785db02bf03745138427063628cc21b80ab1475033e50a800313c614e42a1800f0b36056c0af879d019e1ec424f844d144e0b8c17a82f105d6286c10986ad0d56190c7a5802102ce095c14b82fb82d604a20afc00313c61424515800f02ae056410a80d107ee057c17d830482bf0b8c17a82f105d6286c0ad815f03861e2a313c59b0a1228ac0ad815702b21b5436c8f330d62189c30d87750a8616440578a15060a0fdc06882150426289a313c6d70daa166c2848a2b05e20bac17a82e30516285405c8a1b000a278c312c0af0a7102e67998f4b060a02e40b2428b85e20bac17a82e3001e0a2c50d461b82b605640c180190072278a2cdc15702b21f0c12485430fae091c2cd45db82b605541c8806100ee28422cdc15902aa289c52280dd015628e421b84e3146516460aa815704de03dc0858a188adf0afc3f44565816e02d4082428b82ae056434286cd0add09262848a2b05e2056c0aa82eb05ea0b8c0ac8a1f051600e44f18249142a003c50d81850f0a20cc2b485910aca05da2c8c15702b21a4434686a31e9615be182816507ee0854068456982b605542b442498b22166c145815b02b200e44f18509015a150c2b78a2b05e2055417180dd010a1f8c1ff8a39040a0922042c4d10109166e0ac81550f8e055c08687e501f228622c8c28b02b6056401c89e3143e142405685430ade13440aa80b701ba164400c889909ce108421b8a328b231344178815b05c61ec42108587887209222b7c15b02b222443eb80190f3d150e0aa81590ac90a2e50f815502b2150c50a828b0acb08e406d428b8306056c0aa815905161dbc3e385650ad3073c02f8075142115962848a2b05e20bac17a82e30aca278c0028a1b02ee1a4434686a31e960c1405d81648acb008c32081768517060c2848a2b09a20bc40aa82eb05ea0b8c0ac80b7016a041450d816d12760a2c06e843709ce28ca2a1c2f105ea003c001819c8a73005c2848a2b05e2056c0ab82f502b21dd43e180191002142c0e7852f047205e40ce8a1f001e05b40bb8a15102a1a4405c8a8a8a5f05640aa80da8a17055c0aa87f502b6142c3ba450985e2056c0aa815705ea05640098007001a278c28487750fea1f0c00c880101b606740bc850b80ea142c4084509801a004450a80af0a11142e02f8a108a1300340088013142a0b8c17a82f105d6286c0ac822d144e08743ea43bf87aa0efa26bc26504ba05fa269c1350215099e19d831e839713cc133856f0461071e0e382e903950aee0fd83cd0a91051602f82bb0289133e22e8455064112860de81b9009511ce37d830488e30eb41ae446d84860602215c42b07360e74741442b9d2a0e5c744441d82da05f21fdc18f04c605fa1dfc20100e2026a1d2c5d30c290e562ee85e30aae18021b2c31f05da0c8a1aac3fb0bd50bee17d80208603063c0bf42fb8c8e1b4a17cc327060509a613480da85ef12044e942f3833205f2176c45701290b961cd8350851b063c27b428b801e108213fc2850215095622a8050846b12041af423386ce0d32112c4ff06bd085e2cc8956840b10e42ae83f083d312947e68f7b1f1a17b4093827b0369078e164859d0c2907761be8f8683b7119c13680f083a3074401f80430f15074640380410ee906fe106809e836f145c2a941ab9f4618020cbc0f1000e1092090c2d1059e04840b5c1b701cd05860d88a2112ee068a0a6c197048205fa013c027122903360138aa68183009c21540b1804e09fa04ac0270cb9021e013863c80a3009c26b404b804e0bea018c28b05ba0a32017c23505ce08ca013c04b004e13740288b8a804f025401384ff010e3c7c01785570062012c314862705ee0bcc1768b99173a2cf457d8817038a08bc1128add043e053445e8565117d01463158629012a009c27f808709e20c9427981831e3e02c40178557006213743418b3717262bdc12a8817169e2b641fe81af00a102c604a802709fe1c74043820480a3087c0b04031812a009c27f871d113900be04a802709fe189c31282ed05ca17642ed84870505009e06087af05da0b9402880cd050a15540178027006202c4025862505ee138426e8b15171e2cf457d850704ee205c0e288ce819b0bb41728285016200bc013816b019a3f44058802f004e05ac066804b0bce2c3c13b8b3082d7))) (q (q (ReplayFast.packedGroup 6 0x1af426581391266030c08b803680b3073407d81590fb6055c40d815b0f4e055442d805909a20bc40a582eb0c4a062412b824d04a622544a5893509d6165c4bd80c9079a12e415c86010b6e13bc415858512d212942288340857305643ed81571036055442d814b0ac615dc2ba89791056127c2268354839b03ec0aa885b00b2055c175861d0c3e2784064882b0b9206aa0c4c0fb0572189431881590fb6055c40d815b0f4e055442d805902960bac17a82db1f3a3f740748ac907963f3434989690c7a225400c849b12f217ac300882b09d2129431f818912f605741e685070126232401d81cc8c7b03ec15c86250c6218f215cc15510b6055c15f82b90192165c4a5462582ae03ec40d815510b60bac149829b126a1894415463d82b21f6c0ab881b02b61e9c0a582db079613bc4b443cb959203a422883ca8bd7158c2b9882b094a17aa318c15b0f4e07dc0fd889509d625ea315c15504ae13bc41a461b89a20bc40aa87690eba18342c285b70ac615cc30d462985c616562ca86188c4f05540ab82b1056e215c2cb80c88bc7095c0fb801905b6048407485e28c4b15d4300460b82aa055c07b85970192056c3bf83cd052213440a5865912ae167444185dd0ac62e842f587590eb604c438c860b0575165e17185970c31186e2f588828797006c1e580eb0bc7045c04940fb81f6178a090c01903ee048407545ef85c6172408486188bc705540ab810182021fe22edc2e30c2d174e061811701cd01662dc82e30c2e01622d7c82901ee22022cec0f7094a220a2cdc15502ae05643e480f70f891646310825b08a62aec2d6405982aa055c06482eb0b7217fc2b7805902aa216c0ab80f5103515be0aa81570b8216f40d0405982aa055c2dd805910bd15ae5528a1906d62ac22b4c1ad02c5159622184af0995106e20d80508a870df41af453986420f44191452f83fa070a285c55b09f6178a284c35f079e0d82263c4fb0aae17c42f0447783620dac368447389b20fd2209c3cf0abe274c12a83f287f3104c21783ee87cf0cd427a43b1831e13d21d2c15b02ae0bac26a82f507120b5602d82d380160712167c1b302c50a2e178815505c6056406d8ba301b909261fe847307cd08de0aa8159048e036a0a2c15b02aa01da099c15b02aa04161d6807681f32a8c19389f281db0c9c04240e582aa056423b40cf8b6215f205ccb05064e27da044c74b02490216268815b02aa055c0ac85090172002404487750ede1dec06780b7016a1ec43ce84250aee15e42b187b50f6e096c229829b094a26f404287b301f2049c2d7866e819f056c0aa80890ef605643b781570eea02e4004850905c626f406780850f62127c22680db01ca0414099814114d212e408580ed0f7104ce0ad81550ef6055c07a8774824319947ee41058cf219ec7bd866502520b5407340ed8b3a0e92072c2cf05a20bea067c15b02aa1dec0ab8775021a1ecc07c8a68811302e400080090016142417882eb05ea0b8c06789ed13b229e453580890032092407284c10932127c082849d04a60a4c0f980ed01ea048436440ed82aa0564433823710c9039605c800b001200040678089049227b400c82eb05e20bd41718a6b0a1203941698155106629e4268844d08a6041424e886510d60a4c07684250ae613ac099856310da21a43ad85070bdd039605c800b001200040678089049227b400c850914f20bac17882f505c629ac4ec81550296055c0ac828b097a131c22680e5060a041424e86cd052607cc07680dd01b61a3c3358671026608e4324863905b6051404782bf027205dc5348a6f021a042c1238085074a2642145c0b90016002400080cf011209244f68019051509264f6801905e205540ab82f502b220040ce8afd02ae05543fa815b00ea092440842d38172002400080cf13da022400c82eb05e2002c17a89d902aa052c1458833033a14bc0bc884703de29dc11680a710a2048c0908253052629c2145c2eb05e20bd41718a6b02aa056407a8123024219ac33780dd0c921994213814101ce12dc12981650d0a1b5c18d8a7d086e2a040558a76811305540ab81590f861f1c07a80888493017c525408982b2055c3e180b90012033c284815514d20434124849f011109260ac81550fc608de04280dc811305540ab80b90012033c534810d0112121400582f105d605641248563046e17f43ea856b0fcd09261fb80cf02b2055c3e181230ce218e433786ff0cd6192404483e30172002453481550f8e2a242058559097a131c1f8824902860b4c047424982aa055c086848302b21f1c26a805d00c21f8421b83b08113055c0aa80b90012033c534810b021a05643e1850914f2134454084210fc6127c1fe812302661d6c1248489011229ca124c5b90b9e1f9c0b6c29b0bd50226067815902ae1f0c28480b90012134421087e3093e048c7bd8a8114f20fe40aa8a69021609bc08684690f8e276400089ed0296121c548816d00be02242d584b90e2105b60aa8157017200240678a69021a121c08581590f8e0b8c12486170add033e05c8509019e05b2124c15902aa1f1c171866b0c92050c25c87e90ba6185a0b6c00b001205640aa87c702ae1f0c0b6810d0fca03e40518a9c82db05640ab87c305e2055417580dd010a1f8c05d822d0fa9033e28480cf02bf028c58d40cf815e02e400580090002) (ReplayFast.packedGroup 6 0xbac17a82e300be2a941be8aa1023215c42ac8a9d155609dc1ff87a4823305540ab810f1542003c534815b01ce056408c8579153a09dc3b68773016a1e6a08cc15502ae043c178815b05d60bd417183f315560ffc3d285c10f79017e0aa8157021e0bc417584d505ea0b8c1a4847507162aac02cc4150ab20fca02bc15700be015c0aa810f00b22ac454c81af00162a5202bc05f05d60bd4169805681cf039c2df85bb0f59039e3d585c10f8102ce0ad87a700f709dc54e405780be00ec02b805902ae039c0ad87890f221dc415a84ad09320a4447d405f80ae01640aa8157021e2a64558815b05d6135417a8a19039206c402f838d0ad61e3202fc15502ae043c02c805705ea0bac0e48ab1153228640d8815b0f121e4402f85b90ee20a4424c80e7095a05643b582f1069213fc23f870d0cea049405680b5016e1e1c3c78f510461017e0ad82eb0bfe2b042df879280af01640aa8157021e015c02f8aa506c6056c0ab82eb05ea0b8c1af84ff0bfe2b0430b82d515322ac40ad815705d60bd450c81c9007e06c405e880b0b76203202fcab1069204e202bc15502ae043c02c8ab11532015c0d781b1152a002c50c405780b205540ab810f01ce2ac426a819f00ae2a941c6803b153207ac527815b02aa017c1a786ed0c6604640d1405f953201ec0f584ad00be143a03dc7230e4a3cf4319834d00f6068a02fc0c30caa192409f405785ea0bac02f81c900ae067a02fc19f02aa055c08780591532039c26a805f071e02cc09e81590f9a001c18589f300362312059c1590fa6001c18589f30036234a02fc15b02aa00ec0068aa1001600240008a9514d206ac0828a4f00be068c34f86970d463d2c18380b302cd06ae55084d109aa03e41a38084827b039c25682b5069205540ab810f00b22ac454c813d149e050c33c8709035608947b481a2844b056c0aa81188357125c2df847e827b01640aa8157021e2a640738ab100be068c34b871f0a2216fc09e84ff158104f60aa8157021e2b0417882eb05ea0b8c2f2813d0bc1067e02c815502ae043c54c80e705d60bd40ac819f039220243e788d9118e126425682b5052206ac552822505d617fc56085bf11bd06ae0f581430cf23dec0578124833f056c0ab82eb05ea0b52090c2570241066e2d884f082d316c4279413d8abe05a208dc55902d1045e0558aaa81f7137455f40e781ce04f408d85c905d606aa073c11701f60a4409e811b01ce05540ab810f00b22ac40ad82e3156e18642ad85e109fe2a9454c819f0336141414b8a4f028a0e4408c863a852f0e6c0ec863a8337056c0aa82eb09aa0bd44418781108212640e4803b033601741cd83b310ed067e148815b02aa0bd41718507033e06c44418781109a12640cd805d03cd073612d84531f6106262af82e305d60bc417a8169955602ac54e40fb822e055442d849902b61de409e811b01ce055c0878059156213541718ab70c3203ec27f85c9154a2a6442f829b0a0a141c42c8f3f071a0e6c01d819a81f7156c17580fa827b046c073811700b205540ab810f05d60e542ee8ab709fe04f4430853502d2211209ec15502ae043c02c80e7156e0bac08b815b05ea0b8c148813d093206243c181cd03ce01740cd803b007a072442141cd9532055417582f5109e07540cf8a971086263c0e241898a5a2ada0b4c2f505c6079c0a282f505c607945588ab715320bac300854102aa13541d78169066a0f9c2788011031e15d45348a95038a2a7410e81af107105a654c8aa51562056c0aa84d515420e241d283670efa286401e830c827b2adc0aa852d1109046e02c815502ae043c1718ac1023604ee30b811d823a16fc2de8884823b240442d411b82aa055c087805915820bac2ff82e31106217c2e08617111501ee0e7815b02aa0e4403d40e780b205540ab810f05d6135417a80e70bfe2b042a9885d10fe16fc44340e782aa055c087805915620b8c08d811d0c0604ec0e78619156e039c2ad85e50a7e1784394872b09fe3cf43198aa5153224941a6413b823a046c0aa815b09aa0bd417185530c3221d42ad80e70bca178427f80750765047608d805902aa055c08782eb072a177427f85e5154a2ac408e813986ce15ac0068aa0823b0d3428686e2823701640aa8157021e135417a82e30722046c0738553156e222429e884b028a079a073c4d505ea154c0aa82eb110e17bc300407b80f6039a08dc39100b205540ab810f05c617942ee8ab70c32156c2f084ff023a2a9208bc15502ae135417a81170aa61fea08bc15502ae1fe43f9810f00b22ac41718ab7022e1ff42df85050a0e2b042ee86190ab6178427f8aa51532046c1c8811d87360514527411b82b605540ab84d50fee18ec1d98119839e01d208bc15502ae043c02c8ab705d617fc30085ef0a5a1ffa073c063149d0166073810700b103ee08486010bc1039e02c815502ae039c07e87f281cf040c02cc0fb09aa0bd402c855312f501660ac80fb0fb601644be845304b607340ab881b02b61e9c0aa885b02960bac17a81fb079a045c41585ff0c02046c0738293052e046408e893511923f6c00c889502d2071208dc15510b6055c15f85ef0191039e09c83cd03f61af416d811b1592039a09cc1fb0271045e0fd845304b60a6c08b8139827a04ec16d80e91592174a08bc29b094a0f340fd845304b6)) (q (ReplayFast.packedGroup 6 0x5d60d1817502c505b619d8320829709dc09e413f84ee069209ec1af1eb6209209dc0ab191d04e62468018817b054405e41238c46048a01ec151007904860a881cc823f054c090411d88c2065a08dc1510b21043e1de8564806f188401b41078ab2279a081c29f00a501062298040820312940b640fd89fa150a07dc1fd036d03a627f82348193116410b40af87c206fa047c247030101ee22785ac80a7175c142404184b616b200cc0410032041c00c804101fa0104029801880af1704057405382aa055c08187f2807b114c12d86c08033055c00c881b0082055408040198082015c2818155027a166c07b80c9021e014c16882730c4e01ec229803d01f6167431f87570cca00b4020813d01ee05540ad877f0b360324087805305a2015c2818273007a167407d863f0eb60f2c43387590262006441a84ed1256046a01ec041027a166c07b80c9021e014c313807b08a605540ab827102b61dfc14880570a06052c26a811d02360f3401e823b0a4221bc01f84a3023e1cdc07486f30e32023c1b9839900ba0d241d98872823f056c0aa877f079a152a01ec3cd007a06d47c6872f0a9504760aa815b0efe055c28d851d10de016c01f8a22821f056c0aa8041027a03dc3bf805702ae188c30f811b1106146c28e886f00b600fc4eb40c982b60554020813d01ee1dfc02b815705c607cc0fd823b0236145c28e80c90c2e18642ad85e08193056c0aa8041027a03dc3bf81fb0236015c0ab81f30476147407d85dd023a2c5c13a8b3e80a70554020813d01ee0a442cd814b02ae0bac02984bd0982111c226845308a221f443d807b10ce18a431580c911fa186c2dc856f0ae617f2029c155008204f407b859b00ae140c0ab8053049a096c129885700f6214c2cb80c9023e03ec2ce85dd0ade18fc3ad87510ebe04e4258887d0b32043c305811a8273056c0aa8041027a03dc3bf814b0e320f34306811b0b0a043a08fc05709a20bac32c85750a1617f2029c15b02aa010409e80f70efe0a442cd80570a06052c0ab86c31f3a0b6c09883cb027e178c08f80530d7a167425182990a3604e408d4053808204f407b8155106a219c02b850300a6151c276811a80a701740aa8041027a03dc02b815709aa0b8c1cf887307660ed427e831d10fa12c406486170c32156c02985e0823f052c09e82911f3a04fc47e875d0d8618e40ad8155008203dc3bf80570a06055c171811f011e12ec01e803f04760a6429080fb0bda16e409d413f82b60554020813d01ee1dfc14880570a06055c1e383cd0532046c28d851f01f608ec01e81e8823f1b0c35e8639023e023a09ec04102aa03d442d413983f60f3414a4123879a1c6c495411b82aa055c41380f710fd043e0aa815700820b8c30a80c90b36056c0ac84eb09d200e408d810f0032007c3d9411b82aa055c40180f71069043e5078a0b0c0a281203dc04100f625f207dc04102aa055c0d040af856e183203dc15502ae16ba02fc55b1efd01060aa8157021e015c02081891efd014e27d89b6808305540ab810f00822a62021c55d08720fd2020c05f02aa055c0878ac105d60b8c30b8043008217f403d80af00a6170407d41198aba10d41fa40fb80a616fc49840af956e07641128a4e80f705540ab810f156e03ec0aa8157021e2af455b89db029605642c28a9d04ee014c3ed897f13020af40f7853503aa17a44bd8a9702fa0734275897c80bf0bac2ed80410bfa05540ab810f1582017c0aa8157021e2a7413b8abd039e13441788abf0b6e01ec4c58989034e159c34e86b10b1a084a03dc15502ae043c55f8605156d017e0aa8157021e2b0454e82770bb6010455e82eb0bfa010c0e782f505c605642c28ab703ce079402e817300be01ec25585bb0c1220743ee885f028612640d386790cf61a747bd86b50d62046410980af0436049208cc24d047901ee0ac87df00f600144f98019031e225a03dca9d157a0bc417584791529017e2ed898102aa055c0878ac105d6180c02085fd00f605540ab810f157a0bc4175815910b6206c3ed897f057e12e425285e9028619e47bd8125015a02d41188934808305540ab810f05e20bac17a82e30236017c02b804302aa055c08781230232136c28a851700822322091c15502ae043c03d8ac08233015c0aa8157021e26044bd84db09fa2a9455b85350a663d8202fc15502ae043c02f8a9c817b114c509405f82aa055c0878ac100be015c17882eb05ea0b8c05e811789fa136a073c4fd07020d7a05ecaa508ea2aac02780b3814629a2020c1a902b6055c02d8a19008200f440c405f82aa055c0878559153a0b8c175815502ae043c17882f5022d010e0aa8157021e2b0402f8043153a056c0aa815702b209dc3bc876d0ee61eb43cd84ad09320afc05a82930111010e175815502ae043c560815b00be039c2fe804313b6015c0a582f502b2196c54e82770ef21e243b687730f4a12b4290851d0932113405b81190f5229a41e2822b0e22070c7bd803b0245017e0aa8157021e02cc5604043835205540ab810f1582015c178815b05d60bd417180e70bfa010c54a81ad1432016c1c08aa508ea2aac0278a69153a08b413b821d0f35010e175815502ae043c560815b01ce17f40d4800b1432017c08c8043017a17043b941198f4617043dd405f82aa055c087800f14d2056c073805705e2) (ReplayFast.packedGroup 6 0xb8c085815f050a2cac004848714ee021459383ff00b60d8c79b40f980ca2a74312806501ca2c840aa815901ba10e4059c4e316750196032810301ca057c0538aa280cb0334144810301ca05540ac89bd046e036c1f680650166000c13f80ec8167040c0728289019a08dc0aa815901b626f421c83ed00ca186c0598259014e03b426a838b02b60bac17a84851efe06ac52789f3154a2a6454a8aa103923eca059c0090389019624180650012187a032c48300ca000c05940658902120c26882eb09aa0bd41a382f109b603e4145835706b2070c27a85ff028a05e403242f1831e136c07c84f4851713f407640f989aa0bd42b780ec80cb019405380f915410a26081801102b2055406e8439038909fe242861e80a70bac1718052838b028c0e2423782060bc40aa82e302b226f42c380da83a30c3c1f941c589c62a32081c1c50626074411b81c5062602ac08141d189a205540ac8f46838b02ac5ae828b038a028c54081d1001e2b44004800313fe09fc344869f161604e42d6839516f509fe17182f105d60bd451d8b4715a213540ac864d0d462c2c09c81c3035a16b45bd838f06da1f3c181801b144107460e880a3150107460078398838b028c0088a80827304e40aa815705d60b8c13f410395de139c5ae401982aa055c00c810b091502e61b581d316010196032815b02ae284453181d10cd9021607681030abe021417582f5001602e2081c0ed02aa055c17181c502160434081860884b3263c17a82e303cd03b6076815f03dd03b617582e301d907be17582e3050a122400c41c585d60b8c2a5415f82aa055c17582e304b209fa076c289091e006205ccf7f0391021617582f5038600340af82f505d6070c01d81c50352134426a8001001207bc2ea860b010a02e41a380ed16ad02e60f780b8810b0bd417581c3000207bc3058469035207140af80090baa00ec04280b99efe0394244408589a2056c0aa84d5068e0ebc0428077064e02e452f8b6503b20e6c314c6bf0345182e17a82eb038a3dfc30545d593ea27ec4f689f7140a18a431581670d121a1c79e8f230baa0d42315c21d13f118a60ad815507220e6c03b89e882bf0bd417581c30012057c53c454b8506152a313c247087918960548b2a80cb056c0aa80648c170064268815505d61354171860a8c3f187c059c0a70165187e53b80a115390fae1f584da80cb218c30f879700ca1dea30fc15b02aa19a230dc15b02aa13541d780768bab0694234826f003107be0aa815705d60b8c06685d50abe0a140f745d582aa055c24584890baa042a066c4d102aa0bac26a82e300320334141460b819a0a22304c5d509b5180e0c6817e8c0307fc0c082cb009517f61b48f368bdf0efc01c41ff82fe07fc0c0447f8322077c0be42098412027a1a5c34b092a1c44384847e8bdb14cc2a488a90c1d08361f0820c8bd710e457845e981ae0342126c25d0499131e24584c68bc7063c10d45e18942251a2edc3d3182d17661a9848e841b083404d45d7858e080c02540fb831e05c407d898e886310c407880da8ba7149c29185bf855a17f222ac455046916f61b4834e866f0cdc67484f08b7737e40558df28a1f0eb4160415387a2143a091c153024503a627f80e88ae3139c2b8412b8256042a2d7c4870e6916b62ab8f7e8b570cec27b459d87ba081a2cdc3dd08ae0d1a2ccc19902fd1456133833b0a29165e1d68322819f155406745918be23e2a1afc4ff06bd0b0627f82c08b1b137476d457f848a07840c0457989ee082c2a945758aaa16c42bd457189c21394775456f89fa154a2b5c6050b5514162f88505098d159e2f885808acb13fc7d1454b891600621ccc4d1083e0e6213cc2791cdd151e1d38050850f0da40d686d082730b8c17582870271150e1d68f908a7f0874134453d89ca138478345218a42138426e8d608a4336842728d5e8a3b087c0a5451786ca167a139c21504e514562d8819b09ee082c1e0450f87ae12341ad450b8aaa142a286c4ff1f05142e2d8857e8a0f16c42cf45058bb20b161628618847b13fc11e42218442375a1c2c38500a1126e23882be892f06bc0d1447996b208ca238c36712e1109633a870287970d040b343c7875601421e2c39b1dc10e960b383a192e21a221cfc48701cd0d7e243835e87330564175815705e208bc0684395835e1d221b0cdd509c2369a099c13306c10dee53881f886e71be41d043658b460b2430b436188e20eb41b2435586d63cac327834e86831934344431d83620692186c1ad12e50b6e123897285ab06b43a0856885a737ec0d98c2a85a3121c2f042c1890e0d82139c5e504e50afe0d78960857b08740a542b9843a3c9214fca1d0d9d08f611e8051074e0d720dac1b5192d0a661238f1a852b115421242938c8a1a22148c0ab198d09ce0b385110e2e1a1a138c317069909a613a813c84a70b342d0424d8582012a11ec37b00a108ee11280cc84570b0411542358a120142116c23f04d205fa115c2c30301089626684248437091c0bf42178da60c1a0bdc183047205ea0fec4e3196107ce166861683df042c24741eb838206ec02541e989be07362718cce837f326c26f8c92836f0c9c18241b589c2331a09dc33908620c82071c13b192d008e0718022834310bc1f8419f89c632720cbc36506b903a624080e908260d820c4c0a71955))))) (q (q (q (ReplayFast.packedGroup 6 0x2f612d814f0e2602f4387866503f600ec0758787002e027a08dc4b10b121c643b387450c1a16a42dc80bb8ac617e2057c2ad055200cc457801f11760f2412a8051116e1184258858902361f2a00fc2ad0552007c46082e905ba185c2fa8552803f0ab415482e9003e173c458401f80a202ec15682a9003e22f401988af055e20141b180af097212c441c88b704aa116c45a80b501a20bfc06c88ab0b160c4468e40af82520abc15682a9100a053c0448033115e007c45e844f07861b143af836300a20a8c45682b7023e18442c480ae823f0ab415485b9055e20140a78089006622bc22783c30e261b741b186050236047c3e588b708c222d417f8319065504a615782ad055220140a78089006622bc00f88bd089e0f0c362875f06c6014415188ad056e0ba43068589116e154c12a845b0bea22d405a80d106220bfc68f40bb80a2161415682a3055222b415b8033115e007c45e844f01120abc402814f05d2154c28185f50a36144c45884db0786157405d811f116e12c4362871502361d7c37887cb0c1a11842e088b511720bfc244834906dd047e15682a9006622bc45883c3055e201412a845b116a0c443e580b501a20bfc08d86071a3d02ee15682a9006622bc45883c3054622b415b8089055e20140a78fa9096202be45b825508b622d418880b501a20bfc68c401f85d2007c26d85130aa500f62da8050803f0ab4154803d118213ac4468089006622bc2b6801f011716cc028401f855a0a8c15488ad056e0abc402814f05ce0a3c4e785b704da22dc21f845f0f9602d425888b5003e095c08f84c301d61e1c01d8665015e02ec389403d85ba00f2044c2a9055a0b7430e8621118222f401ec0510b66185401ac5c70b92136a019c05105520ab40198787055e201415188ad051e0b7421f846308ca022445e87cb04b600f402e80350fb203ac01d803f0cce22c431c80911176146c19f838e807b00dc0b58124806f03cc0a4403585520ab423287cb08c622f412d8457116e0abc4028089054622b41478035007e022c458803d024a160c07988b9006e12bc25888b31182172c2ec40c79072227c03988b2806b11943e58463117a096c044843f05f500ce15782ad0552201415188ad051e0ba416e80330f96014421f846308ae022445e88b704b600d400b809f007604a401ec66f0cca0c2201ac25b0c42031c3ec80f301ee00ec0a48839013e01b401a889f111a0acc0f6803c80670b9c17484650066027c00480f08287185c4604141824e049401f80ad016a1e1c01980f08113117423280b4805b0ab41548061054622b415a82af100a03dc17484c1093e128c45a88b100a2118422e87cb115e096c0a0867b0cca00b400b801b0f0e013404f4061855a0a8c15488ad056a0abc40280f705ba02242518499116222e41ed83d9079e1e1c45d88b300c2050c33e8131057614cc46085a58b96185a044c3b9055a0a8c15488ad055e201407b8621029e169405b86490d8a113c45783d7011222c22d2c621029e22d422585a48b9f146c2a945a58d8a192405b44b38ae616da044c2ad05460aa445682b5028219e47bd84b30c9213341dc82af100a053c14784a30112049c056803f0f0e0f841ef83d5117622bc4598623021e1b1445b844f08a222f43e5857304da0f3621c8422829303dc0a4883881770ab415483b907860f2445888bb0a36001c1c740b7915a0ad407b8140816b02d43e580b7116902d605d80b50fa109b6233826d0b6d05460a884530e3102461e680908b0f161c2a58e5b036630f22c3cdd3184a06c46d8454b835e06b462f4547879e242a277c29d0586012a26ac0ab015235da268c3d5041112862738e8c88ef139c72f4455935e36fa20dcce303623012209c0ab1cd10fb60558cf882df05bc09243c79c060eee2708e948733138473e439589c2391a1c2c0a51c850d2e0518d3886831384686430f835a30d217ac1a50d2e3d2c4e342f1828e042a176c2ed036606b46b342ed983e06bc60d42eb89520eec1a5406f85d601bc038883685d720f403688a2812307ec048414585d20bbc11840c5848e10e410280c501bd037606e80e108c20512171c14701b90a2e0d689c683e704341508284832b0da41a64085848e10ec190818102fe13bc04281f30b4906460c8819500950a262af8f7e84ff02ac6b5426189fe04ca00cc0190bad096600c8454846b006411a425580320952126c0190bc108f600c824c846f006430041ef80320e120f5c0190a8d065e00c8196839300641e341c5803208f2074c01901d1070e00c81ea8357006420d415f803212820adc01905d9056600c8412804f006401340c180320302058c0190161025600c8094810f0064043405180320142025c0190095055e1fe8f3682ab051c3d080dd028b0984078413982ce040e1a089b281f310d457840ed86fa13f429140e5835a18bc2b440cd8dda0d32059c483021902162ad85a280cb1a244f84053835a3cfa00cc0cd02aa056400c80b301b9006603280f901ca03b458d801301f203940f7806501da2c6c593808515fe11a4563800d0032289c13785cf00a606b423b86d1165e0d8c29440e58906121c09c40b380ca039421c80b3164103b60328aff08d22c9c07c8103144e135417e838b010a05540ab810b01da09bc2e7805308ee14a4597410388d2056c0aa815705d6) (q (ReplayFast.packedGroup 6 0xaea019c01f055e0ab41548805029e0a8c45682e7051e00cc45d83dd07c20f644578787116201b4264844f0886114445e88b70f9615cc06484eb023a22ac44680ad056207dc125837a80db0abc15682a9100a007c01988bb07b222c425183d311660f843c383b9029e0a3c16e806d015a07e433886750c7201bc2658089896a12a446085a5117101be15782ad0552201400f803311760f6445883e10f0e00fc1ee88af0772188416c88bd012613ac00e888c80db0abc15682a9100a007c01988bb07b222c425183e10f0e00fc1e988b300b60f7445784cd0772053c15188ad05ce0a3c16e806100ae1bd403686e105fa0cb41b883930996001c4f2406d85ba0a3c15482ad054622b41578805003e0ee401988bb07c21e1c1ec88b1007e128c17384cd07ba22bc030805707a622cc0a78225084215cc45e86210996043c25488b707d222e202bc6751266049c046804180ba00da019c01f099a0ee415782ad055220140a782a3115a0b9c31180331172126402083db07ae0f3c3c388af116612a402b88b7021e110c18a86750e26160c36e80ad065e018600b801b01e21f2a02bc2ad055200cc45c801f00820f3c45984a907ae22bc1ed8787054622b4157880501fe126431184cd0772053c16e80570b0602b403088bd089e1c6436287370e0e0aec29988c10c2e16e42f9806d08f9018615682a3055222b41578805006622e402b8583015a007c26682e70ae60f342594057855a0aa401988b9003e01041e788b309520f5c45782af100a126431184cd0772053c15188ad05ce0b743358f7b0ebe1c4422788bd096616542c280571181010615682a3055222b41578805006622e407f8499003e0ee414788b10082129c25484ad116e22cc41c83d507a21e1c457803f03f6049c338863901aa024c00d87ca80830ab415488b1054622b41578805006622e407f84990c46007c1dc814f051e01bc45e8061107201043c3803f0112049c7cb88b680830b7415482ad054622b41578805003e188c01988b90082230407f814f07be0f5445788b3089e0bac2dc86168113188c0a7803f024e3dec38880d508a61f2a037c2ad0552010446082a3115a0abc402803311721264311801f099a0ee40a782e705ba15cc25985950b2622dc03780ad0b063dec3888443115e0cf41fa841e80df13341fa842280830ab415182a9115a0abc4028033117203fc24c801f099a0b9c15b85c10956010445e85730966161430687631ef61c242c1847d015a01b61f18422808312ac15682a3055222b42e082b7055e201424c8623003e0ee40a78061107201043b3871902a211143e580d5116d010630685890b16022445b4033803e133415782ad0552201415188ad006622f402085b90bea17cc2e588c1056e01bc45884a300da22dc1f4841f0022108a044c0d9115501be1dc83db079e1e1c45981fb096a17b2020c2ad055200cc45e801f00820f6c3c381fb079e22cc1dc82af100a053c15188ad051e0b7430b88c1056e12d429980611ef220e4127825b00de22aa020c2ad055200cc45e801f055e201416e88b10946010404483e90912185c460808b097a114c03087cb0137035441c408b86920fa415782ad0552201445884a30c46007c26683b9029e022c21e8313074e22cc25a853306e5022e15682a3055222b415b82af100a22c42518623003e0ee40a785850cc20d6445984b51f5502262fb82ad055222f416e88b700da050a037c0d30f9501b62228623003e0ee415782ad055220140a782a3115a0adc08d4041855e0ab415488051162128c01988bd0c46150400f83b9029e0a8c45682e905ba17e4020861511820adc29384fd09120fa445b84450b1212c40308fa9107214cc29a88b3113e01cc0f340418a82174c26c84fd0c2e12241f4859e8067188c2a0801f099a0ee415482ad055e201415188ad05ce0a3c17482dd0ae612cc2c280330bf2010429384d909fa185c244848f11820fa407982b7116e169c258806d0c2214cc29a88b3113e0f440f2817909e901b645884a3029e1d8c3b38f7b0e32049422380ad023a1f2a020c3790a320fac244403385ce007c2668033096500b61e788b2803f0aa415682af100a007c24f88b5005a22f422f8050806717347c1402d855a0a8c15488ad0066230415b82af100a007c24f88b504aa22dc25188b1098a12ec14782e905ba00b42c4883900a211843e5806d117601bc2dc873b008101b645b8589115a0adc09081fb03e21e1c44f806d03cd01be28d85f90cc206ac2b7838880670ab415482af100a007c24c88b905ba169200fc2ad055200cc457801f11760f2404482af100a0a8c456828f05d20b7404585030bea185c02888c109e2117c21f814f08b2119c45b80b509621c64265870f02461cdc33a803b0f0e151435d8125013614cc07b806e81170ab41548033115e007c45d83c901120abc402814f054622b414782dd015e22f404588c1056e014421f85b508b2119c22f85f9116e02d42dc84b10e32132c3b386750c1e0494299853501ee031c01b408b85ba022c30c40af855a0aa416e80af118200d601a8616815f014415682a9015e0a8c45682b7006622bc227801f11760f2404482af100a053c14782e905ba046c45b845b0f9602d405e84b5097222cc41c80d91156162c090804103f607c439e8787113e3dec03880370249) (ReplayFast.packedGroup 6 0x142c1398574803b1a7c34b864d0d463d2c0238303003a058a167c5570be615f215dc4e518c90ade0518c14856b3c9c1b388e884ab157412a42b3864e2122158c6890d3e0b52157c73902390ab61b483a10ad10aa63698aae854711641ed8050805300a41ef809e8293023c0a4814708d50a6e1b681b302060b3a149c39b03b23d82147c01b0bf509f652e806a84ab16c41b2825484e310c4070426d8c2e156c30c425b980606b4645414983be08940a44257848e03820b4c5b102d213dc1ee8346845f158c117405b88c6016a128c4fb04a1040614d8100849b0b0c12642558aaa141a128c5570a09088e2d885550af60aa428541ed835e1a2434f816302ce06940d1825103da087c11182b304f9093e1ef8098849706cc4f8404d87b601341c642418af213c211ec0ab1bc908be0f18401080e39e20cec4e71a4d02760ce8e8b013a36ea0b7c41b035a06bc60a4101820212940b7422187ba13ca0cec19d043a087c694419d8442337a04ac0950aae17c411e857a812b17c42ab857b033a08bc04a85b50be213ec1208522812b155c2f8857b0b6a17c427d8523012a13d2122c0ab014a3342120c1ef1f0908f62a6803c845f164427d85f10a4a0f642ab803d0af5089612282410095083e2ae83f484171c841b580810dc63d2451041fb8156328a0fcc3d703ef118c1a341f1814633620f2c5f7009505160b8800f0289078e6848d0f07fa340a0edcce11a72087c68441d186ee01420cec5570acd066e2d8819b09ee082c0ce413f8aba04fa0cac1ab075207720c3c3d107be01da0b5c4e317a5058620a855903a20c420a8c32706360d442138469060a0fdc1f741239f6a048c44d414f81be076c2d141498afe07fc025414383c211b20a0c0db086603c209fc43507e214e42678050826b0a7411e4131879e0142094c4630b6d049e19a84350641048e150813482430db417c411f87aa014208ec1ad0345046e1cd8194821f02041b5816081ff0da44ac407d88720bda03ac07509a201f207bc46d04860b2c06d40eb89ce360a06ac20f02c9034e6ac84e51b1103460d6813e80c31a8c03040c788d23cda061c4e317f902fe26e8c70817b06b41d240bb85d20bbc11740b7848e0c3205ac6a31e7a09c418140af945202b621d8de681370c3472c409186da0242049c27701c902460d986a0811b0a4c0b2408b86c60d7a044cf05043e379203fcdd1043e3b8a03dcd3900062fd2037c417149901b620c8a4c80c33cf4557405b899a116419083b480af0b7417481e68083177c01fc13b03d500de2738d8480673d541f3826b139e2742016c45700a1007e2ac841907e1006e15682a905460abc173828f05ba22b4402814f003e0ee42668033116a127c036801b0f0e0f841ef83d507b622ec45788b31162188c17f802d015a02d4078808b002e1c5405f8330805b0ab4154801f00361e1c1ef88af006622d41ed88b105fe0f8445d862307aa0b7414782e7054622b4157880500da127c1dc814f005a132c38986750dfe04942c1840901e622e41f1848b091a17341ae402d855a0aa400f801b0f0e0f5445982dd0111006e019801f05520ab41578805054622b4173828f05ba015c00d84bf005a22bc1eb83d107ba22c445988bb007e07e425a84af095207ec33888c1116e22e431c85cb0b2a030c0f188bd00ba22ac127803705621b22016c2dd051e0b9c15782a9055a0a8c456801f0066015c00d880500da22d424f83b9005a00dc092866f0ce23e4c37f86f10262010445d81fb00b622cc1e788b1007e0bfc1ba8409081a0dc4281856308de17e445c85cb118214b42a4405b85520ab416e84b5095e12a425b88c1116e22e441c85cb0b2a036430a88bd11561614127807a80830a3c15782ad0552201401988b5093e0a8c00f805705ba22b40168037024a19c4378866f0dfe0b9c00d806d07a60f6445988b1096a12a401f82ff118222e41ba840d0b96140c05d402d85ba0a3c17382af05520ab415188ad003e00cc02b801b100a01740168089116500b61e783d3116222ec01f818703f1006e402806d116a127c1dc814f0036034402088bb0c461c3c36284cb007e3db433a88b1024a160c1eb80f301ee00dc45c88af1072017406a8f9b116e0d2401683150745010603f8805116a127c1dc83dd07b222bc458805b05fe00fc38780111459006e402806d116a127c266804101e21f2c030862313de22ec00d83dd115d018626683b9029e1c3c265803f0cea22c409283d7006e22bc02e806105ad010640288b5093e0ee40a7801700de22ec3118715099618e433a809100820492037c07f116a20141ee83d9115e001c458805b05fe00fc606405780fe0b7414782e7115a201403688b5093e13341dc814f015a02d4078801700de22ec1ee83d307b222bc00388b31162016c17f808b007e28b402b84ca80df02d417384cd015a03c400b82dd051e22b403688b5093e0ee40a7862300de00fc45883d7079e22bc459808b0d8a1c543248f71017e02dc41c80d5116e0c5419683ff0851022e25784b7013622da037c1fb0c4622d424f83b9029e015c04984cb0cae3dec09380f301ee03fc01b88391172035445b8f9b095e0ea4459406d916a127c26684490896113422088af117a1f2c45b83d707a20f7c1ee8595116222cc3c388bb118214cc036814101ee026a036c6710262))) (q (q (ReplayFast.packedGroup 6 0x85a13fc0a11a090626054818901520a6c13f82fb014e3a6416281af0d2e3d2c4f8800117b50a6e0548189015209fc14d80d3000e0b7c78b843706d6092c1c44437814e3a42122c4e104890bde2728c708537029c0548cab04fe029c05482f7053510c62728d3a8853139477b427f814e02a427d827e82370c1c79a811a88470db431b442181520284691441789ce138477043bd9cce137c72c424b8366040c125427f9f06088e2728e9e82b3028c67c40d389ce034c160803f04fe034c24382c106be0564286822283371384733411989c23a6a069c19b04fe105c06983bd0232120431a40d389fe05cc7c180d2882f09fc0cd8421082e0ef2210c27f03360a246c1441789022b9213fc4e704fd100e1af848700ab01547da427f880609fc20b44038806107e055841b89c2370a201c4e70805101e24381228807100c20382c1075a105e2708a66881b138472e440789ce100c0cd84ff02662942201c0ab0806066c1ca840706be0d8c20684e1195d103620684e1189910360d684e117ba040c4f84409929e01aa203c4e11ae9101634f8f528807000c1a0c0a5068110062708de487d7000c5f943e183a61a7c24b43d9814e34221e4c48100b10e260538bda85ef029c05480a1000634220cdc4e703350b7e0538e98833702a40cd42c583a6125a0cac19506210ae60018d148537312474c8e7905362f6a13fc13b038904662af848109fe04620cdc4e10335094e0d6825302cd066e0cd8245814e3a6a111c4e51dc907c60538e84833713fc7d184810abe0a240cd811982320b120cdc2f709ca029c21c8e8c827f10e466040df8d120ae201bc0df027e00dc107819b0156028c0088cd48337038411c8d6c81c3023c1238f911eee038206fc19b01be088a0cdc27f01bf037c6bc8389027e0b7c0f840df833604fc71080de83370914008813f833604fc055823989be35d20cdc13f033600dc05580851ad906ae0ef8a9e833704fc0cd84dd035504fe09f83d91afe00dc6a983c907d235c46b28d990472087c1ea8d9487930f242ad8d6507c20fa66c183e789be364a1f0c49b1efe36421ecc13f041e00da0a8cf3d02a1083e21c820e80c3018415f413f827e0f5e13f822287a71a2435981651382084a13fc4dd09c6361a11cc27704fe08e410986ab0d5e3d2c79181650e72198a13fc17f0302060c0e781651eb2198a132c1990b55088e6c484df1b4104fe0138d9701bf13746c94037806e037c01b8d5d0a4200dc09f8d5901d7137c6af4037806e148407584e7079a2942075c0370a4213841e981271b2500d60038335006900de132827f04ca00dc29083c907ae03ac11184751f223e3c1c8832506a21b8c799884909a90f5e1e983d58aaa16c421d851684cb148413283d389c2139c6c34265827e0ef201bc03704fe00dc13289b0879f0ff41e742658a42017c1e484e10b720f546b484e104ca0ff41e943d59ad20cb46cd43d39b362ad455c83cf9e4e07b635181ec865b06bc139426589c2367a075c4e714a100de2908265006e35fc6a98d9501d6156c1e48f7f065a36421dec4e11b2508ce1b381ed0d463cf4793830304660d3c2018405077a12a4794432d955a2aa42dc8d6508e207b201bc5210512009c01b832d07920d661b380c6856b074c7b042658a4209946a9835901d509ce1b3827307ee0ad47a685e5042a033a1acc55b1efe36446c985151aca07545df81af092e3d644f842658a42009c1ac84e704ca35b21accf830832013c2e68574865b139c6be42df886e0d62132c0a319a5097e247816084a73d647a940c1865a0302111c0ab1af5058e0b184710d1106ae0558d74833702ac6bc40df8156355a011c0df0306008a0c9c5b10aaa00f419b814d0326066c0d58222807b177c19a83e709ee0f4c01e419b844a012c1298180806b15542d8819b09ee0b7c12f82650b4200d406743cd866a3e3a1e4c3c9015635ba1e4c3c9079a362c1e7820f8aba091c10785a709b6174424743d1831e13cc2cd828c8793363c1e484e31b010f3e6c583c91b0210e42718d8e879b356c1e484e71b010f266c583c9027e363a1e4c4dd1b190f0e1238598871f14241c743b9815638ba1a5c0ab06950ea62718d4c8747389426f8e388743139c6954393814a34420f9c1f302250b8617082e905090e362318050871302ac6cb437b835e06b462543799c020dde2708e8886eb38140548d5684b315741f98259041d09e61ba837704f2359a1bbc27704ea36721bace451d4e09ec6b940e1887603821a3c347127d0dce239893e86e30f4c0ee4087882a041c043831081db13f407685bf0a4d0dbe19e831086cb0ea4028435986b2105c7cd4359882e0fba1a3c4d907e50cce1998c6b035a378a199c1b10612309a198ccc701022fca197c4cd08460cb61998311079e280a162ce17058a2a6a195c33504810c8627e81eb06b9080674086051cf901de39f807704021a920e4c5df0276072204ac4150129031e102843907ee031c10742a98dda0aa214dc18505350c66053831581423422175c36d05d50a7e1b6829e861306cc0d78c3e860b39b42f38e68853f0a7c18142ff86f2014217dc0a71c850be605280ab01523342177c0a51a150bae7b18f5685cf02a413f42dd815226c216cce43014e359216bc1ad0d161d52131c0c904c604a419042d5835a0da400e811c84e7) (ReplayFast.packedGroup 6 0x156c26d84fb1c5a000c67780051b5225c406f40bd8156009c0008e3318660da405e80539c6a09dc00282671b520e4402940bd86d2009c4cf8e2d09f600147d18da91c62087c05e446d88be02ac0138df888d7028c677446781563572232c45f004e02ac7094463835a0692158c2b11e7a1c82038c16d0676099c038859888c3399c26e8e6a88bf05b419d82670b32066417980d7000217ba22ec3490681116e75284dd1d451166627845789ba3132229c48f028e0372228c4e90a550f8613d847b07c21712038c19905e6035c038444f8142339a14acaf1052a2932099c4fd026501c60388038889b121412843a7874e2522225c009188d1126241804e825304a4279444789ba392a222cddf09ba37821e8ce9509ba3a5a1b5c0a70465018e390836b1eae018c51041e3800a0f420c9c2fd03c503b61be80ec806b064c01a444389fa08d21b9c48306e501960ae806487770eec70443ab875639f2220cdb509ba36da21fcded09ba37aa17ac277035a0bd2206c0851b8e13746e143e18a7629d21ddc4dd1c190eae26e8e7e872b137465842af89ba313a156c369055a2b0c15743778756280a1a0c0a7006d0b7e2428a4d048b0aec091422f89ce0dda111c0ab0146348a0f1c1e3045e0ffc74e40b993863a6a032c245017201942428a4d04460aee0658fb484a70034091422389ce088c03280a3048a2bc401384e5079d088e03284e705bd04660518d2080cb01940088118843302ac72c4119823202e4032821909ce028c0e48d22843302ac08cc06500220d0408c406584a6019410c8223057602ac2708ec08577034c15d80ab0336105c0c28009055a138463642bb81561032111c0ab09c22fca10cc39900ca094c10c83bb09ce06141ca84e509c20aec11189f10d120ddc004847112e20da462542bb89f63a240048f83055a313a111c00906f501de0a38076843308642738bcd17ae00245d3817586d206b44b886890d3e05d210cc0d317b1019612983e104463ce427384350146034c2068cf9057634d410c81af00c910d60518bb884470f8412982450172139c742813b02aa10ec11143e189ce094c05c824501560294682813b02aa10ec2728d1084a7000c12942a989be391a129c4e707c210d412982a9014610160008c4884a700ec21f84051ca2345c10e82531d8110160ac80a3035a0da46918971080a34da21fce791d0a0e26721826707220e2221ac3e1086a02ac0528001181510d621a843f014a138468c443f815602941b481ad1a0a25c42028d0c886b02942708cfc87c3034c21880d307c110c6697840b81463a421f0c0a50156341a154c0011825091627383e1004e0aa40698245006d0f860698037014e0dda1c4ce9b189207541b481ad0c750aa60698189815200da060c011176902e627380b9055202ac0c480c109ca028c1e68124858b00446974189814613840088d26824f00446924125802234ea07cc0a319ed02e627380b901f232cc0698189006e049c4ee8cb481f3049c15480b901f2028c0048c81004e31f207cc127058a034c0c48037055202e41f080f9024a0e240138c02871306b41b483a504223dba092cc01197206b41b48a4d00da0fdc0928cbe81f3049c0698189006e0aa405c83890146320407c84e519050f861f084e7196d0f8605589dd19890b1605c812709ce32840138ca2824f02ac1544125843e3d3205cc4e70172049c06982a9024a0b1405580a30012110a162c4e70552139405180d3031200dc1628af10012009c1e7c4391a550b1605180ab00120aec69a821907c10aee27d8f830861049605580a305760b140d786971e9627c400481248577028c0048d31051234ba093c0b9024e0aa210ccd3508e2348a093c0ab0146139c0934163890a2bc421c8250824f00241e7412580022eda05cc2a90146139c0698189006e0aa410c840b01720494055812718a631445788435051231641948c54824f034c0c48037024e009c0018ba9030a0aec199816318d50aee27d8f8305ed049e62e8af108720aea092c12509ce316a092c0ab004e31a205cc40b03a60aa40698189006e06b4055812703461a7c34b864d0d463cf47a584e5024a139c05c8af1004e109621c8eb881733b14758855b1f223dfc1c880b91d7d049e15480ab09ce034c21284e1024d1096069840d89c23bd2205c2a90156139c0698189006e10344ee819a84330aa40698189006e08640558c1315e210e42728c1884330aa40698189006e10fc0e980ab0882047434f86970c9a1a8c79e8f4b09ca049468b85eb1a3904960d683690b7a059c02483070606124c10f8219024a1124212840a888734540138d16888334bc01384e71a4110fe15484e701560f3e67b802719f10aa6273843f07760aa46578ca7193e32b40ea81af092e1a7c34b8f4b13e22eb4003847119490aa61dd843f079e0ddc22082a901820462154c443058a06bc34b86331e9627c42228bdb17aa157c1544445858a1a7c1338001072211c405c8c428887009c74c4441804e390a1e7c1890b7210f41bb839508820f342708b33166a3a8c73e83cf1d5111060b9803509c23a8c1968e7c887f13ec7c1843d89ca1384755440f9eba125a1ddc0d307750e260518c7c8313139c0c480a705bf138414dc0271d11049e0138ed681830a2409380c1082a103c01980510aa20f042ef421786d2)) (q (ReplayFast.packedGroup 6 0x1d20e8cedb18ca397c16a8bea81df11ec13d860505be15ac1c88537039e0c7c12089ca804b0d94077802507b23352012c02506ca03bc0e8831905b1074674d8de508ba07440998ef4863303bc01280e106e203bc0128365063210c40298380863304cc18c84dd1d3e0af47804319867e3662077c02506ca03bc6848053056a34ba077c0ef063200941b283b580a60e9674d838189ba3a7a18cc3650632102a1b2c2f901de0294055835d9a1a0d4e26e8d108633009415ac3ad063e0ad42cb4025804a3d9c17c80ef004a3d9c01280a505c7349c26e8d2a804b00941a982e3063200da1a9c02505c606221a2c4e319fd0b8e17180ef045504360a3810d11350b8e07780a501560a8e2718d108543137c78a4025804a0a8c17182a0867f34f4781853f1d410ce675680a31a950b8e01282f88547009415184df1e42364a151c02509be02940548cd6854310846c1410182020c2473242658146029c66a424189da05f2115c4e309be3c1a094c12909e907fe0b78cfb036630220cac0ab014634da077c02b0281009601280ef00020502077c0ef004a0f0c00a40ef804a001c0a04025832a00945338ee0804b07fc27e80250702264c214824301dd07fe0ca812303a202ac0f2c4e31d55074669b8e9b1cce3bf415e8f08832b137c0aacf451ecd03be0e185290a4e136c2a781e50ac100a60558392804b051c115802908fe0092014c993002a05040aa80ef09b60d4c19f8029032a1582014c02903fd03be1b281d106b900a626685b3067e0902012c2f3033203bc479835d0052009417182a309ed03be1b283bf068a03ba0aac157099a0552115c113021b0434150822b05090716132816d0aca03242cc405b873e0e9c0e2805b067209020a0c147048e095c116814086e3048c0ba8027168107ae0298ddc832f13f40f58196856b051c0c3802c82af055c39f40ef81de00e212cc6a3024103760008439040a051c00480dc83bb120c12c40ed83ba03b41b883b483ff136c0c985608247137c6e1812309be08f40ff83cc852b113414a41ff83fe029c2f580368247137c6f88db5047a370c0918c8d074a377c1cb827709c637bc0518ce50086031423482b51b550e962718def03ff029c6aa84830085048e26f8dc3047a048c0ff80a7014600dc67282ff887208140a3882e83ff137c1e6412385fe015602a81ff02450d6e21c82470436203c1ff41a18ab210440d042cb869211a4242829304ea00da0c8c439011e086c12b82cb03210916000824485bf181423d83a4848b0b7c1a042358872023c5a682568247120c0914055890601520ffc483048a0fe41f984d90469015602a837306b610bc1b240db89c636b2015c247011e086c06d81ff005603dc0a381e6886b13f408440db848e086c01580da8323015c0c84023848e008c10d4429828e3cc43d0440587b604c447943ff818a053a1e6c4e31bdd08f626f8dc309be08f20a7c55d048e10e40a743a584f6171217fc0a71aa9099e12387a08327133419f85b504810556078814702aa189c06d417588aa028c0558ce0810f0df404381dc82af2bd447940af89fa0d9417f835c811b04b408540838156014a010c08d0041014e01380530106309c0518ce10022372c1b480af09ca009c0298da901bf02146f384dd1bc901d603a817c8107014c01380a300123382029c05301be064c0ab80a3001a05d41338185004e020c27281ad079a31c2041c065004e020c2728277079a3c3a133c027034b00445dc41758146009c0088cee82af064c06f815704ce06940c28065004e13841d28175004e31b21d2cec70126314a0d2c0271c2630cc1b481ad003a069410883a484cf037c0518267004e13841c4c0091a6d099e013800919dd066e0048d3482af014c0138bcb17c205d40ab419381be009c6fc8027033504960048cf881bf037c0138011014602140c9812481bf037c013826707120ab40428c7109ba31b21c4c027010a3b1417bc4dd1d81099e01380090146021469d819389ba34da0abcba9001210d2080c00d0665037e01380bd810a1182056c4dd1d8901c605e80ad00e20cec2728f8f1d2d01260d682d7057e0db436987250c9a1444024830707fe040205ec0ad00e2117c7014071800e00140568071000202f406f833b02ae099c0c980a5000633720c9c0030325099e2728f8f189d055e13383911b72310c03281ad1d0211d431481d51cf9037e0568071017a037c71f836902ad064e0138065014a344c23a85fd09ca064c1ea8d1082af36bc17b806508ea055c2728e4907aa392a1c3c0a51a250bde6d780651c99037e0008c3a817b00040138e79071236fa038c007000a037c00180bd00e22d0a06fc0df000202b422f8dff191e368c6168e09052f06b410ec369052d037e056845f1be502f605680271c0a39e400280ad004e101401380ad1b7e0ab472140ad800a014c05680ab004e05b421d8428815b02ac02980271c52014c0138ddd1cc63bd40138001015a01c466240ad804e31a40d689eb0d2e3d2c0b3821d000634ba029c0070156001406f8027017a014c00080ad05ee0da40ba8de904ee099c1c8838703aa379217bc02702da10ec17b40ad80ca05b401384e50159037e055802700a60cec2728f8f1cd502f6055802700063ce2029c45f08ca11b405e80ab004e0004619836900a6009c0008c3306d2) (ReplayFast.packedGroup 6 0x3522104c4df09c63c5204ec141069202741a04179814633ea04ec01b004e0274168812a813b082400d8141004a009c0bc809d00120044001854b0482073c0d186971e96059c10f8eb717d20b54631409d813a06ac0a580a31a4906ae0518d2c82f3082400d8025035608b428e81788357009c2718228828710542ac81ab1326050c02585f70b0215ec152829d054e0bc412f830b08a108a61508ef083cb118c63b414795e229342428147085e0aec129823a82830504114410d83ca04320bcc4e302f108f677784dd1dd108b627184df1e2508a600d8027044b0ad42c68ed68413006c2ac84db0a02050600d814103df009c0f7810d821a3a320f7c02703cb138c26e8e8882830154013814082f3137c7884141814e0f5a070c35706de0142012c01b004e048c080401b80360384012801b04c205041da81048283009400d814105fa098403880a9021600da0a0c01b01c2050400d80830756072400d4141804a050402f817883533af40298e788283006c0a080e181c210ec133414d815636f20a0c025003609840a681411de6020c74c4141829a009400d826101de06a40a6814100360094130810500a6126c73c41a9829a009400d826103d505360d4801b02f2020c72281a9003605340a081790106070673d82ad1896002417741a9803605e404181a905bd06ee26e8e468353006c0a6814102f2020c01281898652126c73f4179804a006c13080ab07a1053621f8441004a006c1308141088a0ca46e6837106ce002461481b100e205046e6801b06e200240128261088a009400d826101522b0c01b81a3039e09020a0c01b000e00341bb801103560cd42ef832b078213d4135814102f201cc13841499b5e0a0c6de414186ee05f4104818112362742095ce5d09ba397a080cdd909ba375205ac4df09c63b2a046c4e31cd502262718f0a8057138c77b401b811a08b4046833f0112006c0c481011d623b5472c8b5b16be00942dc812b18ba00ac771836b1dbe02d401284fb0afe156c0d5814d0282012c2fa8525048e086c27585a3086607ba015c08d0112006c19f81891cb204047588ed5065a00ac76f412b9daa009416b80a30dda348c2de846904520d02080ce59004a156c0068f7f0b0e0b6a044c08d05b20624046833f00360404044823c819b0b5c1b480cc816b06a40dd81c1044a25ca044c1e5055202d426f8089011e086c0e7818302ca1a1c79181a704de09d40a68149006d02d626f8c6d02560da405a86888553137c76041e58056079210bc2d7042d08f600d808d038500ae2bf802b0049079601285b903ca070c1a080f309be2e045bf8efd1d8208cc78241e58386137c77e832d1d81070e26f8ef48203023419f8189001a00942ad8f7f02020b6a0c4c08d03e20234115412b835a059c26f80888163138c74b408d8156006c012812b025e06242bf81ab029a0f0c02580b1011905062bf84fb0356053402581c30bea14a2097c27b1d1104ae055823d00360aa401280cf0312137c0528d0d0256091c1868c4c819f137c0f2402b819e00ac0978140859f138c75242839b82267c6e3423d847a36ea134c4df1d2904b60968cf6845315fc0d5814d009602c4134412f8afe06ac0a685b1009608a4167412d9a4a0ca4695408d828e02340a0410b8356051c4c981430162012c085812d025e0052067c4c7050617d4263829d019d04ae0d58147132602c409542d189be138c73842b589be138c77d40b798ea0b545fd401b816e08b405b801b1dc2009427f84dd1f063b92134c12d0221006e05b833f004a13fc11584df0ab615fc0a68e670aca06ac7bf804b01123bf409e8269035e09bc6c9801b05a102de17380b7015608067208e89040231140048f40840306b44b984dd048e3a3205bc0a905ce02dc05580250402100c11c42018402000c26f8e471aea2f7473e8c4d06be0c9c16b83630da60c0a100c40705f1054e2718e4a821b137c75540b780220be4008800d080e009204fc2011cfd01d62718e54804b01d415a80b7004a027a082cef509ba3bda04fc037092203bc070809e81df390c0298e62813f184c04f843700a63a6c0778e9e813f3be40298ea0804b02dc0128009056a01d409983ad0b2e0044001831f064a054c0d5809f020a01e406c81cf02fe04340c183bf187e3994728830908450b6626f8e66816f0ad403a8025067e002405b41f19dc2137477240b787d20bec1f481f1045602dc78b42b580ea062416c802500120ad403a8133075a165c001831f064a054c0d5809f020a03640bf818305ba0c640548c1b05da108c6b3431981520bb44b942e7847a26a215ac02500ea00441734257864e03fa03ac319004a004403a800904ae07ac0728e431d2239e41568c4881cb014c7318ef91dea31a413b80e509ba060c10d8ef683d707ac6df4257856a01d2086cdb31b96309c1758de280eb043403a8488845b3a14057c4df1d3501d60128003021a11a4004814706320cfc116814300ea077c025812d021609bc1b2824704ae10cc05783bd077f0ccc4b9436586ca11841df822b18b90efe16b822b0e9e3b843f78ee486cb08ac773433f847a374218cc2d9021a0ad424442df888e391a16cc02500120b6405582df189a370c05b8e4685bf0b6405584df1c8236ec05b8c4485b302ac16c81e51d110b6605584df04f713747464241828e)))) (q (q (ReplayFast.packedGroup 6 0x10602080a500c239dc6218475035a1d841728e7c80c300442ef8d0718160e4423a81ad12bd01060308e80807300fc01380ad011600d401f8039008201bc04cc009017901be04c8085013e313409d819700de3a8c32680be813f04ec157825909ba0d8c1b683211d4902665ee84dd010a2f7a020c041001a02940048d02808300e41d38099018201046218e7d035a02040ec80850c26027c3cc879500ae14ba060c04117a902f64e180a5010a0d4a056c2191d35022e01f81ba80c300441c3403f80c200fc0138035014602ac0298d2f0012039201fc03f004e00d40458039017a02b40558bf3014634dc09d800918da06b4068801d06c60db41908efc817b009c05580411d8102b601380ab1e11022e01c808b0156021405184dd004e34ec5fb800918e2096409d836306da0c84780408b815602140138041015901860138291004e02ac26e80851995016e01380ee807f009c05580bc807305b40cc85990676035c01c84f50002083201ac05b006a36ec6438061007e022c0048370811736f46dc80271b7e308c0458dc10b5a37141fe811b1b85022e2818085029100fe0138dbf015200fc6a84061806a016c6dd8049804e00440ba403580b603e401a8ca7009239d40458e8301823a142af828900c23a1a060c0f9006a016c65380491cea022c74180c1024d04b602f810c81832c7c59185b9035e0d9c1948e8d04e63a2c1fe80a903da0c1a045c08b01d23a12045ce8903b2159474583fd01161a7c24b812681171a8c183808b14a9012602d8035194e03e402480c1024f3a1c02f812e8183001c5eb8e830856082c0068c448093016c01a80e91d0a029411d403d84fe35b201ac05b01f2030401a85ad195a06bc2b28ca9065225cc1238cb0806b03042d68563004e016c07c80350aca00f474c8e7909363a4201ec5b9007a07040428188807b3a4c73b80a9014a01242258d06806b03042d6802700b603e40038565007a00d42ef800d0722049c5ed8e9904163122093c5df0722003400882ef06520ac4627403d9d263a540d789eb0d2e3d2c4ca803c818303041a480f9004e016c09681270352126c74c84fb027f3e0c1d2412d810a030402d80f9025a029409f8e7f1a220ab40048c4e827f029409f800909ba343209fc13f055a115a09fc4dd1cf904b60608127869208a2060c05b0182021401383a4823302141ca8cae8183016c03f805b010a02a406084dd007e35d2060c03f1af101fe74a84dd010a3a5a037c2bf08b5016e02d806f01563744144806f00b602ac6e880f9191201fc6e78dd30abe37541b8839b05960fcc7ba83f708f23722037c05b00de03e403f8cb7015632e4053803715e20a2465d8329027d01be03f805b01f201bc05580c1042e00042d68119014604b409383291e36091c77240c180de0004037807f01f2016c055811901820a2410ec009044503062dc812d001a0302096c0a30012053c09641198012046210bc07f0681049e692806d1dbd01be03f805b01f216e4055806f024e317462d8c51146a28c41448c5f06d60904631412780b601bc05580f900fe06b405380a3006e087410b8289024d085e0d6812715e229341fb82171d660ca4212421d9daa3484104c0c50449049e758821d1dc103065af8b5b1d623b8c1b58ede80df016c03780a30022303a037c0ab00fe016c07c80a7014600dc03780c10512017c0f840c1800e03041048af10022049c19483ce84133b7c104820a80df3b540378d2084830ca41968c6480ff016c03f80ab01d232e203fc05b00fe02ac0748dd080ff1594055805b01f201fc07481038006088a03fc10301d201fc0538d83073e3b7c09e826f0b5e088a081c0a7048203a403f8c5d1b0606b41af816706c6040a120c0e917c907161be835e820b2f9c26e8bea80b7009c02d81050156014c662410580b602ac0138cc709ba1434665405b81f2090402d80ab004e014c0428104817f0db44c6405b8156016c01380de80b702ac0e2802700b6029c01f8d9280b7009c122835f06c6016c2868253015a02fc12cc1ad003a27aa129c4dd17ed016e02d82c0848b009c053850d09ba365a120c0270156014c02080a3058908a601380110bbe0cbc1d940f981f208a4720423b80223412114c0f9037706ec0428e4a843302141c041ef9d72137475a40f983de03e4051802707d908261e28cb883df07bc10480ef0156029c6b2803f807e0b02077c0ab01dd082610c81ef83de009c0748e5683df009c1a481ef014e00dc0088a4d1c9e39741fb8ca102370da408d41ef804e002461e41d18036050e1ad80248283096415f410b8146351205bc2891d49009600d8027021a00940a0834900360914012814106920d0400d8a4d028e10540854025804a07bc00d409d89c6350a012c01b004e0274095814106920d0404e8141004a006c01380b702863ad40518d270012000c1208c6117ce073c16a4143804a05041a4801b004e137475c80a31a5600240018241039e074205bc027002202d605182e2813b0b440a0834906820504012809d09be08a400480030482073c27180b70169027604e8025001a001c0088241039e137c19c8663045a138c34b8c751a923d2c2c7409d82820d241a0801b02820d2404e8143041209dc26f823b0012000c027824108d2073c7b0831709c602d47a18c748477137c114c4e30146) (q (ReplayFast.packedGroup 6 0x120c01c804500f61b3c7918043002a01d410884e303c9011602180c28073010c2718ece806b120c0518035008600241a24035806a087c05184830072011403d808909fa077416840898da61a2c0b3807503fd01ee1938483036e0c0c1fb8363068d01d636986a30d160f4c0b2826f03060444089817f019603641f7404580862f4c26e8bd08073010c03a40358906010c2718e72804300bc0188001004207ec01a80a3015632046648ccd043e002404d8c02806b07ec1af8363014602ac6408cb5175e3324193821f0012096c3504021800200d401c8021014602ac02284df071101860048d3c808b087c26f8f09013631b201fcba901362fe2010c039043e00d40178001014602ac7288125015630fc5e78081064e024473284fd09b6158410d8183004100e600080ab09be3c1201ac0310002121c01a821f007200fc1cf850d014602ac0cd813d04de1cd42718d3a807f087c1af836309fe028c0558f83007e01840d68138807f2ee412983ea807313fc0558f83011900d6018835f06c600bc0008413007200d41cf80ab1dfd00d605180ab00f63b0c01a8c6f060602040d68a46807300c4017835f090e00e4004834a8073140c27f838e805f00e4008802f00020c4c07480ed001a00fc10f804500de042c04d82b680df14740a780a300cf138c6a74045802205e410f800d038e004407480a303fe340414785e7117d00fe00880a3029e0ea201cc039014602ac0088c80807300fc000803100720c4c055804501da019c10f806f1e06026c0068c6a80df147405180111a79019e0008313006200e401f80ab008a03b47868eff02960af400881da808b13fc243835f01fa0d8c1bf8333008a087c0b386890c9a3e0c4d9806189c631c2022cf83011100fe0fd8001062600c401c803f01da02ac7328001006200e401f831301da02ac734821f060a00340e38c3f061202041478793117e02ec04b403f83f6121c07e835f06fe0d8c0558e65187e39a418489b3043e0f2a01cc0ab01460692018c039006208e400040318072000401880ad0062018401c800101620114037808b007e138c10783971d5e0f84755403f807e138c10780b6807f0ca401f820f1cfd00fe1cb832712b500c601c8001015200c411a81fc806302a401c8001062600fc050803100ce13f426d807f8aba0432033c0091a1500c6000803900c202a40588067007e01fc01884fd09b615740674031806239ec1bd8c4b038e09e41938081118a093c3c4407f851208d4167403f800200e405480a1007e08d400482a2807f00e405480b10002019c26f803f046a01fa01fc0811cfa0484521803e80cf08d403340b1800202a401c80a1002208d415140a9807202c4022c03900c200040548bdb008a00246248081035a3a6c059c39d03b209f44f54061807201846b140b1815232aa056c0a91956083c0fe409f89be32ba045c20f016101fe2718c4e80df083c033c4e317bd018601c80010152390c11a8152808b02a418a404189be2f7201cc001062600e4053808a8073000405380ab07cd00d65fa83271d85007618e89771319000600e80011b76028c66f80ab1ba20314080401d8002103401380010156037a000c0410012000401c8e41188a01046538e89003a3a0c14b8034803b000401c8e41188a06b46538e8913d61a7c32686990ca20764020801d008a02040018bd6808b01140338115026e03d40598d6c8083000401c801d0082053c0974041800200e400e8e89032209ea01ac0111ce9007601c800104023a12000c039006a000466180a3015631f465c80c5001233046008ca10136087c26e8cbf00fe02f465b4001808200e4051801d000201840018cf7181e001c68a82971a4d01860018d20808300e400e803500c201bc04f8041015a09dc05a804f08d20a4c00480bd809e11a400880c518c209dc14381ee816b00d401c806100de01040568009016a087c04d80c518ca137463040b5818a08f2056c0c50255027e76e8be31cae002462d808101a206b404d869f042a087c32689731db2011420c801f022a17a2037c0a300de0b8a04dc0d1035a3d6a04cc42d02d1018601c8103007200d40558ee7003a3b541118e5900c2002462e406181562f9411180d1035a1a7c4b9864d048e26cc772836900220bda00ec039003a018405380a3043a02642ac8483009e0fd41e784dd1a4d018600e8039006a018405380a3043a026424180e701360024692851d19ed026e0048d2881330024669406181460024696401d8072029c05180ab003a018460e8c0f08923172030c06100ff029c03f804f0906022e11a83d680ff026405a4061815639640d68973048e022a00ec0ab0146029c01c803500c2007461e8c1d181e317463184830a3a0fe42218c5e803b00e401a80a30156018403f801d0132000c12383ff013502661e1806e803b029c05180ab00c202d4001808b025606b4068810512e607bc1eb8243003a120c0f9836301b20dca045c0ab03e101fe05180a70022088c67b8d2919a6147424180fd1a4901be0a7822280c334b47738041818a3bc426e8eec807f06cc1b68046807300fc08c803f004e02b401f80990072022c01f8041010a01fc1568458808300fc01c8071011600d401380411d2231240d4801113a2177c6848391014200dc09d899301e203dc0d689730ec203641a8846903e5) (ReplayFast.packedGroup 6 0x40e0088081020601941b84103804e139c747802709ce00440d5410189be38ba07fc09f1c0102a62b880a881fb138c70640f9804e16ea07bc0ab01eb3804079c4df1c1103c671b8e0b01e2009c26f8e2281e302ac71840ef92ae13ca076c2d3035e0c3a05bc0b71c52009c70d84df1c5501ee2358e04803f01ec00f40e789c637f2072c4cd0b6e0a3200cc18f0602263c00c812881bf00040c780df02fd038e11b827081bf00040be82c703ce06e40a240db831a135c0b840cd819a038a067c0cf18fd035e055809e819b009c0df407d804e033403e8001000a32f426e83ff1981033603e8001019a07a2067c0a31951033600283fe80fb0334065807d18f22bc40508c84819b10e4066407d819601f40088c9080fb033406580cf00fa3252067c0cb019a017c1ac8c98819b009c065819f1925032e04080650041030e0138e04817708fc05d40c180360ffc01240bf80062f2a05ec0ab1c3902ee121815e816702ac5e2405b89ce02042dc80b30692016a05bc0ab1c0502d60558e0e816702046d880651cc102c656b8e04815b0dd40538466815327541d1409f845e009c04f806509c210f474d80b900223e3c1ea80031cfa00241928ea917ba31341fe8185035a127204fc081083502760d689668133139c0408dba812f120c01e40918132095200ac0810029023e102843908a6010a046c4e509410206040808d09c2003c0ca408d89c2139c14d84e10117003c05c4089814602ac69d40818102009c00780888103139c27080a3053500f601e80a301010226270819c810713941d04081814e334a03dc0ab1e7101d609d819680df055c1ed88f2803b0be4132801c80d702846b8406980d20e1467a406981560562031c0ab1c8d01861b48ae70b7900560b984e5002a3762022c4e508ed010601381ea807f1334202403182ba020a017c01b1b5100ae0e88000804b0094000402382ba000200dc01b000100860108023000210046d44023883e000435c4021804e00040918360802b139c06d400180020054091401f9e7639e200ac0150332166417982c703ce080c27984f506860e3200ec3151ae100560008015013e000400a83130056000400a801d003e01041cb8035064e03fc26f8e9b189a02940048d0c803f00c400f802100020054134831309fa0774086401f8042007400a8001003e00fc011802f019d008e0678269064e137c74d8ea905661b343218023084e10cc1248469088500fe000803589be39f2017c43504d1007600a801d00020c4c015c3ff0219008600a800109c6137c7518eab0532391a00fc04100010076000801509be3a6c00889c2802b00540008035005d005600a803100020074010801f072e156405184df09c600ac036804f083211a41a886e30dd21bb47a586b10e4e18cc02282770cc6170c0e785e50b020854109817b02c9007e051803f072e137c271802b003e013c213846906a21b9436b831b00c20c9c1ff8bfa80c3137c729404587fe3c5201fc01109be028c67e4021802a007401880010042120c02780a30073137c271802b87fe3522010c3ff056900760008021003a02ac1cb80a30056137c69b82a9001200e2015c03f000100760108015000200ac05580a3007e0074697800918d206b44b984e3048e3bda00ec0ab003a13f4084822a803b02ac05184df008a09dc5f98ec107123bf4636836d003901167638bf900c23c0c0a08c72807f02ac05184df002234da015c0ab0042000400a8031005600fc0e1402b815615947798299005500fe243805f04a1008600080ab05b1005600a8021000200d626f83ff039900560008015072e00c40108035007e087c051804509be018c03484e307fe002403580cd18e901ae769809b18b101a610f83970146011427183ff1a9e2ef468e827707a61a6c351815080c700040188011043e028c02284e307fe00346a7809b183101161f180f30b72157c26f80450022138c26d84fb07fe3b2c7888b97172a08ca022c3ff1a920a243858d3e807f000401084df0146351c062822c806b000400a83970042028c1ff8035068a00240b584e31caa095c6204035814600441a28000802b0004010801501460c4c26f82091a6500860008021005f02ac26f8cc68043000401080a3015600bc01a82a909be0e241cb8039819a31b201ace51024a0e5c5e7832701fe30fa017c0ab002a070c00040218002005401880f30042028c055802f006a00341cb821f09be00e401f80450d12138c0b38165035a060c10d8c70808b194c79e834d06a2125463680810136011201cc21f00721a242718167035a0ccc02f8c70807300e42dc83970ca63cf41a68351092a0114031805f18da02042718bf680c731ac0408bf0808b01ac03481d709f100e60d78329081e059c0e786890d0e193479e8f2300c6023c63840359a5e2fbc0048c69035a02040598ef4805f00441a54021801a104c10f8001002a02ac7318397187e2f3c04084e31cd6086c0478183039e10240b24015806200040178021090603a401a801501ce00e40518043001201bc04e40398906039c01c80a3008a01ec3518009057e3502022c009177500e624180e701d23b4476482bd0012346a00ac035090603a401c821f008a010c00a807500f6022404d84df175502262718bfe808b087c02180450136137c62b40459da613747664039806a))) (q (q (ReplayFast.packedGroup 6 0x29c0138007001a00546ac835b0049005601384e11b0d003600380a70056139c07540078146009c0068015000e00940264007804e0034051801519be00cc0218469090612146908d2d04ee001c63e82931a4d001e013804309063484242846901ba023c6078287000d0056022801505fe008200ac04500220024019800d004e005c102804307ee10642348483090a000c00a804f18a23adc17a8eba809f009c0278c3103aa3182027c5fd1db20bd476e4045804a009c0544033801a028c0138cf7001230f40088e4f002e37dc0228027040a010c1fb8469090617f472b4017818a0092006c4e7001a00ac0518016801b028c015800d039e139c0288055090603a40218033009e138c0438c38809f028c04d84e3043e33cc02780f080ab003401584e7039e028c0288055019a076401380b7072e0164030804301510186234848506a200cc376863301a10166051809480ab028c02c80f1028e087c019809b09be0252028c02119b6014402a873f0012004405b83911842095c6d2405983421cfc08f89ba801b139c006802b0146014402c8bc30006339a02cc0a300c201645d8811d0d2e3d2c14580f10002013c0368bc708d2120c0338287016d01860518003007d014666d80031781003609184e70056028c006801799ce00246158017002237d200bc017016e120c02180e6802f0da406380e6801b139c00b802b0146003407480b700a2018426f82d50129018607480b7003229342428ceb1c2a022c15d810f00f9003600a8123002a00ac03381a70d2e3d2c34f86a301460304006806119d5003603381a70d2e3d2c051800101e20a2c0068c06818300ac00480610182004461740c180560a2c0788001083208140654061804e06dc1fb8205015100560608067034e1a5c7a5869f1e7a1a8c34c868f004e00545e484e117cd0056051802700c2033c0108cdf05fe0052067c18501aa05da030c0271b4e33b40048c31051603c40008559009e38440308483016d019e13b80cf006600ac051802700ce003c696406781460ffc0078066819f09dc0518081004e139c5f68d2d1bb600240c2809d18cd032e2718e188187009c1bc4007804e001c15c40bb847e090c02540b9864614e41d940b587ba154a01bc037031e04a42ce80e5040d02be26685b6806f00dc1fd859d0519025661b800919e1016602c8ba4811733ac0048c2e810f028c0048cf2806f063401b407980ea381a02cc009176100ce02c8027006501de0ca80b880e7009c760405d80ba008202dc62d069d016605a8e348067389c26f8e3a8063009c0298e04803300c40558019062604b200cc05b003200cc27d8f83077500ce02d8019006213ec02c8f830066003c1c9403387c61374045403180b613ec0188019051204fa018c289015e0c4c01984fb00ee136c7c1800b0aae00c404a818f0626263c039830100f213342a680ee80f3001418082c702ae079a039c3b700e60ebc2a68187076100c627d84db0aae0254005818f000a00c4243835f010e147c0b8800f09ae1074277807880ef016c03b403380b6016403b80590066016c079403380b600cc00c80c280b7020403280d300b60104065833f02c6051a02dc08100ca034c0a680650102035c02d8dae806700cc70040a1847e180a04ac1b9011b062c0a24077815600641448100803313ec7c1801880df23cc18f83df00ed017e0558c32803301bc00c8027015638cc26e8e2e80330064013801b00be16b4018800b0602037c131850f066e0e2a00cc0270036003c013801b00be16b427d808d01b614a42fa8018811b009c00d81bd08be02ec0bf818d01c501be0378032810f063c1d881f909e5020e1d881f709e501e608889b500f209b42ee40798502177416482cd030101be02c800f044600c402f829480670a2405e4031838a004c02c828900de01e405b80830062004c02c81c500f201bc02f84fb1c023e8c01983350a9a0c7c0e483b2806300c405e408380260412037c06f00f3004c0088065051205d2037c01300b2017c144806f09c638ca037c01300b2017c05580fc80b3017c0124051802200fe26f8cf0806f0fec279402d804e03d2000c01300de00dc03c83c7005a00dc08380010b7200fc0ad825e807f01e4037802d06c6041c20a800d000e0164234834f0dc63d24102842f00a20e0c01f8021010630b45e28c8f01da26ca041c06f004e0232037c007002600340418079002200b41b18037020e00042dc842f00b20144098848f070601bc01080a319ce31ec67d8bb304963022041c079002200b41b18037020e00042dc8277085e0164028813108d2123c1c1806f0042028c0b786d1016e033c5db8d310496304203cc415040a0092016c107082a00b41884037806e0162026c08319d900de0438193006d00060008415040a004c01240018002040c20a80271c4e08142718e3c806f105407081f48003040c1e48095082a29340088027009a0424192801302c200dc0008469001a02dc03c84e3014208146794109809a01f41e48095082a29340088027020e0164009800d084e11a401b8001016e01e41cb87010635013600684150ab20fc4026802d867a00b203cce1f186233b41aa8da6809b004c07484150622025402680590a8e01e45268205004a073c1b18469006e004408280b701da0d3c37686330346113a082c01106e1) (ReplayFast.packedGroup 5 0x1ea012c00306e1008e08b813303ce015c2a781b9039605c2004c001000601a2003c00700020022010c00f003700040018154802f000400d818f02fa0c7c2ed83b0802b06f40b84011800200540078003032a055426e80850021005600b800109c2000c03b400f801e139c00a8017800602ac000846a802b000400784e7000602c2007c0010036178c007401180020222007c00109c6000c0078d3b01463a7a007c4e3000600a2004c00300f5001e5a180038002000c007801a8007000400380030102004404f801500e2002400b80650156014c5f78ef9030a024a00bc09f010202ac02040158006004404f84e1000e002400a8001015614f42a181b4802b000404f808103a6017404e818501560faa004c00300221384000809f0156002463640118002000c27080631ccd000e00180f9000d000e0088007002a005c001836d000201e405580751c59000e01280070022008400a8003004e03340118e0904b22f12011c0010156008c12c80be802f001c0088021002a00940018027019a057405b803101660da40d680171365009e0d68027016e0da4561846304de0bc444d811508d2016a013c03b075a01ba012c001015900860078020802f0da43258f490d9e1b8c00b402380020ee2010cda3000202ac0174017860e0f942de40118022008400b8dfe804300441cc80178022001c05580011c2613840394007802e001c27380ab06f1005e0008417000f000400384df01ee38ba00ac015001230b200ac0010012017a003cdf701fe02f4000c0150002001c01384df021a0d6c704401589ce0006000801500420c04012401586b60082000c02106b6008400a80170002008400a801703ea00940138023005a305c20e80fa805b063c00280828047009c0108025031e005400b800f0ab200cc01182e9001605f47d081710aee0fcc04b81f5002a009c28084850079008e0108025002a005c011802c8067063c110828c805b009c0108025031e0054007817100163dcc4c782c7128e079c178803c8047089c05d4017804a063c01b808d02e209740948017015e154a00bc129016a13da00ac0150042009c00a800706b604ba00ac0070046009c04c80f30056002c013807f005600b426f8005002e0a240138bdd189a0c9c0868117031e3a540488f4308d20c0400a83f4805b005c01a402389ce057401584df000e382200bc007002e030c27380f3002f005c0ae81430045005e00b80130055008600380c2802f005c003802c802f009c0038098802b03240f1400d83be07840254007800e003c00380810146009c0068ced000a0ffc171400d8146001c040803f0146001c0028038800f)) (q (ReplayFast.packedGroup 3 0x3a62005c00b0006006400080111a11002e00080030032028c011801500d500162818005064a005a002c0050032000c014800100162d8a014c00900020bac01481b106da0c0c29886cf0c960cc40234029801206c414f4019814a00a200ac00b0032263c00a805709a6036405c4029800602ac123835c8047063c4c782c7004500760128301004d00360138025014200a400e8227001a107200ec0290142000c118829d054e0bc4000801c805300040c781710142263c00682ab0016093400182f10039007e0018001003d0056170818f131e0c041618135002a0a12013c025004e000c01280811685009e00080030102) (ReplayFast.packedGroup 1 0x22000404f80088003001c015815d001e006c00180490001000e00980018042009c00e800d004a007c00080050032000c0058d350146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27147 : (runProg 6 (evenMask 217) (s27147,get4 s27147 0) p27147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h69 h75 h85 h89 h110 h111 h114 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s27147 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5078,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1235 96),Z6004,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2146,Z6892,Z2146,Z2146⟩,⟨(R Z3210 u110 110),(R Z7579 u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z354,Z5304,Z354,Z354⟩,⟨Z1508,Z6206,Z1508,Z1508⟩,⟨Z2338,Z7046,Z2338,Z2338⟩,⟨Z3467,(R Z7696 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u9 Z630 9),Z5534,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6452 u85 85) u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7237 u85 85),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3713,Z7825,Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5746,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1960,(R Z6639 u119 119),Z1960,Z1960⟩,⟨(R Z2997 u114 114),Z7453,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4782⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5160,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1317,Z6052,Z1317,Z1317⟩,⟨(R Z2184 u110 110),Z6946,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7601 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5422,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1548 96),Z6310,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),(R Z7109 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3525,(R Z7717 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z692,Z5574,Z692,Z692⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6498 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2780,Z7257,Z2780,Z2780⟩,Z3813⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5805,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1998,Z6710,Z1998,Z1998⟩,⟨(R Z3047 u115 115),(R Z7484 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4848⟩⟩,⟨⟨⟨Z263,Z5220,Z263,Z263⟩,⟨Z1395,(R Z6088 u119 119),Z1395,Z1395⟩,⟨(R u48 Z2243 48),(R Z6980 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3351,(R (R Z7634 u85 85) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z498,Z5442,Z498,Z498⟩,⟨(R u96 Z1599 96),Z6346,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2461 48),Z7143,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3616,(R Z7750 u119 119),Z3616,Z3616⟩⟩,⟨⟨(R Z747 u11 11),Z5634,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u116 Z1860 116),(R Z6532 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2840,Z7284,Z2840,Z2840⟩,Z3861⟩,⟨⟨Z1141,Z5849,Z1141,Z1141⟩,⟨(R u48 Z2039 48),Z6793,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3121,(R Z7517 u89 89),Z3121,Z3121⟩,Z4903⟩⟩,⟨⟨⟨Z309,Z5267,Z309,Z309⟩,⟨(R u96 Z1445 96),Z6136,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R Z7005 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3432,(R Z7659 u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5480,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),Z6400,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7208,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3660,(R Z7778 u119 119),Z3660,Z3660⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5701,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6584,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2942 u89 89),Z7421,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3881⟩,⟨⟨Z1191,Z5951,Z1191,Z1191⟩,⟨(R u112 Z2076 112),Z6841,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3156,Z7544,Z3156,Z3156⟩,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5093,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u96 Z1244 96),Z6020,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2158,(R Z6905 u85 85),Z2158,Z2158⟩,⟨Z3226,(R (R Z7584 u89 89) u119 119),Z3226,Z3226⟩⟩,⟨⟨Z360,Z5309,Z360,Z360⟩,⟨(R Z1516 u85 85),Z6222,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R (R Z2342 u110 110) u111 111),Z7086,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3495,(R (R Z7701 u89 89) u119 119),Z3495,Z3495⟩⟩,⟨⟨Z648,Z5541,Z648,Z648⟩,⟨Z1749,(R Z6464 u85 85),Z1749,Z1749⟩,⟨Z2750,(R Z7241 u89 89),Z2750,Z2750⟩,⟨Z3735,(R Z7829 u119 119),Z3735,Z3735⟩⟩,⟨⟨(R Z1015 u52 52),Z5751,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1971 u110 110),Z6652,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3005,Z7459,Z3005,Z3005⟩,Z4802⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5184,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1352,(R Z6060 u89 89),Z1352,Z1352⟩,⟨(R Z2211 u11 11),Z6957,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7605,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5430,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1558 96),Z6321,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R Z7120 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3540,(R (R Z7727 u89 89) u119 119),Z3540,Z3540⟩⟩,⟨⟨Z697,Z5582,Z697,Z697⟩,⟨Z1833,(R Z6504 u89 89),Z1833,Z1833⟩,⟨(R Z2785 u114 114),Z7262,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3824⟩,⟨⟨Z1095,Z5813,Z1095,Z1095⟩,⟨Z2007,Z6724,Z2007,Z2007⟩,⟨(R Z3073 u52 52),Z7494,(R Z3073 u52 52),(R Z3073 u52 52)⟩,Z4855⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5227,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1408 u89 89),Z6100,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2253 48),(R Z6985 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,(R (R Z7640 u85 85) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u66 Z502 66),Z5459,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u96 Z1605 96),(R Z6360 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2466 48),Z7155,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3620,Z7760,Z3620,Z3620⟩⟩,⟨⟨(R Z774 u111 111),Z5652,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1871,Z6544,Z1871,Z1871⟩,⟨(R Z2865 u52 52),(R Z7288 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3868⟩,⟨⟨(R Z1145 u85 85),Z5864,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2047 48),Z6809,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3133,Z7522,Z3133,Z3133⟩,Z4932⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5273,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z6174,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,Z7009,Z2295,Z2295⟩,⟨Z3437,(R Z7670 u85 85),Z3437,Z3437⟩⟩,⟨⟨(R Z590 u11 11),Z5493,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1649 96),Z6412,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 Z2671 116),(R Z7216 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3666,(R Z7791 u119 119),Z3666,Z3666⟩⟩,⟨⟨Z920,Z5712,Z920,Z920⟩,⟨Z1931,(R Z6588 u119 119),Z1931,Z1931⟩,⟨Z2962,(R (R Z7430 u85 85) u119 119),Z2962,Z2962⟩,Z3886⟩,⟨⟨(R Z1199 u119 119),Z5958,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2110,Z6853,Z2110,Z2110⟩,⟨Z3165,Z7551,Z3165,Z3165⟩,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5105,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u9 Z1260 9),Z6030,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2165,Z6909,Z2165,Z2165⟩,⟨Z3236,Z7588,Z3236,Z3236⟩⟩,⟨⟨Z378,Z5353,Z378,Z378⟩,⟨(R u32 Z1522 32),Z6230,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2346 u110 110),Z7097,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3505,(R Z7705 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5557,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6480 u85 85) u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7246 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3758,(R Z7844 u119 119),Z3758,Z3758⟩⟩,⟨⟨Z1021,Z5773,Z1021,Z1021⟩,⟨Z1977,Z6688,Z1977,Z1977⟩,⟨Z3018,Z7469,Z3018,Z3018⟩,Z4808⟩⟩,⟨⟨⟨Z184,Z5192,Z184,Z184⟩,⟨(R Z1356 u89 89),Z6065,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u75 Z2224 75),Z6962,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3326,Z7615,Z3326,Z3326⟩⟩,⟨⟨(R u9 Z463 9),Z5434,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1573 32),Z6330,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),(R Z7126 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3559,Z7734,Z3559,Z3559⟩⟩,⟨⟨(R Z720 u110 110),Z5586,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1844 u52 52),(R Z6516 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 Z2794 51),Z7267,(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3828⟩,⟨⟨Z1105,Z5825,Z1105,Z1105⟩,⟨(R Z2025 u111 111),Z6751,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u116 Z3080 116),(R Z7503 u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4861⟩⟩,⟨⟨⟨Z289,Z5237,Z289,Z289⟩,⟨(R u32 Z1424 32),Z6112,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),Z6992,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3384,(R Z7645 u85 85),Z3384,Z3384⟩⟩,⟨⟨(R Z508 u73 73),Z5464,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1628 32),Z6374,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),(R Z7191 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3639,Z7767,Z3639,Z3639⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5671,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6560,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2885 116),(R Z7400 u89 89),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z3873⟩,⟨⟨Z1149,Z5870,Z1149,Z1149⟩,⟨(R u112 Z2061 112),(R (R Z6825 u85 85) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3145,Z7532,Z3145,Z3145⟩,Z4959⟩⟩,⟨⟨⟨Z336,Z5283,Z336,Z336⟩,⟨Z1480,Z6184,Z1480,Z1480⟩,⟨Z2308,Z7020,Z2308,Z2308⟩,⟨Z3455,(R (R Z7683 u85 85) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z617,Z5505,Z617,Z617⟩,⟨(R u96 Z1653 96),Z6424,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7223 u119 119),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3675,Z7796,Z3675,Z3675⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5727,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1946,Z6612,Z1946,Z1946⟩,⟨Z2978,(R Z7437 u89 89),Z2978,Z2978⟩,Z4753⟩,⟨⟨(R u32 Z1210 32),Z5964,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6864,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3189,(R Z7563 u119 119),Z3189,Z3189⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨Z158,Z5139,Z158,Z158⟩,⟨Z1312,Z6042,Z1312,Z1312⟩,⟨Z2172,Z6915,Z2172,Z2172⟩,⟨(R (R Z3262 u111 111) u119 119),Z7595,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z401,Z5375,Z401,Z401⟩,⟨(R u32 Z1534 32),(R Z6302 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),Z7102,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3519,(R Z7713 u89 89),Z3519,Z3519⟩⟩,⟨⟨Z677,Z5564,Z677,Z677⟩,⟨(R u51 Z1773 51),(R Z6492 u85 85),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2768,(R Z7253 u119 119),Z2768,Z2768⟩,Z3762⟩,⟨⟨(R u116 Z1025 116),Z5798,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1992,(R Z6696 u119 119),Z1992,Z1992⟩,⟨Z3035,Z7473,Z3035,Z3035⟩,Z4825⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5209,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1360,Z6074,Z1360,Z1360⟩,⟨(R u75 Z2231 75),Z6969,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3335,(R Z7628 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z475,Z5438,Z475,Z475⟩,⟨(R u32 Z1578 32),(R Z6335 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),Z7138,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3589,Z7739,Z3589,Z3589⟩⟩,⟨⟨Z738,Z5607,Z738,Z738⟩,⟨(R u116 Z1852 116),(R Z6524 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u51 Z2804 51),Z7275,(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3854⟩,⟨⟨Z1134,Z5833,Z1134,Z1134⟩,⟨Z2030,Z6757,Z2030,Z2030⟩,⟨Z3105,(R Z7512 u89 89),Z3105,Z3105⟩,Z4867⟩⟩,⟨⟨⟨Z293,Z5259,Z293,Z293⟩,⟨(R u32 Z1431 32),(R Z6124 u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),Z6999,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3394,(R Z7653 u85 85),Z3394,Z3394⟩⟩,⟨⟨(R u75 Z557 75),Z5476,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1640 32),(R Z6388 u119 119),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2515 113),Z7200,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3647,Z7773,Z3647,Z3647⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5684,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1911,Z6572,Z1911,Z1911⟩,⟨(R u113 Z2927 113),Z7414,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3877⟩,⟨⟨Z1164,Z5887,Z1164,Z1164⟩,⟨(R u112 Z2070 112),(R Z6831 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3152,Z7537,Z3152,Z3152⟩,Z5001⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5291,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1485,Z6194,Z1485,Z1485⟩,⟨Z2314,Z7040,Z2314,Z2314⟩,⟨Z3462,(R Z7690 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z622,Z5518,Z622,Z622⟩,⟨(R u96 Z1657 96),Z6440,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7231 u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3684,Z7802,Z3684,Z3684⟩⟩,⟨⟨Z967,Z5733,Z967,Z967⟩,⟨Z1953,Z6628,Z1953,Z1953⟩,⟨Z2991,(R Z7442 u89 89),Z2991,Z2991⟩,Z4773⟩,⟨⟨(R u32 Z1219 32),(R Z5986 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2138,Z6868,Z2138,Z2138⟩,⟨(R Z3205 u110 110),(R Z7571 u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5083,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u96 Z1236 96),Z6012,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2150,Z6894,Z2150,Z2150⟩,⟨Z3211,(R Z7580 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z356,Z5305,Z356,Z356⟩,⟨(R (R Z1513 u85 85) u89 89),Z6208,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2339,Z7051,Z2339,Z2339⟩,⟨Z3488,(R Z7697 u89 89),Z3488,Z3488⟩⟩,⟨⟨(R u9 Z631 9),Z5537,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6456 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2734,(R Z7238 u89 89),Z2734,Z2734⟩,⟨Z3715,Z7826,Z3715,Z3715⟩⟩,⟨⟨Z989,Z5748,Z989,Z989⟩,⟨Z1962,(R Z6640 u119 119),Z1962,Z1962⟩,⟨(R Z2998 u114 114),Z7454,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4783⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5164,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1325,(R Z6054 u85 85),Z1325,Z1325⟩,⟨(R Z2185 u110 110),(R Z6948 u89 89),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7602,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5423,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1549 96),Z6314,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),(R Z7111 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3528,(R (R Z7723 u89 89) u119 119),Z3528,Z3528⟩⟩,⟨⟨Z693,Z5576,Z693,Z693⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6499 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z2781 u114 114),Z7258,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3816⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5807,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1999,Z6712,Z1999,Z1999⟩,⟨(R Z3049 u115 115),(R Z7490 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4850⟩⟩,⟨⟨⟨Z267,Z5221,Z267,Z267⟩,⟨(R u75 Z1403 75),Z6092,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2247 48),(R Z6982 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3352,(R (R Z7636 u85 85) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u66 Z499 66),Z5453,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u96 Z1600 96),Z6348,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2462 48),Z7144,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3617,Z7751,Z3617,Z3617⟩⟩,⟨⟨Z748,Z5636,Z748,Z748⟩,⟨(R u116 Z1863 116),Z6536,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2843,Z7285,Z2843,Z2843⟩,Z3862⟩,⟨⟨(R Z1142 u85 85),Z5852,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2041 48),(R Z6806 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7518 u89 89) u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4911⟩⟩,⟨⟨⟨Z310,Z5269,Z310,Z310⟩,⟨(R u96 Z1446 96),Z6150,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),Z7006,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,(R Z7660 u85 85),Z3433,Z3433⟩⟩,⟨⟨Z565,Z5484,Z565,Z565⟩,⟨(R u96 Z1646 96),(R Z6402 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7210,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3661,Z7779,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5704,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1924,(R Z6585 u119 119),Z1924,Z1924⟩,⟨Z2946,(R (R Z7423 u85 85) u89 89),Z2946,Z2946⟩,Z3882⟩,⟨⟨(R Z1195 u85 85),Z5954,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2083,Z6848,Z2083,Z2083⟩,⟨Z3157,Z7547,Z3157,Z3157⟩,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5097,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u96 Z1245 96),Z6022,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2159,(R Z6906 u89 89),Z2159,Z2159⟩,⟨Z3228,(R Z7585 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z366,Z5312,Z366,Z366⟩,⟨(R (R Z1517 u85 85) u89 89),Z6224,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7088,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3496,(R Z7702 u89 89),Z3496,Z3496⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5543,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u66 Z1751 66),(R Z6466 u85 85),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨Z2754,(R Z7243 u89 89),Z2754,Z2754⟩,⟨Z3738,Z7830,Z3738,Z3738⟩⟩,⟨⟨Z1016,Z5752,Z1016,Z1016⟩,⟨(R Z1972 u110 110),(R Z6676 u119 119),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3006,Z7461,Z3006,Z3006⟩,Z4803⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5185,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1353,Z6062,Z1353,Z1353⟩,⟨Z2217,(R Z6959 u85 85),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7608 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5431,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1559 96),Z6322,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),(R Z7121 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3553,(R (R Z7728 u89 89) u119 119),Z3553,Z3553⟩⟩,⟨⟨Z702,Z5583,Z702,Z702⟩,⟨(R Z1839 u52 52),(R Z6506 u89 89),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2786 u114 114),Z7263,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3825⟩,⟨⟨Z1099,Z5814,Z1099,Z1099⟩,⟨Z2010,(R Z6727 u119 119),Z2010,Z2010⟩,⟨Z3075,(R Z7497 u119 119),Z3075,Z3075⟩,Z4857⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5231,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u32 Z1418 32),Z6102,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2254 48),(R Z6987 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R (R Z7641 u85 85) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u66 Z503 66),Z5460,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u96 Z1606 96),Z6364,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),Z7156,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3632,(R Z7764 u119 119),Z3632,Z3632⟩⟩,⟨⟨Z777,Z5658,Z777,Z777⟩,⟨Z1873,Z6552,Z1873,Z1873⟩,⟨(R Z2866 u52 52),(R Z7289 u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3870⟩,⟨⟨(R Z1146 u85 85),Z5865,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2048 48),Z6811,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3134,Z7524,Z3134,Z3134⟩,Z4953⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5274,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z6178,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2300,Z7017,Z2300,Z2300⟩,⟨Z3451,(R Z7671 u85 85),Z3451,Z3451⟩⟩,⟨⟨Z591,Z5499,Z591,Z591⟩,⟨(R u96 Z1650 96),Z6416,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 Z2672 116),Z7217,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3668,(R Z7792 u119 119),Z3668,Z3668⟩⟩,⟨⟨(R u66 Z921 66),Z5720,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1934,Z6596,Z1934,Z1934⟩,⟨Z2965,(R Z7434 u89 89),Z2965,Z2965⟩,Z4736⟩,⟨⟨(R u32 Z1203 32),Z5960,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2115,Z6854,Z2115,Z2115⟩,⟨Z3181,(R Z7557 u119 119),Z3181,Z3181⟩,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5114,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z1276 u17 17) u57 57),Z6032,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2166,Z6910,Z2166,Z2166⟩,⟨(R (R Z3258 u111 111) u119 119),Z7590,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z379,Z5362,Z379,Z379⟩,⟨(R u32 Z1531 32),Z6232,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),Z7098,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3510,(R Z7707 u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5558,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1765,(R Z6484 u85 85),Z1765,Z1765⟩,⟨Z2762,(R Z7247 u89 89),Z2762,Z2762⟩,⟨Z3759,(R Z7849 u119 119),Z3759,Z3759⟩⟩,⟨⟨(R u116 Z1022 116),Z5785,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1988,(R Z6692 u119 119),Z1988,Z1988⟩,⟨Z3026,(R Z7470 u119 119),Z3026,Z3026⟩,Z4811⟩⟩,⟨⟨⟨Z185,Z5198,Z185,Z185⟩,⟨(R Z1357 u89 89),Z6066,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u75 Z2225 75),Z6964,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3328,Z7616,Z3328,Z3328⟩⟩,⟨⟨(R u9 Z469 9),Z5435,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1574 32),Z6332,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),Z7128,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3560,Z7736,Z3560,Z3560⟩⟩,⟨⟨(R Z721 u110 110),Z5597,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1845,(R (R Z6517 u89 89) u119 119),Z1845,Z1845⟩,⟨Z2795,(R Z7268 u119 119),Z2795,Z2795⟩,Z3829⟩,⟨⟨Z1114,Z5827,Z1114,Z1114⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6752 u85 85),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u116 Z3086 116),(R Z7505 u85 85),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4863⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5242,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u32 Z1425 32),Z6114,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z6994,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3388,(R (R Z7648 u85 85) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u75 Z544 75),Z5468,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1629 32),Z6376,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),Z7193,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3641,Z7768,Z3641,Z3641⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5678,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1899,Z6564,Z1899,Z1899⟩,⟨(R Z2890 u119 119),Z7404,(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3874⟩,⟨⟨Z1160,Z5871,Z1160,Z1160⟩,⟨(R u112 Z2064 112),(R Z6827 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3147,Z7534,Z3147,Z3147⟩,Z4961⟩⟩,⟨⟨⟨Z346,Z5287,Z346,Z346⟩,⟨Z1482,(R Z6186 u85 85),Z1482,Z1482⟩,⟨Z2309,Z7021,Z2309,Z2309⟩,⟨Z3456,(R Z7685 u85 85),Z3456,Z3456⟩⟩,⟨⟨Z618,Z5508,Z618,Z618⟩,⟨(R u96 Z1654 96),Z6432,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7225,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3677,Z7798,Z3677,Z3677⟩⟩,⟨⟨Z936,Z5728,Z936,Z936⟩,⟨Z1948,(R Z6616 u119 119),Z1948,Z1948⟩,⟨Z2984,(R Z7439 u89 89),Z2984,Z2984⟩,Z4757⟩,⟨⟨(R u32 Z1215 32),Z5970,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6865 u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3191,(R (R Z7567 u85 85) u89 89),Z3191,Z3191⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨Z159,Z5143,Z159,Z159⟩,⟨Z1314,Z6046,Z1314,Z1314⟩,⟨Z2176,(R Z6934 u85 85),Z2176,Z2176⟩,⟨Z3264,Z7597,Z3264,Z3264⟩⟩,⟨⟨Z403,Z5414,Z403,Z403⟩,⟨(R u32 Z1535 32),(R Z6304 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),(R Z7103 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3521,(R (R Z7714 u89 89) u119 119),Z3521,Z3521⟩⟩,⟨⟨Z678,Z5565,Z678,Z678⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6494 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2774,Z7254,Z2774,Z2774⟩,Z3763⟩,⟨⟨(R u116 Z1031 116),Z5799,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1993,(R Z6700 u119 119),Z1993,Z1993⟩,⟨Z3041,(R Z7479 u119 119),Z3041,Z3041⟩,Z4827⟩⟩,⟨⟨⟨Z247,Z5211,Z247,Z247⟩,⟨Z1375,Z6076,Z1375,Z1375⟩,⟨(R u75 Z2235 75),(R (R Z6971 u85 85) u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3337,(R Z7629 u119 119),Z3337,Z3337⟩⟩,⟨⟨Z478,Z5439,Z478,Z478⟩,⟨(R u32 Z1580 32),(R Z6336 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2456 48),Z7140,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3613,Z7740,Z3613,Z3613⟩⟩,⟨⟨Z739,Z5610,Z739,Z739⟩,⟨(R u116 Z1854 116),(R Z6526 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u51 Z2805 51),Z7276,(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3858⟩,⟨⟨Z1137,Z5836,Z1137,Z1137⟩,⟨(R u48 Z2032 48),Z6761,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3108,(R Z7513 u89 89),Z3108,Z3108⟩,Z4875⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5263,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1432 32),(R Z6126 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),Z7001,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3395,(R Z7655 u85 85),Z3395,Z3395⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5477,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1642 32),Z6392,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z7202,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3649,Z7774,Z3649,Z3649⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5686,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6573,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2930 113),Z7415,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3878⟩,⟨⟨Z1167,Z5895,Z1167,Z1167⟩,⟨(R u112 Z2071 112),(R Z6832 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3153,Z7538,Z3153,Z3153⟩,Z5007⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5293,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1486,Z6196,Z1486,Z1486⟩,⟨Z2315,(R Z7041 u85 85),Z2315,Z2315⟩,⟨Z3463,(R Z7692 u89 89),Z3463,Z3463⟩⟩,⟨⟨(R u9 Z624 9),Z5520,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1658 96),Z6444,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2712 113),(R Z7233 u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3697,(R Z7813 u119 119),Z3697,Z3697⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5743,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1954,Z6634,Z1954,Z1954⟩,⟨(R Z2993 u114 114),(R Z7443 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4774⟩,⟨⟨(R u32 Z1221 32),Z5998,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2141,(R Z6879 u119 119),Z2141,Z2141⟩,⟨Z3206,(R Z7573 u85 85),Z3206,Z3206⟩,Z5069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5089,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u96 Z1238 96),(R Z6014 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2153,Z6903,Z2153,Z2153⟩,⟨Z3222,(R Z7581 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z357,Z5306,Z357,Z357⟩,⟨(R (R Z1514 u85 85) u89 89),Z6216,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2340,Z7069,Z2340,Z2340⟩,⟨Z3489,(R Z7698 u89 89),Z3489,Z3489⟩⟩,⟨⟨Z634,Z5538,Z634,Z634⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6458 u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2748,(R Z7239 u89 89),Z2748,Z2748⟩,⟨Z3716,(R Z7827 u119 119),Z3716,Z3716⟩⟩,⟨⟨Z992,Z5749,Z992,Z992⟩,⟨Z1966,Z6644,Z1966,Z1966⟩,⟨Z2999,Z7456,Z2999,Z2999⟩,Z4789⟩⟩,⟨⟨⟨(R u66 Z178 66),Z5177,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1327,(R Z6056 u85 85),Z1327,Z1327⟩,⟨(R Z2188 u110 110),Z6950,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7603,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5427,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1556 96),Z6318,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R Z7118 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3531,(R Z7725 u89 89),Z3531,Z3531⟩⟩,⟨⟨Z694,Z5579,Z694,Z694⟩,⟨Z1818,(R Z6500 u89 89),Z1818,Z1818⟩,⟨(R Z2782 u114 114),Z7260,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3817⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5809,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2001,Z6718,Z2001,Z2001⟩,⟨(R Z3050 u115 115),Z7491,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4852⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5224,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1404,Z6094,Z1404,Z1404⟩,⟨(R u48 Z2248 48),(R Z6983 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3357,(R (R Z7638 u85 85) u89 89),Z3357,Z3357⟩⟩,⟨⟨(R u66 Z500 66),Z5454,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u96 Z1602 96),(R Z6356 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2463 48),Z7145,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3618,Z7752,Z3618,Z3618⟩⟩,⟨⟨(R Z749 u11 11),Z5645,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u116 Z1864 116),Z6540,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2861 u52 52),Z7286,(R Z2861 u52 52),(R Z2861 u52 52)⟩,Z3863⟩,⟨⟨(R Z1143 u85 85),Z5859,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2044 48),(R Z6807 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7519 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4916⟩⟩,⟨⟨⟨Z320,Z5270,Z320,Z320⟩,⟨(R u96 Z1450 96),(R Z6156 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),Z7007,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R Z7668 u85 85),Z3434,Z3434⟩⟩,⟨⟨Z585,Z5486,Z585,Z585⟩,⟨(R u96 Z1647 96),(R Z6404 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7211 u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3663,Z7780,Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5706,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1927,(R Z6586 u119 119),Z1927,Z1927⟩,⟨Z2958,(R Z7427 u85 85),Z2958,Z2958⟩,Z3884⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5955,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u9 Z2090 9),Z6849,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3158,(R Z7548 u119 119),Z3158,Z3158⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5100,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u96 Z1247 96),Z6024,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2162,Z6907,Z2162,Z2162⟩,⟨Z3234,(R Z7586 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z375,Z5314,Z375,Z375⟩,⟨(R (R Z1518 u85 85) u89 89),Z6226,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7091 u119 119),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3498,(R Z7703 u89 89),Z3498,Z3498⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5550,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u66 Z1753 66),(R Z6468 u85 85),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7244 u89 89) u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3741,Z7831,Z3741,Z3741⟩⟩,⟨⟨Z1017,Z5757,Z1017,Z1017⟩,⟨(R Z1974 u110 110),Z6680,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u51 Z3008 51),(R Z7464 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4804⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5186,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R Z1354 u89 89),Z6063,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2218,(R Z6960 u89 89),Z2218,Z2218⟩,⟨Z3318,Z7613,Z3318,Z3318⟩⟩,⟨⟨Z459,Z5432,Z459,Z459⟩,⟨(R u96 Z1560 96),Z6323,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),(R Z7123 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3555,(R (R Z7729 u89 89) u119 119),Z3555,Z3555⟩⟩,⟨⟨Z703,Z5584,Z703,Z703⟩,⟨Z1840,(R Z6508 u89 89),Z1840,Z1840⟩,⟨(R u51 Z2792 51),Z7264,(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3826⟩,⟨⟨Z1101,Z5815,Z1101,Z1101⟩,⟨Z2016,(R Z6737 u89 89),Z2016,Z2016⟩,⟨(R Z3077 u52 52),Z7499,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4858⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5233,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u32 Z1419 32),Z6104,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),(R (R Z6988 u89 89) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3378,(R (R Z7642 u85 85) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z504,Z5462,Z504,Z504⟩,⟨(R u96 Z1607 96),Z6368,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),Z7157,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3633,(R Z7765 u119 119),Z3633,Z3633⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5661,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6554 u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2878 116),Z7290,(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z3871⟩,⟨⟨Z1147,Z5866,Z1147,Z1147⟩,⟨(R u48 Z2050 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3139,Z7529,Z3139,Z3139⟩,Z4955⟩⟩,⟨⟨⟨Z334,Z5275,Z334,Z334⟩,⟨(R u96 Z1458 96),Z6180,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2303,(R Z7018 u119 119),Z2303,Z2303⟩,⟨Z3452,(R Z7672 u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u75 Z593 75),Z5501,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1651 96),Z6420,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 Z2673 116),Z7218,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3670,(R Z7793 u119 119),Z3670,Z3670⟩⟩,⟨⟨(R u66 Z923 66),Z5721,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1943,Z6600,Z1943,Z1943⟩,⟨Z2973,(R Z7435 u89 89),Z2973,Z2973⟩,Z4740⟩,⟨⟨(R u32 Z1206 32),Z5962,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2121,Z6855,Z2121,Z2121⟩,⟨Z3182,Z7559,Z3182,Z3182⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5117,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1307,Z6034,Z1307,Z1307⟩,⟨Z2170,Z6912,Z2170,Z2170⟩,⟨(R Z3259 u119 119),Z7592,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z380,Z5368,Z380,Z380⟩,⟨(R u32 Z1532 32),Z6294,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),Z7099,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3514,(R (R Z7708 u89 89) u119 119),Z3514,Z3514⟩⟩,⟨⟨Z671,Z5561,Z671,Z671⟩,⟨Z1770,(R Z6488 u85 85),Z1770,Z1770⟩,⟨Z2763,Z7248,Z2763,Z2763⟩,⟨Z3760,(R Z7851 u119 119),Z3760,Z3760⟩⟩,⟨⟨Z1023,Z5788,Z1023,Z1023⟩,⟨Z1989,(R Z6693 u119 119),Z1989,Z1989⟩,⟨Z3031,Z7471,Z3031,Z3031⟩,Z4812⟩⟩,⟨⟨⟨Z186,Z5203,Z186,Z186⟩,⟨(R Z1358 u89 89),Z6067,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2229,Z6966,Z2229,Z2229⟩,⟨Z3331,Z7617,Z3331,Z3331⟩⟩,⟨⟨Z471,Z5436,Z471,Z471⟩,⟨(R u32 Z1575 32),(R Z6333 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),Z7130,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3575,(R Z7737 u119 119),Z3575,Z3575⟩⟩,⟨⟨(R Z723 u110 110),Z5603,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u116 Z1847 116),(R (R Z6519 u89 89) u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2796,Z7273,Z2796,Z2796⟩,Z3830⟩,⟨⟨Z1119,Z5830,Z1119,Z1119⟩,⟨(R (R Z2028 u111 111) u119 119),Z6755,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u116 Z3092 116),(R (R Z7508 u85 85) u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4865⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5248,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u32 Z1426 32),Z6116,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z6996,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3392,(R Z7650 u85 85),Z3392,Z3392⟩⟩,⟨⟨(R u75 Z545 75),Z5474,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1632 32),Z6384,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2485 112),Z7195,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3642,Z7769,Z3642,Z3642⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5679,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1900,Z6568,Z1900,Z1900⟩,⟨(R u113 Z2921 113),(R Z7407 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3875⟩,⟨⟨Z1161,Z5872,Z1161,Z1161⟩,⟨(R u112 Z2065 112),(R Z6829 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3150,(R Z7535 u119 119),Z3150,Z3150⟩,Z4981⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5288,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1483,(R Z6188 u85 85),Z1483,Z1483⟩,⟨Z2312,(R Z7032 u119 119),Z2312,Z2312⟩,⟨Z3458,(R Z7688 u89 89),Z3458,Z3458⟩⟩,⟨⟨(R u9 Z619 9),Z5511,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1655 96),(R Z6434 u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7227 u85 85) u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3679,(R Z7799 u119 119),Z3679,Z3679⟩⟩,⟨⟨(R u51 Z943 51),Z5730,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1950,Z6620,Z1950,Z1950⟩,⟨Z2985,(R (R Z7440 u89 89) u119 119),Z2985,Z2985⟩,Z4758⟩,⟨⟨(R u32 Z1216 32),Z5974,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6866,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3193,(R Z7568 u85 85),Z3193,Z3193⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨Z160,Z5146,Z160,Z160⟩,⟨Z1315,Z6048,Z1315,Z1315⟩,⟨Z2182,Z6937,Z2182,Z2182⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7598,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z404,Z5417,Z404,Z404⟩,⟨(R u96 Z1546 96),(R Z6306 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z7105,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3522,(R Z7715 u89 89),Z3522,Z3522⟩⟩,⟨⟨Z679,Z5569,Z679,Z679⟩,⟨Z1796,(R Z6496 u89 89),Z1796,Z1796⟩,⟨Z2775,Z7255,Z2775,Z2775⟩,Z3764⟩,⟨⟨Z1036,Z5800,Z1036,Z1036⟩,⟨Z1996,Z6704,Z1996,Z1996⟩,⟨Z3044,Z7482,Z3044,Z3044⟩,Z4828⟩⟩,⟨⟨⟨Z261,Z5214,Z261,Z261⟩,⟨(R Z1385 u11 11),Z6084,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2236 u111 111),(R Z6973 u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3339,Z7632,Z3339,Z3339⟩⟩,⟨⟨(R u66 Z496 66),Z5440,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R u32 Z1581 32),Z6338,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R Z7141 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3614,Z7741,Z3614,Z3614⟩⟩,⟨⟨Z740,Z5618,Z740,Z740⟩,⟨(R u116 Z1856 116),(R Z6528 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2807,Z7277,Z2807,Z2807⟩,Z3859⟩,⟨⟨Z1139,Z5837,Z1139,Z1139⟩,⟨(R u48 Z2035 48),Z6762,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3109,(R Z7514 u89 89),Z3109,Z3109⟩,Z4888⟩⟩,⟨⟨⟨Z300,Z5264,Z300,Z300⟩,⟨(R u96 Z1440 96),Z6132,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),Z7002,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,(R (R Z7656 u85 85) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5478,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1643 96),Z6396,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7204 u89 89),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3654,Z7775,Z3654,Z3654⟩⟩,⟨⟨Z883,Z5692,Z883,Z883⟩,⟨(R (R Z1920 u69 69) u97 97),Z6574,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2933 113),Z7416,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3879⟩,⟨⟨Z1173,Z5934,Z1173,Z1173⟩,⟨(R u112 Z2073 112),(R (R Z6835 u89 89) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3154,Z7539,Z3154,Z3154⟩,Z5010⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5298,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1489,Z6198,Z1489,Z1489⟩,⟨Z2318,Z7044,Z2318,Z2318⟩,⟨Z3464,(R (R Z7693 u89 89) u119 119),Z3464,Z3464⟩⟩,⟨⟨(R u9 Z625 9),Z5526,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1712,Z6448,Z1712,Z1712⟩,⟨(R u113 Z2713 113),(R (R Z7234 u85 85) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3708,(R Z7823 u119 119),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5744,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1956,Z6636,Z1956,Z1956⟩,⟨(R Z2994 u114 114),Z7444,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4775⟩,⟨⟨(R u96 Z1229 96),Z6000,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2144,Z6881,Z2144,Z2144⟩,⟨(R Z3207 u110 110),(R Z7576 u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z5071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5092,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u96 Z1242 96),(R Z6016 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2156,Z6904,Z2156,Z2156⟩,⟨Z3225,(R Z7583 u89 89),Z3225,Z3225⟩⟩,⟨⟨Z359,Z5308,Z359,Z359⟩,⟨(R Z1515 u89 89),(R Z6220 u119 119),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2341,(R Z7084 u89 89),Z2341,Z2341⟩,⟨Z3491,(R Z7700 u89 89),Z3491,Z3491⟩⟩,⟨⟨(R u9 Z637 9),Z5540,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6460 u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2749,(R Z7240 u89 89),Z2749,Z2749⟩,⟨Z3733,(R Z7828 u119 119),Z3733,Z3733⟩⟩,⟨⟨(R Z1014 u52 52),Z5750,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1969,Z6648,Z1969,Z1969⟩,⟨(R u51 Z3004 51),(R Z7457 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4800⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5183,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1351,(R Z6058 u89 89),Z1351,Z1351⟩,⟨Z2189,Z6952,Z2189,Z2189⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7604,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5429,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1557 96),Z6320,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R Z7119 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3533,(R Z7726 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z695,Z5580,Z695,Z695⟩,⟨Z1822,(R Z6502 u89 89),Z1822,Z1822⟩,⟨(R Z2783 u114 114),(R Z7261 u119 119),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3823⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5812,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2004,(R Z6720 u89 89),Z2004,Z2004⟩,⟨(R Z3051 u115 115),Z7492,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5225,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u75 Z1406 75),Z6096,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2249 48),(R Z6984 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3359,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z501,Z5455,Z501,Z501⟩,⟨(R u96 Z1603 96),(R Z6358 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2465 48),(R Z7154 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3619,Z7753,Z3619,Z3619⟩⟩,⟨⟨(R u75 Z761 75),Z5649,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1866,Z6542,Z1866,Z1866⟩,⟨Z2864,(R Z7287 u119 119),Z2864,Z2864⟩,Z3866⟩,⟨⟨(R Z1144 u85 85),Z5862,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2045 48),Z6808,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3132,(R Z7520 u89 89),Z3132,Z3132⟩,Z4927⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5272,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z6160,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),Z7008,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3436,(R (R Z7669 u85 85) u119 119),Z3436,Z3436⟩⟩,⟨⟨(R Z588 u11 11),Z5487,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1648 96),(R Z6408 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7215 u85 85),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3665,Z7781,Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5707,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1930,(R Z6587 u119 119),Z1930,Z1930⟩,⟨Z2959,(R Z7429 u85 85),Z2959,Z2959⟩,Z3885⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5956,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6852 u119 119),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3163,Z7550,Z3163,Z3163⟩,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5101,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u9 Z1257 9),Z6026,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2164,Z6908,Z2164,Z2164⟩,⟨Z3235,(R Z7587 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z377,Z5342,Z377,Z377⟩,⟨Z1519,Z6228,Z1519,Z1519⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7096 u89 89),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3500,(R Z7704 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R Z667 u73 73),Z5554,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u66 Z1756 66),(R Z6476 u85 85),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7245 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3756,Z7832,Z3756,Z3756⟩⟩,⟨⟨(R u116 Z1019 116),Z5759,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1976 u110 110),Z6684,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3009,Z7466,Z3009,Z3009⟩,Z4806⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5189,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R Z1355 u89 89),Z6064,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u75 Z2219 75),Z6961,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3322,(R Z7614 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u9 Z460 9),Z5433,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1561 96),Z6324,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R (R Z7124 u89 89) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3557,(R Z7732 u89 89),Z3557,Z3557⟩⟩,⟨⟨Z705,Z5585,Z705,Z705⟩,⟨(R Z1843 u52 52),(R Z6514 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u51 Z2793 51),Z7265,(R u51 Z2793 51),(R u51 Z2793 51)⟩,Z3827⟩,⟨⟨Z1102,Z5816,Z1102,Z1102⟩,⟨(R (R Z2024 u111 111) u119 119),Z6741,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R Z3078 u52 52),(R (R Z7501 u85 85) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4860⟩⟩,⟨⟨⟨Z288,Z5234,Z288,Z288⟩,⟨(R u32 Z1420 32),Z6110,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R Z6990 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3380,(R Z7643 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u66 Z505 66),Z5463,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u32 Z1627 32),Z6372,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2482 112),(R Z7168 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3635,Z7766,Z3635,Z3635⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5662,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6556 u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2879 116),Z7292,(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3872⟩,⟨⟨Z1148,Z5868,Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R Z6822 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3141,Z7531,Z3141,Z3141⟩,Z4957⟩⟩,⟨⟨⟨Z335,Z5280,Z335,Z335⟩,⟨Z1466,Z6182,Z1466,Z1466⟩,⟨Z2306,Z7019,Z2306,Z2306⟩,⟨Z3454,(R Z7681 u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u75 Z600 75),Z5502,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1652 96),Z6422,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 Z2674 116),Z7220,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3672,Z7794,Z3672,Z3672⟩⟩,⟨⟨(R u66 Z926 66),Z5723,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1945,Z6604,Z1945,Z1945⟩,⟨Z2976,(R Z7436 u89 89),Z2976,Z2976⟩,Z4741⟩,⟨⟨(R u32 Z1209 32),Z5963,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6856,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3184,(R Z7562 u119 119),Z3184,Z3184⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨Z141,Z5137,Z141,Z141⟩,⟨Z1311,Z6036,Z1311,Z1311⟩,⟨Z2171,(R Z6913 u119 119),Z2171,Z2171⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7593 u119 119),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z400,Z5372,Z400,Z400⟩,⟨(R u32 Z1533 32),Z6298,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),Z7100,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3517,(R Z7710 u89 89),Z3517,Z3517⟩⟩,⟨⟨Z676,Z5562,Z676,Z676⟩,⟨(R u51 Z1771 51),(R Z6490 u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2764,Z7250,Z2764,Z2764⟩,Z3761⟩,⟨⟨(R u116 Z1024 116),Z5794,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1990,(R Z6695 u119 119),Z1990,Z1990⟩,⟨Z3032,Z7472,Z3032,Z3032⟩,Z4816⟩⟩,⟨⟨⟨Z187,Z5208,Z187,Z187⟩,⟨Z1359,Z6068,Z1359,Z1359⟩,⟨(R u75 Z2230 75),(R Z6967 u119 119),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3333,(R Z7627 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z472,Z5437,Z472,Z472⟩,⟨(R u32 Z1576 32),(R Z6334 u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),Z7137,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3578,Z7738,Z3578,Z3578⟩⟩,⟨⟨Z724,Z5606,Z724,Z724⟩,⟨(R u116 Z1850 116),(R (R Z6520 u89 89) u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2797,(R Z7274 u119 119),Z2797,Z2797⟩,Z3831⟩,⟨⟨Z1121,Z5831,Z1121,Z1121⟩,⟨(R (R Z2029 u111 111) u119 119),Z6756,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3101,(R Z7510 u85 85),Z3101,Z3101⟩,Z4866⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5253,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u32 Z1430 32),Z6120,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z6997 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3393,(R Z7652 u85 85),Z3393,Z3393⟩⟩,⟨⟨(R u75 Z548 75),Z5475,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1636 32),(R Z6386 u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z7198 u119 119),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3644,(R Z7772 u119 119),Z3644,Z3644⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5681,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1905,Z6570,Z1905,Z1905⟩,⟨(R u113 Z2924 113),(R Z7412 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3876⟩,⟨⟨Z1162,Z5879,Z1162,Z1162⟩,⟨(R u112 Z2067 112),(R Z6830 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3151,Z7536,Z3151,Z3151⟩,Z4992⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5290,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1484,(R Z6190 u89 89),Z1484,Z1484⟩,⟨Z2313,Z7034,Z2313,Z2313⟩,⟨Z3460,(R Z7689 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z621,Z5514,Z621,Z621⟩,⟨(R u96 Z1656 96),(R Z6436 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7229 u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3680,Z7801,Z3680,Z3680⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5731,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1951,Z6624,Z1951,Z1951⟩,⟨Z2988,(R Z7441 u89 89),Z2988,Z2988⟩,Z4767⟩,⟨⟨(R u32 Z1218 32),(R Z5982 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,Z6867,Z2136,Z2136⟩,⟨Z3202,(R Z7569 u85 85),Z3202,Z3202⟩,Z5065⟩⟩⟩,⟨⟨⟨⟨Z161,Z5147,Z161,Z161⟩,⟨Z1316,Z6050,Z1316,Z1316⟩,⟨(R Z2183 u110 110),Z6941,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7600,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z405,Z5418,Z405,Z405⟩,⟨(R u96 Z1547 96),(R Z6308 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3524,(R Z7716 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z680,Z5571,Z680,Z680⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6497 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2776,Z7256,Z2776,Z2776⟩,Z3810⟩,⟨⟨Z1044,Z5801,Z1044,Z1044⟩,⟨Z1997,Z6708,Z1997,Z1997⟩,⟨(R Z3046 u115 115),(R Z7483 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4839⟩⟩,⟨⟨⟨Z262,Z5217,Z262,Z262⟩,⟨(R u75 Z1394 75),(R Z6086 u119 119),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2242,(R Z6975 u85 85),Z2242,Z2242⟩,⟨Z3341,(R (R Z7633 u85 85) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z497,Z5441,Z497,Z497⟩,⟨(R u32 Z1582 32),Z6342,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2459 48),Z7142,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3615,Z7749,Z3615,Z3615⟩⟩,⟨⟨(R Z746 u11 11),Z5624,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u116 Z1858 116),(R Z6530 u89 89),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2811 u53 53),(R Z7283 u119 119),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3860⟩,⟨⟨Z1140,Z5845,Z1140,Z1140⟩,⟨(R u48 Z2038 48),Z6786,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3115,(R Z7515 u89 89),Z3115,Z3115⟩,Z4900⟩⟩,⟨⟨⟨Z308,Z5266,Z308,Z308⟩,⟨(R u96 Z1444 96),Z6134,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),Z7004,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3399,(R Z7658 u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5479,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1644 96),Z6398,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7206,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3656,Z7777,Z3656,Z3656⟩⟩,⟨⟨Z894,Z5700,Z894,Z894⟩,⟨(R (R Z1922 u69 69) u97 97),Z6575,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2936 113),(R Z7419 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3880⟩,⟨⟨Z1180,(R Z5938 u119 119),Z1180,Z1180⟩,⟨(R u112 Z2074 112),(R Z6837 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3155,(R Z7542 u119 119),Z3155,Z3155⟩,Z5011⟩⟩,⟨⟨⟨Z353,Z5303,Z353,Z353⟩,⟨Z1502,Z6204,Z1502,Z1502⟩,⟨Z2319,Z7045,Z2319,Z2319⟩,⟨Z3465,(R Z7695 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z628,Z5529,Z628,Z628⟩,⟨Z1723,(R (R Z6450 u85 85) u89 89),Z1723,Z1723⟩,⟨(R u113 Z2724 113),(R Z7236 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3710,Z7824,Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5745,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1957,(R Z6637 u119 119),Z1957,Z1957⟩,⟨(R Z2996 u114 114),Z7446,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4779⟩,⟨⟨(R u96 Z1232 96),Z6002,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2145,Z6883,Z2145,Z2145⟩,⟨(R Z3208 u110 110),(R Z7578 u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z5072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27147 ok27147)
